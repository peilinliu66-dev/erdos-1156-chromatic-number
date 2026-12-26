#!/usr/bin/env python3
"""Build the two precise Erdős 1156 answers from pinned QRS sources.

Fetch once with Python 3.10+ and requests. Build on Linux with Lean 4.34.1
and a compatible Mathlib on LEAN_PATH. Only Lean and this driver run.
"""

import argparse
import concurrent.futures as futures
from collections import defaultdict
from functools import cache
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
import zipfile

REV = "d8384d4afc7173b1db1984b8cdf80af478ed35c0"
BASE = f"QRS-{REV}/lean/lean-4.34.1/"
HERE = Path(__file__).resolve().parent
IMPORT = re.compile(
    r"(?m)^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+(?:all[ \t]+)?([.A-Za-z_0-9]+)"
)


def fetch(work):
    """Extract only the source files in the import closure of ZigzagConjecture10."""
    import requests

    if work.exists() and any(work.iterdir()):
        raise SystemExit("Fetch into a fresh directory")
    work.mkdir(exist_ok=True, parents=True)
    url = f"https://codeload.github.com/ChanTinPing/QRS/zip/{REV}"
    with tempfile.TemporaryFile() as data:
        with requests.get(url, stream=True, timeout=120) as resp:
            resp.raise_for_status()
            for part in resp.iter_content(1024 * 1024):
                data.write(part)
        with zipfile.ZipFile(data) as z:
            paths = {}
            # The last column gives the upstream path. Do not extract scripts or binaries.
            for row in z.read(BASE + "proofs/zigzag/IMPORT-OBJECTS.tsv").decode().splitlines():
                path = row.split("\t")[-1]
                if not path.endswith(".lean"):
                    continue
                mod = (path[:-5].replace("/", ".") if path.startswith("Response/")
                       else Path(path).stem)
                if not re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", mod) or mod in paths:
                    raise ValueError(mod)
                paths[mod] = BASE + path
            todo, sources = ["ZigzagConjecture10"], {}
            while todo:
                name = todo.pop()
                if name in sources or name.startswith("Mathlib."):
                    continue
                sources[name] = z.read(paths[name])
                todo.extend(IMPORT.findall(sources[name].decode()))
    if len(sources) != 734:
        raise ValueError(f"Expected 734 QRS sources, found {len(sources)}")
    for mod, source in sources.items():
        target = work / module_path(mod).with_suffix(".lean")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(source)
    print(f"Extracted {len(sources)} QRS modules to {work}")


def module_path(name):
    return Path(*name.split("."))


def update(path, contents):
    if not path.is_file() or path.read_text(encoding="utf-8") != contents:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(contents, encoding="utf-8")


COMPAT = """import Mathlib.Analysis.Complex.Exponential

/-- The name and parameter order used by QRS in Lean 4.37.1. -/
theorem Real.exp_natCast_mul (n : ℕ) (x : ℝ) :
    Real.exp (n * x) = Real.exp x ^ n :=
  Real.exp_nat_mul x n

"""

# The pinned repository has a legacy directory name but its lean-toolchain says
# 4.37.1. Apply only the following proof-script adaptations for Lean 4.34.1.
EDITS = {
    "ZigzagTaggedEnvelopeRestoration": [
        ("have TU' : @Max.max _", "have TU' : @Union.union _"),
    ],
    "ZigzagMarkOccupancy": [
        ("all_goals split_ifs at eq ⊢ <;> tauto", "all_goals split_ifs at eq ⊢ <;> first | omega | tauto"),
    ],
}


def project(name, source):
    """Compile compatibility copies separately; preserve the original files."""
    original = source.read_text(encoding="utf-8")
    text = original
    if "exp_natCast_mul" in text:
        text = "import QrsCompat\n" + text
    text = text.replace("Finset.ne_empty_iff_nonempty.mp", "Finset.nonempty_iff_ne_empty.mpr")
    text = text.replace("  | ind ", "  | h ")
    for old, new in EDITS.get(name, []):
        if old not in text:
            raise ValueError((name, old))
        text = text.replace(old, new)
    if text == original:
        return source
    projected = Path("ported") / source
    update(projected, text)
    return projected


def dependencies(mathlib, lib):
    sources, imports, external = {}, {}, set()

    def visit(name):
        if name in imports or name in external:
            return
        path = module_path(name).with_suffix(".lean")
        if name.startswith("Mathlib."):
            if (lib / path.with_suffix(".olean")).is_file():
                external.add(name)
                return
            path = mathlib / path
        elif name.startswith(("Response.", "Zigzag")):
            path = project(name, path)
        elif name not in {"E1156", "E1156Bridge", "QrsCompat"}:
            external.add(name)
            return
        sources[name] = path
        imports[name] = set(IMPORT.findall(path.read_text(encoding="utf-8")))
        for dep in imports[name]:
            visit(dep)

    visit("E1156")
    if sum(name.startswith(("Response.", "Zigzag")) for name in sources) != 734:
        raise ValueError("Incomplete QRS source tree")
    return sources, {m: ds & sources.keys() for m, ds in imports.items()}


def overlay(lib, out, missing):
    """Reuse an existing partial Mathlib installation without writing to it."""
    dirs = {d for p in missing for d in p.parents if d != Path(".")}
    for d in sorted(dirs, key=lambda folder: len(folder.parts)):
        dst = out / d
        if dst.is_symlink():
            raise ValueError(f"Stale Mathlib link, use a fresh work directory: {dst}")
        dst.mkdir(exist_ok=True)
        if not (lib / d).is_dir():
            continue
        for f in (lib / d).iterdir():
            if d / f.name in dirs or d / f.name.split(".")[0] in missing:
                continue
            target = dst / f.name
            if not target.exists():
                target.symlink_to(f)


def build(work, mathlib, slots):
    version = subprocess.check_output(["lean", "--version"], text=True)
    if "version 4.34.1," not in version:
        raise SystemExit(f"Expected Lean 4.34.1, found {version}")
    lib = mathlib / ".lake/build/lib/lean"
    if not (lib / "Mathlib").is_dir():
        raise SystemExit(f"Mathlib was not found at {lib}")
    os.chdir(work)
    out, logs = work / "out", work / "logs"
    for folder in (out, logs):
        folder.mkdir(exist_ok=True)
    os.environ["LEAN_PATH"] = os.pathsep.join([str(out), str(lib), os.environ["LEAN_PATH"]])
    for local in ["E1156Bridge.lean", "E1156.lean"]:
        update(Path(local), (HERE / local).read_text(encoding="utf-8"))
    update(Path("QrsCompat.lean"), COMPAT)
    sources, deps = dependencies(mathlib, lib)
    missing = {module_path(n) for n in sources if n.startswith("Mathlib.")}
    overlay(lib, out, missing)

    def product(name):
        return (out / module_path(name)).with_suffix(".olean")

    def compile_one(name):
        src, dst = sources[name], product(name)
        if dst.is_symlink() or not dst.parent.resolve().is_relative_to(out):
            raise ValueError(f"Unexpected target outside local build: {dst}")
        dst.parent.mkdir(parents=True, exist_ok=True)
        command = ["lean", "-j", "2"]
        if src.is_absolute():
            command.extend(["-R", str(mathlib)])
        elif src.parts[0] == "ported":
            command.extend(["-R", "ported"])
        command.extend(["-o", str(dst), str(src)])
        log = logs / (name + ".log")
        with log.open("w", encoding="utf-8") as output:
            result = subprocess.run(command, stdout=output, stderr=subprocess.STDOUT)
        if result.returncode:
            dst.unlink(missing_ok=True)
            raise RuntimeError(f"{name} failed, see {log}\n{log.read_text()[:1600]}")

    # Give priority to the longest chains when several imports are ready.
    downstream = defaultdict(set)
    for name, ds in deps.items():
        for child in ds:
            downstream[child].add(name)

    @cache
    def depth(name):
        return 1 + max((depth(other) for other in downstream[name]), default=0)

    def current(name):
        obj = product(name)
        if not obj.is_file():
            return False
        inputs = [sources[name], *(product(n) for n in deps[name])]
        return all(p.stat().st_mtime_ns <= obj.stat().st_mtime_ns for p in inputs)

    order = TopologicalSorter(deps)
    order.prepare()
    ready, pending = set(), {}
    done = 0
    start = time.monotonic()
    print(f"{len(sources)} modules including {len(missing)} missing Mathlib imports", flush=True)
    with futures.ThreadPoolExecutor(max_workers=slots) as pool:
        while order.is_active():
            while True:
                cached = []
                for name in order.get_ready():
                    if current(name):
                        cached.append(name)
                    else:
                        ready.add(name)
                if not cached:
                    break
                order.done(*cached)
                done += len(cached)
            while ready and len(pending) < slots:
                name = max(ready, key=lambda n: (depth(n), len(downstream[n]), n))
                ready.remove(name)
                pending[pool.submit(compile_one, name)] = name
            if not pending:
                break
            finished, _ = futures.wait(pending, return_when=futures.FIRST_COMPLETED)
            for task in finished:
                name = pending.pop(task)
                task.result()
                order.done(name)
                done += 1
                print(f"{done}/{len(sources)} {time.monotonic()-start:.1f}s {name}", flush=True)
    if done != len(sources):
        raise RuntimeError(f"Incomplete build, {done}/{len(sources)} modules")
    print((logs / "E1156.log").read_text(encoding="utf-8"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["fetch", "build"])
    parser.add_argument("work", type=Path, help="fresh directory for sources and build products")
    parser.add_argument("--mathlib", type=Path, help="Mathlib source directory for the build")
    parser.add_argument("--jobs", type=int, choices=[1, 2, 3], default=3)
    args = parser.parse_args()
    if args.stage == "fetch":
        fetch(args.work.resolve())
    elif not args.mathlib:
        parser.error("build needs --mathlib PATH")
    else:
        build(args.work.resolve(), args.mathlib.resolve(), args.jobs)
