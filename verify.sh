#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work="${QRS_WORK:-$PWD/.lake/qrs}"
if [[ ! -f "$work/ZigzagConjecture10.lean" ]]; then
  python3 replay1156.py fetch "$work"
fi
work="$(cd "$work" && pwd -P)"
export LEAN_PATH="$(lake env python3 -c 'import os; print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')"
python3 replay1156.py build "$work" --mathlib "$PWD/.lake/packages/mathlib" --jobs "${JOBS:-3}"
LEAN_PATH="$work/out:$LEAN_PATH" lean -j 2 Check.lean
