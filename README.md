# Erdős 1156 · The chromatic number of a random graph

For a uniform labelled simple graph on `Fin n`, let $X_n$ be its chromatic number. This repository proves both answers to [Erdős problem 1156](https://www.erdosproblems.com/1156) in Lean.

| Question | Answer | Theorem in [E1156.lean](E1156.lean) |
| --- | --- | --- |
| Can a fixed number of values carry probability tending to one? | No, even if the values depend on $n$ and need not be consecutive. | `Erdos1156.erdos_1156.parts.i` |
| Is there a diverging radius such that every deterministic centre sequence eventually captures probability strictly below $1/2$? | Yes. Take $\omega(n)=n^{1/8}/2$. | `Erdos1156.erdos_1156.parts.ii` |

[Check.lean](Check.lean) checks both statements with the probabilities expanded as counts divided by the number of labelled simple graphs. The statements follow [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjectures/ErdosProblems/1156.lean), with the first proposition negated. The definition and statements adapted from that file retain the [Apache 2.0 license](LICENSE-FormalConjectures).

## Contributions and prior work

- **Chan Tin Ping and the QRS project.** [Theorem 1(B), p. 1](https://hexagonmath.org/pdf/2612.04864v1#page=1) is the mathematical input. Chan initiated the project and contributed its conceptual framework. The paper and [awards PR #5882](https://github.com/TheJustinSunPrize/awards/pull/5882) credit ChatGPT and Codex with the mathematical proofs and the QRS Lean development. That PR already gives both mathematical deductions. The proof here imports the QRS [interval bound](https://github.com/ChanTinPing/QRS/blob/d8384d4afc7173b1db1984b8cdf80af478ed35c0/lean/lean-4.34.1/proofs/zigzag/ZigzagConjecture10.lean#L24-L28), formulated in [the QRS graph model](https://github.com/ChanTinPing/QRS/blob/d8384d4afc7173b1db1984b8cdf80af478ed35c0/lean/lean-4.34.1/Response/Zigzag/Model.lean).
- **Aviv Orly** had already submitted a Lean proof of the second question with AI assistance in [Left to Solve #282481](https://github.com/lefttosolve2/open-math-agents/pull/282481). See the [14 December proof](https://github.com/avivorly/open-math-agents/blob/75e5643db769f895498610f91d154f9da51101fc/proofs/erdos-1156.lean), [statement by mgv27](https://github.com/lefttosolve2/open-math-agents/blob/0862bd9ab44e1fba8857f0c34152afde3f3ded56/statements/erdos-1156.lean) and [later split project](https://github.com/AvivBinyaminOrly/erdos-1156/tree/f7315e8386d6609aabd2b99054c42ce94714299b). His proof is prior work. This repository derives the second answer from QRS and does not import his files.
- **Earlier mathematics.** [Heckel and Riordan, Conjecture 10](https://arxiv.org/pdf/2103.14014v3#page=8) proposed the zigzag exponent. [Howe, Huffman, Kohlmeyer and Kruer, Theorem 1.1](https://hexagonmath.org/pdf/2611.00582v1#page=1) had stated an anti-concentration bound addressing the two questions. The Lean proof here uses the QRS theorem.
- **[Peilin Liu](https://github.com/peilinliu66-dev), with OpenAI Codex.** The contribution here is the formal equivalence of the graph models, the transfer of chromatic-number probabilities, the Lean deductions of both answers, and the build and checking code. I claim no mathematical solver credit or priority for the second question.

## From intervals to arbitrary finite sets

[E1156Bridge.lean](E1156Bridge.lean) encodes a simple graph by the set of adjacent vertex pairs $(i,j)$ with $i<j$. The inverse makes adjacency symmetric. The declarations `equiv`, `χ_encode` and `prob_eq` show that this bijection preserves the chromatic number and hence every chromatic-number event under uniform counting.

In `Response.Zigzag.zigzag_lower`, take $\varepsilon=1/8$. The interval length is at least $n^{1/8}$ for $n\ge 1$, since $\max(\theta,1-\theta)/2\ge 1/4$. For every $\delta>0$ the probability is eventually below $\delta$ **uniformly over left endpoints**. Indeed, choose one offending endpoint at each failing index and zero elsewhere. The QRS limit applied to this sequence rules out infinitely many failures.

1. For a proposed bound $C$, set $\delta=1/(2(C+1))$. Each atom has probability at most $\delta$ for all sufficiently large $n$. A union bound gives $\Pr(X_n\in S)\le C\delta<1/2$ simultaneously for every $S$ of size at most $C$. This contradicts the first assertion at $\varepsilon=1/2$.
2. For any centre $f(n)$ the open interval of radius $n^{1/8}/2$ fits inside the QRS interval starting at $f(n)-n^{1/8}/2$. Taking $\delta=1/2$ gives the strict bound. The radius tends to infinity.

The two lemmas in the bridge take the colouring characterization and interval bound as inputs. [E1156.lean](E1156.lean) supplies `Response.Zigzag.chi_le` and `Response.Zigzag.zigzag_lower`, leaving no such hypotheses in either answer.

## Reproduction

Use Linux, elan, Git, Python 3.10+ with `requests`, and the [pinned Lean 4.34.1 toolchain](lean-toolchain). [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json) pin [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and its dependencies. From the repository root run

```bash
lake exe cache get $(cat mathlib-imports.txt)
bash verify.sh
```

Lake supplies Mathlib. [verify.sh](verify.sh) builds QRS and the two local modules using [replay1156.py](replay1156.py), then runs `lean Check.lean`. On the first run the driver downloads the pinned [QRS source archive](https://github.com/ChanTinPing/QRS/tree/d8384d4afc7173b1db1984b8cdf80af478ed35c0) and extracts the 734 Lean modules needed by `ZigzagConjecture10`. QRS stays in the build directory. No precompiled QRS objects are downloaded.

The default work directory is `.lake/qrs`. To resume an interrupted compilation run `bash verify.sh` again. To limit parallelism use `JOBS=1 bash verify.sh` (default 3). Set `QRS_WORK` to a fresh directory for a clean QRS build. The directory contains `out` for compiled objects and `logs` for diagnostics.

### QRS version adaptations

The [upstream toolchain](https://github.com/ChanTinPing/QRS/blob/d8384d4afc7173b1db1984b8cdf80af478ed35c0/lean/lean-4.34.1/lean-toolchain) is 4.37.1 despite the directory name. The driver keeps the extracted sources and writes compatibility copies under `ported` for Lean 4.34.1. It preserves the statement of the imported bound.

- `QrsCompat` proves `Real.exp_natCast_mul n x` using `Real.exp_nat_mul x n`.
- `Finset.ne_empty_iff_nonempty.mp` becomes `Finset.nonempty_iff_ne_empty.mpr`. The strong induction case name changes from `ind` to `h`.
- In `ZigzagMarkOccupancy`, try `omega` and then `tauto` after `split_ifs`.
- In `ZigzagTaggedEnvelopeRestoration`, a local union equality uses `@Union.union` in place of `@Max.max`.

### Axiom output

```text
'Response.Zigzag.zigzag_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1156.erdos_1156.parts.i' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1156.erdos_1156.parts.ii' depends on axioms: [propext, Classical.choice, Quot.sound]
```
