/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/-
The probability definition and the two questions are adapted from
FormalConjectures/ErdosProblems/1156.lean. In this version the first
assertion is negated, both answers are proved, and the dependencies
are Mathlib and the QRS development. See LICENSE-FormalConjectures.
-/
import E1156Bridge
import ZigzagConjecture10

/-!
# Erdős 1156

The questions use the uniform distribution on all simple graphs on Fin n,
as in Google DeepMind Formal Conjectures, ErdosProblems/1156.lean
(revision 685248b9d6c7d694d8f07fa39723ebd7d4c32768).
Part (i) is answered in the negative and part (ii) in the affirmative.

The mathematical input is from Chan Tin Ping's QRS project, revision d8384d4afc7173b1db1984b8cdf80af478ed35c0,
module ZigzagConjecture10. PR 5882 credits Chan with the conceptual framework
and ChatGPT and Codex with the arguments and Lean proofs. The PR already
explains both mathematical deductions. This addendum formalizes the two
statements and the change of sample space in E1156Bridge.
-/

open Filter
namespace Erdos1156

/-- Uniform probability of a chromatic-number event on labelled simple graphs. -/
noncomputable def chromaticNumberProb (n : ℕ) (P : ℕ → Prop) : ℝ := by
  classical
  let A := Finset.univ.filter fun G : SimpleGraph (Fin n) => P G.chromaticNumber.toNat
  exact (A.card : ℝ) / Fintype.card (SimpleGraph (Fin n))

open Response.Zigzag

/-- No fixed number of values captures the chromatic number with high probability. -/
theorem erdos_1156.parts.i :
    ¬ ∃ C : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ S : Finset ℕ, S.card ≤ C ∧ chromaticNumberProb n (· ∈ S) ≥ 1 - ε :=
  E1156Bridge.part_i (χ := fun _ G => chi G) (θ := theta)
    (fun _ G k => chi_le G k) Response.Zigzag.zigzag_lower

/-- A diverging radius works for every choice of the centre sequence. -/
theorem erdos_1156.parts.ii :
    ∃ ω : ℕ → ℝ, Tendsto ω atTop atTop ∧ ∀ f : ℕ → ℝ, ∀ᶠ n in atTop,
      chromaticNumberProb n (fun k => |(k : ℝ) - f n| < ω n) < 1 / 2 :=
  E1156Bridge.part_ii (χ := fun _ G => chi G) (θ := theta)
    (fun _ G k => chi_le G k) Response.Zigzag.zigzag_lower

end Erdos1156

#print axioms Erdos1156.erdos_1156.parts.i
#print axioms Erdos1156.erdos_1156.parts.ii
