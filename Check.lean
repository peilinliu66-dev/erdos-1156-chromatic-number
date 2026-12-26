import E1156

/-! Check both answers directly on all labelled simple graphs, with probabilities
expanded and no parameters for the QRS model, its colouring or its lower bound. -/

open Filter
open scoped Classical

-- The general predicate uses classical decidability. The expanded event
-- uses the decidable membership test for a finite set of natural numbers.
private lemma prob_mem (n : ℕ) (S : Finset ℕ) :
    Erdos1156.chromaticNumberProb n (· ∈ S) =
      ((Finset.univ.filter fun G : SimpleGraph (Fin n) =>
        G.chromaticNumber.toNat ∈ S).card : ℝ) /
        Fintype.card (SimpleGraph (Fin n)) := by
  unfold Erdos1156.chromaticNumberProb
  refine congrArg (fun A : Finset (SimpleGraph (Fin n)) =>
    (A.card : ℝ) / Fintype.card (SimpleGraph (Fin n))) ?_
  ext G
  simp

example :
    ¬ ∃ C : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ S : Finset ℕ, S.card ≤ C ∧
        ((Finset.univ.filter fun G : SimpleGraph (Fin n) =>
          G.chromaticNumber.toNat ∈ S).card : ℝ) /
          Fintype.card (SimpleGraph (Fin n)) ≥ 1 - ε := by
  simpa only [prob_mem] using Erdos1156.erdos_1156.parts.i

example :
    ∃ ω : ℕ → ℝ, Tendsto ω atTop atTop ∧ ∀ f : ℕ → ℝ, ∀ᶠ n in atTop,
      ((Finset.univ.filter fun G : SimpleGraph (Fin n) =>
        |(G.chromaticNumber.toNat : ℝ) - f n| < ω n).card : ℝ) /
        Fintype.card (SimpleGraph (Fin n)) < 1 / 2 :=
  Erdos1156.erdos_1156.parts.ii

#print axioms Response.Zigzag.zigzag_lower
#print axioms Erdos1156.erdos_1156.parts.i
#print axioms Erdos1156.erdos_1156.parts.ii
