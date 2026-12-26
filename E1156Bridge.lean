import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# From the zigzag lower bound to the two questions of Erdős 1156

This is an implication with an explicit input, the lower bound formulated by
Chan Tin Ping in QRS (Response.Zigzag.Lower, commit d8384d4).
The graph model is related to SimpleGraph by an explicit probability-preserving
bijection. E1156.lean instantiates the input using the upstream theorem.
-/

open Filter Finset
open scoped Topology Classical
noncomputable section
namespace E1156Bridge

abbrev Space (n : ℕ) := SimpleGraph (Fin n)
def pairs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter fun e => e.1 < e.2
abbrev Code (n : ℕ) := ↥(pairs n).powerset

def event (n : ℕ) (P : ℕ → Prop) : Finset (Space n) :=
  univ.filter fun G : Space n => P G.chromaticNumber.toNat

lemma event_mem {n : ℕ} {P : ℕ → Prop} {G : Space n} :
    G ∈ event n P ↔ P G.chromaticNumber.toNat := by simp [event]

def prob (n : ℕ) (P : ℕ → Prop) : ℝ :=
  ((event n P).card : ℝ) / Fintype.card (Space n)

def encodedProb (n : ℕ) (χ : Code n → ℕ) (P : ℝ → Prop) : ℝ :=
  ((univ.filter fun G : Code n => P (χ G)).card : ℝ) / Fintype.card (Code n)

def encode {n : ℕ} (G : Space n) : Code n :=
  ⟨(pairs n).filter (fun e => G.Adj e.1 e.2), mem_powerset.mpr (filter_subset _ _)⟩

def decode {n : ℕ} (s : Code n) : Space n where
  Adj u v := (u,v) ∈ s.val ∨ (v,u) ∈ s.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro u h
    have hm : (u,u) ∈ s.val := h.elim id id
    exact lt_irrefl u (mem_filter.mp (mem_powerset.mp s.property hm)).2⟩

lemma encoded_mem {n : ℕ} {G : Space n} {u v : Fin n} :
    (u,v) ∈ (encode G).val ↔ u < v ∧ G.Adj u v := by
  simp [encode, pairs]

def equiv (n : ℕ) : Space n ≃ Code n where
  toFun := encode
  invFun := decode
  left_inv G := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    change ((x,y) ∈ (encode G).val ∨ (y,x) ∈ (encode G).val) ↔ G.Adj x y
    rw [encoded_mem, encoded_mem]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact h
      · exact h.symm
    · intro h
      exact (lt_or_gt_of_ne h.ne).imp (fun hxy => ⟨hxy, h⟩) (fun hyx => ⟨hyx, h.symm⟩)
  right_inv s := by
    apply Subtype.ext
    ext ⟨x,y⟩
    rw [encoded_mem]
    constructor
    · rintro ⟨hxy, h | h⟩
      · exact h
      · have hyx : y < x := (mem_filter.mp (mem_powerset.mp s.property h)).2
        exact (not_lt_of_ge hyx.le hxy).elim
    · intro h
      exact ⟨(mem_filter.mp (mem_powerset.mp s.property h)).2, Or.inl h⟩

def Correct (χ : ∀ n, Code n → ℕ) : Prop :=
  ∀ n (s : Code n) k, χ n s ≤ k ↔
    ∃ c : Fin n → Fin k, ∀ e ∈ s.val, c e.1 ≠ c e.2

lemma χ_encode {χ : ∀ n, Code n → ℕ} (hc : Correct χ)
    {n : ℕ} (G : Space n) :
    χ n (encode G) = G.chromaticNumber.toNat := by
  have hf : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) G.chromaticNumber_le_card
  have h (k : ℕ) : χ n (encode G) ≤ k ↔ G.chromaticNumber.toNat ≤ k := by
    rw [hc, ← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hf,
      SimpleGraph.chromaticNumber_le_iff_colorable]
    constructor
    · rintro ⟨c, h⟩
      refine ⟨SimpleGraph.Coloring.mk c ?_⟩
      intro x y hxy
      rcases lt_or_gt_of_ne hxy.ne with hlt | hgt
      · exact h (x,y) (encoded_mem.mpr ⟨hlt, hxy⟩)
      · exact Ne.symm (h (y,x) (encoded_mem.mpr ⟨hgt, hxy.symm⟩))
    · rintro ⟨c⟩
      refine ⟨c, ?_⟩
      rintro ⟨x,y⟩ he
      exact c.valid (encoded_mem.mp he).2
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

lemma prob_eq {χ : ∀ n, Code n → ℕ} (hc : Correct χ) (n : ℕ) (P : ℝ → Prop) :
    prob n (fun k => P k) = encodedProb n (χ n) P := by
  unfold prob event encodedProb
  rw [Fintype.card_congr (equiv n)]
  congr 2
  apply card_bij' (fun G _ => encode G) (fun s _ => decode s)
  · intro G h
    exact mem_filter.mpr ⟨mem_univ _, by rw [χ_encode hc]; exact (mem_filter.mp h).2⟩
  · intro s h
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have he : encode (decode s) = s := (equiv n).apply_symm_apply s
    rw [← χ_encode hc, he]
    exact (mem_filter.mp h).2
  · exact fun G _ => (equiv n).symm_apply_apply G
  · exact fun s _ => (equiv n).apply_symm_apply s

def width (θ : ℕ → ℝ) (n : ℕ) (s : ℝ) :=
  (n : ℝ) ^ (max (θ n) (1 - θ n) / 2 + s)

def Lower (χ : ∀ n, Code n → ℕ) (θ : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ a : ℕ → ℝ,
    Tendsto (fun n => encodedProb n (χ n)
      (fun x => x ∈ Set.Icc (a n) (a n + width θ n (-ε)))) atTop (𝓝 0)

private lemma prob_mono {n : ℕ} {P Q : ℕ → Prop} (h : ∀ k, P k → Q k) :
    prob n P ≤ prob n Q := by
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (monotone_filter_right _ fun _ _ => h _)))
    (by positivity)

private lemma uniform_intervals {χ : ∀ n, Code n → ℕ} (hc : Correct χ)
    {θ : ℕ → ℝ} (hl : Lower χ θ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, prob n
      (fun k => (k : ℝ) ∈ Set.Icc a (a + width θ n (-(1 / 8)))) < δ := by
  let P (n : ℕ) (a : ℝ) := prob n
    (fun k => (k : ℝ) ∈ Set.Icc a (a + width θ n (-(1 / 8)))) < δ
  let a := fun n => if h : ∃ t : ℝ, ¬ P n t then h.choose else 0
  filter_upwards [(hl (1 / 8) (by norm_num) a).eventually (gt_mem_nhds hd)] with n hn
  have ha : P n (a n) := by
    dsimp only [P]
    rw [prob_eq hc n (fun x => x ∈ Set.Icc (a n) (a n + width θ n (-(1 / 8))))]
    exact hn
  intro t
  by_contra ht
  have h : ∃ t : ℝ, ¬ P n t := ⟨t, ht⟩
  dsimp only [a] at ha
  rw [dite_eq_left h] at ha
  exact h.choose_spec ha

private lemma prob_finset_le (n : ℕ) (S : Finset ℕ) :
    prob n (· ∈ S) ≤ ∑ k ∈ S, prob n (· = k) := by
  let A := fun k : ℕ => event n (· = k)
  have hs : event n (· ∈ S) ⊆
      S.biUnion A := by
    intro G hg
    exact mem_biUnion.mpr ⟨G.chromaticNumber.toNat, event_mem.mp hg, event_mem.mpr rfl⟩
  unfold prob
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have he := (card_le_card hs).trans (card_biUnion_le (t := A))
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr he

/-- The first assertion is false even when the proposed values are allowed
to be far apart and chosen separately for each graph order. -/
theorem part_i {χ : ∀ n, Code n → ℕ} (hc : Correct χ)
    {θ : ℕ → ℝ} (hl : Lower χ θ) :
    ¬ ∃ C : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ S : Finset ℕ, S.card ≤ C ∧ prob n (· ∈ S) ≥ 1 - ε := by
  rintro ⟨C, hC⟩
  let δ : ℝ := 1 / (2 * (C + 1 : ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨n, ⟨S, hs, hp⟩, hu⟩ :=
    ((hC (1 / 2) (by norm_num)).and (uniform_intervals hc hl hd)).exists
  have hatom (k : ℕ) : prob n (· = k) ≤ δ := by
    refine (prob_mono ?_).trans (hu k).le
    intro i hi
    subst i
    exact ⟨le_rfl, le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)⟩
  have hup : prob n (· ∈ S) < 1 / 2 := calc
    _ ≤ ∑ k ∈ S, prob n (· = k) := prob_finset_le n S
    _ ≤ ∑ _k ∈ S, δ := sum_le_sum fun k _ => hatom k
    _ = (S.card : ℝ) * δ := by simp
    _ ≤ (C : ℝ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hd.le
    _ < 1 / 2 := by
      unfold δ
      rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
  linarith

/-- A single diverging radius works for every deterministic centre. -/
theorem part_ii {χ : ∀ n, Code n → ℕ} (hc : Correct χ)
    {θ : ℕ → ℝ} (hl : Lower χ θ) :
    ∃ ω : ℕ → ℝ, Tendsto ω atTop atTop ∧
      ∀ f : ℕ → ℝ, ∀ᶠ n in atTop,
        prob n (fun k => |(k : ℝ) - f n| < ω n) < 1 / 2 := by
  let ω := fun n : ℕ => (n : ℝ) ^ (1 / 8 : ℝ) / 2
  refine ⟨ω, Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      tendsto_natCast_atTop_atTop), ?_⟩
  intro f
  filter_upwards [uniform_intervals hc hl (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop 1] with n hu hn
  have hv : (n : ℝ) ^ (1 / 8 : ℝ) ≤ width θ n (-(1 / 8)) := by
    unfold width
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    linarith [le_max_left (θ n) (1 - θ n), le_max_right (θ n) (1 - θ n)]
  refine lt_of_le_of_lt (prob_mono ?_) (hu (f n - ω n))
  intro k hk
  have hlr := abs_lt.mp hk
  change (f n - ω n ≤ (k : ℝ) ∧ (k : ℝ) ≤ f n - ω n + width θ n (-(1 / 8)))
  unfold ω at *
  constructor <;> linarith

end E1156Bridge
end

#print axioms E1156Bridge.part_i
#print axioms E1156Bridge.part_ii
