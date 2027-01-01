import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Supplementary mathematical verifications (Sections 1.1, 1.2, 3.1, 6.1)

1. Field-compatible total order obstruction on `ℂ`: formulated via positive cones (closure under `+` and `*`,
   trichotomy, `0 ∉ P`); proved that `ℂ` admits NO such positive cone, while `ℝ`'s positive reals DO satisfy it.
2. Componentwise product ring `ℝ × ℝ` has nontrivial zero divisors (hence is not a field/domain).
3. Scale-invariant singleton vs empty set cardinalities and content union `A ⊠ B = A ∪ B` (§1.2).
4. State-indicator bookkeeping `(ℓ, ν, η)` for free quanta, anchored quanta, Hold branch, and `Couple` (§3.1):
   `ν` is unchanged on anchoring while `ℓ` changes; `(0,1) ↦ (1,1)` is not an arithmetic `0+1=1` claim.
5. Stars-and-bars occupation counting (§6.1, eq. 53): explicit `Equiv` between `Sym α n` and
   `{f : α →₀ ℕ // f.sum (fun _ => id) = n}`, and exact count `Nat.card = (M + n).choose n` for `α = Fin (M+1)`.
6. Projective ray transition probability `T([ψ],[φ])` invariance under nonzero rescalings `ψ ↦ λψ, φ ↦ μφ`
   (§6.1, eq. 55), stated with denominator `⟪ψ,ψ⟫.re * ⟪φ,φ⟫.re` and proved equal to the norm-squared form.
-/

open scoped Classical

noncomputable section

namespace SupplementaryMath

/-! ### 1. Positive cones and order incompatibility -/

/-- A strict field order's positive cone: closed under addition and multiplication, trichotomy, and `0 ∉ P`. -/
def IsFieldPositiveCone {α : Type*} [CommRing α] (P : Set α) : Prop :=
  (∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) ∧
  (∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) ∧
  (∀ x : α, x ∈ P ∨ x = 0 ∨ -x ∈ P) ∧
  (0 ∉ P)

theorem real_pos_is_positive_cone : IsFieldPositiveCone {x : ℝ | 0 < x} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    exact add_pos hx hy
  · intro x hx y hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    exact mul_pos hx hy
  · intro x
    rcases lt_trichotomy x 0 with h | h | h
    · exact Or.inr (Or.inr (neg_pos.mpr h))
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  · simp

theorem complex_no_positive_cone : ¬ ∃ P : Set ℂ, IsFieldPositiveCone P := by
  rintro ⟨P, hadd, hmul, htri, h0⟩
  have hneg_not : ∀ x ∈ P, -x ∉ P := by
    intro x hx hnx
    have hsum := hadd x hx (-x) hnx
    rw [add_neg_cancel] at hsum
    exact h0 hsum
  have hsq : ∀ x : ℂ, x ∈ P ∨ -x ∈ P → x ^ 2 ∈ P := by
    intro x hx
    rcases hx with h | h
    · have hm := hmul x h x h
      simpa [pow_two] using hm
    · have hm := hmul (-x) h (-x) h
      simpa [neg_mul_neg, pow_two] using hm
  have h1 : (1 : ℂ) ∈ P := by
    rcases htri 1 with h | h | h
    · exact h
    · exact absurd h one_ne_zero
    · have hs := hsq 1 (Or.inr h)
      simpa using hs
  have hneg1 : (-1 : ℂ) ∈ P := by
    rcases htri Complex.I with h | h | h
    · have hs := hsq Complex.I (Or.inl h)
      rw [Complex.I_sq] at hs
      exact hs
    · exact absurd h Complex.I_ne_zero
    · have hs := hsq (-Complex.I) (Or.inl h)
      rw [show (-Complex.I) ^ 2 = Complex.I ^ 2 by ring, Complex.I_sq] at hs
      exact hs
  exact hneg_not 1 h1 hneg1

/-! ### 2. Componentwise product zero divisors -/

theorem prod_real_zero_divisors :
    ∃ a b : ℝ × ℝ, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  refine ⟨(1, 0), (0, 1), ?_, ?_, ?_⟩
  · intro h
    have := congrArg Prod.fst h
    norm_num at this
  · intro h
    have := congrArg Prod.snd h
    norm_num at this
  · apply Prod.ext <;> norm_num

/-! ### 3. Content union and singleton cardinality (§1.2) -/

/-- Content merge `A ⊠ B` is ordinary set union `A ∪ B`. -/
def contentUnion {α : Type*} (A B : Set α) : Set α := A ∪ B

theorem contentUnion_empty_right {α : Type*} (A : Set α) :
    contentUnion A ∅ = A := Set.union_empty A

theorem contentUnion_singleton_ncard {α : Type*} (x : α) :
    (contentUnion {x} ∅).ncard = 1 ∧ (contentUnion {x} ∅) ≠ ∅ := by
  rw [contentUnion, Set.union_empty]
  constructor
  · exact Set.ncard_singleton x
  · exact Set.singleton_ne_empty x

theorem zero_mem_singleton_not_mem_empty : (0 : ℕ) ∈ ({0} : Set ℕ) ∧ (0 : ℕ) ∉ (∅ : Set ℕ) := by
  simp

/-! ### 4. State indicator bookkeeping (§3.1, eqs. 25–29) -/

structure StateIndicators where
  ell : ℕ
  nu : ℕ
  eta : ℕ
  deriving DecidableEq

/-- Free quantum `u`: `(0, 1, 1)`. -/
def freeU : StateIndicators := ⟨0, 1, 1⟩

/-- Anchored quantum `a`: `(1, 1, 1)`. -/
def anchoredA : StateIndicators := ⟨1, 1, 1⟩

/-- Coupled composite `A₂ = Couple(a₁, a₂)`: `(2, 2, 1)`. -/
def coupleA2 : StateIndicators := ⟨2, 2, 1⟩

theorem freeU_indicators : freeU.ell = 0 ∧ freeU.nu = 1 ∧ freeU.eta = 1 := ⟨rfl, rfl, rfl⟩

theorem anchor_preserves_nu_changes_ell :
    freeU.nu = anchoredA.nu ∧ freeU.ell ≠ anchoredA.ell := by
  constructor <;> decide

theorem coupleA2_indicators : coupleA2.ell = 2 ∧ coupleA2.nu = 2 ∧ coupleA2.eta = 1 := ⟨rfl, rfl, rfl⟩

/-- `ν(Hold(a,u)) = 1 + 1 = 2` on the unmerged branch. -/
theorem hold_branch_nu : (1 : ℕ) + 1 = 2 := rfl

/-- Component map `(0,1) ↦ (1,1)` is not the arithmetic statement `0 + 1 = 1` applied to particle number:
`ell` increases by `1` while `nu` is fixed at `1`. -/
theorem kappa_not_arithmetic_particle_increase :
    freeU.ell + 1 = anchoredA.ell ∧ freeU.nu = anchoredA.nu ∧ anchoredA.nu = 1 ∧
      freeU.ell = 0 ∧ freeU.nu ≠ 0 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  decide

/-! ### 5. Stars-and-bars occupation counting (§6.1, eq. 53) -/

/-- Occupation-count multiplicities in a multiset of cardinality `n` (total particle number). -/
def OccupationSolution (α : Type*) (n : ℕ) :=
  {f : α →₀ ℕ // f.sum (fun _ => id) = n}

/-- Explicit bijection between `Sym α n` (cardinality-`n` multisets) and finite-support
nonnegative occupation functions of total count `n`. -/
def symOccupationEquiv (α : Type*) [DecidableEq α] (n : ℕ) :
    Sym α n ≃ OccupationSolution α n where
  toFun s := ⟨Multiset.toFinsupp s.1, by
    rw [Multiset.toFinsupp_sum_eq]
    exact s.2⟩
  invFun f := ⟨(Multiset.toFinsupp.symm f.1), by
    have hcard : Multiset.card (Multiset.toFinsupp.symm f.1) =
        (Multiset.toFinsupp.symm f.1).toFinsupp.sum (fun _ => id) :=
      (Multiset.toFinsupp_sum_eq _).symm
    rw [hcard, Multiset.toFinsupp.apply_symm_apply]
    exact f.2⟩
  left_inv s := by
    apply Subtype.ext
    exact Multiset.toFinsupp.symm_apply_apply s.1
  right_inv f := by
    apply Subtype.ext
    exact Multiset.toFinsupp.apply_symm_apply f.1

/-- For modes `0, …, M` (so `M+1` mode labels), the number of nonnegative occupation solutions with
total count `n` is `choose (M+n) n`, exactly eq. (53) of the paper. -/
theorem occupation_solution_card_eq_choose (M n : ℕ) :
    Nat.card (OccupationSolution (Fin (M + 1)) n) = (M + n).choose n := by
  classical
  rw [← Nat.card_congr (symOccupationEquiv (Fin (M + 1)) n)]
  have hnat : Nat.card (Sym (Fin (M + 1)) n) = Fintype.card (Sym (Fin (M + 1)) n) :=
    Nat.card_eq_fintype_card
  rw [hnat, Sym.card_sym_eq_choose]
  congr 1
  rw [Fintype.card_fin]
  omega

/-! ### 6. Ray transition probability invariance (§6.1, eq. 55) -/

/-- Transition probability `T([ψ],[φ])` written with real inner products `⟪ψ,ψ⟫` etc. -/
def rayTransitionProb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ψ φ : E) : ℝ :=
  ‖inner ℂ ψ φ‖ ^ 2 / ((inner ℂ ψ ψ).re * (inner ℂ φ φ).re)

theorem inner_self_re_eq_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ψ : E) : (inner ℂ ψ ψ).re = ‖ψ‖ ^ 2 := by
  have h : inner ℂ ψ ψ = ((‖ψ‖ : ℂ)) ^ 2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ
  rw [h]
  simp [pow_two, Complex.mul_re]

theorem rayTransitionProb_eq_norm_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ψ φ : E) :
    rayTransitionProb ψ φ = ‖inner ℂ ψ φ‖ ^ 2 / (‖ψ‖ ^ 2 * ‖φ‖ ^ 2) := by
  rw [rayTransitionProb, inner_self_re_eq_norm_sq, inner_self_re_eq_norm_sq]

/-- Eq. (55): transition probability is invariant under replacing representatives by nonzero multiples.
Here the denominator is given via inner products `⟪ψ,ψ⟫`, with `⟪ψ,ψ⟫.re ≠ 0` for `ψ ≠ 0`. -/
theorem rayTransitionProb_smul_invariant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ψ φ : E} (hψ : ψ ≠ 0) (hφ : φ ≠ 0) {lam mu : ℂ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) :
    rayTransitionProb (lam • ψ) (mu • φ) = rayTransitionProb ψ φ := by
  rw [rayTransitionProb_eq_norm_form, rayTransitionProb_eq_norm_form]
  have hψn : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hψ
  have hφn : ‖φ‖ ≠ 0 := norm_ne_zero_iff.mpr hφ
  have hln : ‖lam‖ ≠ 0 := norm_ne_zero_iff.mpr hlam
  have hmn : ‖mu‖ ≠ 0 := norm_ne_zero_iff.mpr hmu
  rw [inner_smul_left, inner_smul_right]
  have hnormconj : ∀ z : ℂ, ‖(starRingEnd ℂ) z‖ = ‖z‖ := fun z => by simp
  simp only [norm_mul, norm_smul, hnormconj]
  have hden1 : (‖lam‖ * ‖ψ‖) ^ 2 * (‖mu‖ * ‖φ‖) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero hln hψn)) (pow_ne_zero _ (mul_ne_zero hmn hφn))
  have hden2 : ‖ψ‖ ^ 2 * ‖φ‖ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hψn) (pow_ne_zero _ hφn)
  exact (div_eq_div_iff hden1 hden2).mpr (by ring)

end SupplementaryMath
