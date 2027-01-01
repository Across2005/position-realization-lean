import PositionRealization
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Counting and realization cost: machine-checked bridges for T10 and T12 (Level I)

Part D (creation powers, shift powers, inner products, and the `k!` cost ratio):
- `shiftIter k = ket k`; `createIter k = (adOp ^ k) (ket 0)`.
- Exact creation power formula `(c†)^k |0⟩ = √(k!) |k⟩` (`createIter_eq_sqrt_factorial`).
- Exact Fock inner products `⟨createIter k, createIter k⟩ = k!` and `⟨shiftIter k, shiftIter k⟩ = 1`,
  hence squared amplitude ratio `= k!`.
- Explicit vector value of the position–weight commutator `(W ∘ U - U ∘ W)|n⟩`.

Part E (Gibbs `1/N!` sandwich and exponential bound on Bose bunching):
- Rising factorial product identity and `N! * C(s+N-1, N) = s.ascFactorial N` for all `s, N`.
- Bose bunching ratio `R_s(N) = ∏_{k<N} (1 + k/s)` equals `risingProd s N / s^N` and
  equals `(N! * C(s+N-1, N)) / s^N`.
- Two-sided bounds `1 ≤ R_s(N) ≤ exp(N(N-1)/(2s))` (machine-checked, no `sorry`).
-/

open PhysicsAlgebra (BFock ket adOp Ushift numOp adOp_ket Ushift_ket numOp_eigen_ket)
open PositionRealization (weightOp weightOp_ket relabelOcc relabelOcc_apply_self Lrelabel Lrelabel_mketM mketM MFock OccLabel)

open scoped Classical

noncomputable section

namespace CountingCost

/-- Local algebraic Fock inner product on finitely supported sequences. -/
noncomputable def fockInner (u v : BFock) : ℂ :=
  u.sum fun i a => (starRingEnd ℂ a) * v i

private theorem fockInner_ket_left (m : ℕ) (v : BFock) : fockInner (ket m) v = v m := by
  simp [fockInner, ket]

private theorem fockInner_self_smul_ket (c : ℂ) (m : ℕ) :
    fockInner (c • ket m) (c • ket m) = starRingEnd ℂ c * c := by
  simp [fockInner, ket]

/-! ### Part D. Iterated creation / shift and exact `k!` cost -/

/-- Pure position shift iterated `k` times from vacuum. -/
noncomputable def shiftIter : ℕ → BFock
  | 0 => ket 0
  | k + 1 => Ushift (shiftIter k)

/-- Weighted creation iterated `k` times from vacuum. -/
noncomputable def createIter : ℕ → BFock
  | 0 => ket 0
  | k + 1 => adOp (createIter k)

theorem shiftIter_eq_ket (k : ℕ) : shiftIter k = ket k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [shiftIter, ih, Ushift_ket]

theorem createIter_eq_adOp_pow (k : ℕ) : createIter k = (adOp ^ k) (ket 0) := by
  induction k with
  | zero => simp [createIter]
  | succ k ih =>
      rw [createIter, ih, pow_succ']
      rfl

theorem createIter_eq_sqrt_factorial (k : ℕ) :
    createIter k = (Real.sqrt ((k.factorial : ℝ)) : ℂ) • ket k := by
  induction k with
  | zero =>
      simp [createIter]
  | succ k ih =>
      rw [createIter, ih, map_smul, adOp_ket, smul_smul]
      congr 1
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
      congr 1
      rw [Nat.factorial_succ k]
      push_cast
      ring

theorem createIter_inner_self (k : ℕ) :
    fockInner (createIter k) (createIter k) = (k.factorial : ℂ) := by
  rw [createIter_eq_sqrt_factorial, fockInner_self_smul_ket]
  have hstar : starRingEnd ℂ (Real.sqrt ((k.factorial : ℝ)) : ℂ) =
      (Real.sqrt ((k.factorial : ℝ)) : ℂ) := by simp
  rw [hstar, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  norm_cast

theorem shiftIter_inner_self (k : ℕ) :
    fockInner (shiftIter k) (shiftIter k) = (1 : ℂ) := by
  rw [shiftIter_eq_ket, fockInner_ket_left]
  simp [ket]

/-- Squared Fock norm ratio between `k`-fold physical creation and `k`-fold pure position shift is `k!`. -/
theorem creation_to_shift_inner_ratio (k : ℕ) :
    fockInner (createIter k) (createIter k) / fockInner (shiftIter k) (shiftIter k) =
      (k.factorial : ℂ) := by
  rw [createIter_inner_self, shiftIter_inner_self, div_one]

/-- Exact value of the position–weight commutator on a number basis vector. -/
theorem comm_weightOp_Ushift_ket (n : ℕ) :
    (weightOp.comp Ushift - Ushift.comp weightOp) (ket n) =
      ((Real.sqrt ((n : ℝ) + 2) : ℂ) - (Real.sqrt ((n : ℝ) + 1) : ℂ)) • ket (n + 1) := by
  have hleft : (weightOp.comp Ushift) (ket n) =
      (Real.sqrt ((n : ℝ) + 2) : ℂ) • ket (n + 1) := by
    have hcast : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
    rw [LinearMap.comp_apply, Ushift_ket, weightOp_ket, hcast]
  have hright : (Ushift.comp weightOp) (ket n) =
      (Real.sqrt ((n : ℝ) + 1) : ℂ) • ket (n + 1) := by
    rw [LinearMap.comp_apply, weightOp_ket, map_smul, Ushift_ket]
  rw [LinearMap.sub_apply, hleft, hright, ← sub_smul]

/-! ### Part E. Bose bunching ratio and Gibbs `1/N!` sandwich bounds -/

/-- Rising product `s(s+1)⋯(s+N-1)` as a real finite product. -/
noncomputable def risingProd (s N : ℕ) : ℝ :=
  ∏ k ∈ Finset.range N, ((s : ℝ) + (k : ℝ))

/-- Rising factorial `s.ascFactorial N` as a natural number product in `ℕ` (Mathlib `Nat.ascFactorial`). -/

theorem risingProd_eq_ascFactorial (s N : ℕ) :
    risingProd s N = ((s.ascFactorial N : ℕ) : ℝ) := by
  induction N with
  | zero => simp [risingProd]
  | succ N ih =>
      calc risingProd s (N + 1) = risingProd s N * ((s : ℝ) + (N : ℝ)) := by
            simp only [risingProd, Finset.prod_range_succ]
        _ = ((s.ascFactorial N : ℕ) : ℝ) * ((s : ℝ) + (N : ℝ)) := by rw [ih]
        _ = ((s.ascFactorial (N + 1) : ℕ) : ℝ) := by
            rw [Nat.ascFactorial_succ]
            push_cast
            ring

/-- Exact factorial identity `N! * C(s + N - 1, N) = s.ascFactorial N` for all `s, N`. -/
theorem factorial_mul_choose_eq_ascFactorial (s N : ℕ) :
    N.factorial * (s + N - 1).choose N = s.ascFactorial N := by
  exact (Nat.ascFactorial_eq_factorial_mul_choose' s N).symm

/-- Bose bunching ratio `R_s(N) = ∏_{k<N} (1 + k/s)`. -/
noncomputable def risingRatio (s N : ℕ) : ℝ :=
  ∏ k ∈ Finset.range N, (1 + (k : ℝ) / (s : ℝ))

theorem risingRatio_eq_div (s N : ℕ) (hs : 0 < s) :
    risingRatio s N = risingProd s N / (s : ℝ) ^ N := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hs
  have hconst : ∏ _k ∈ Finset.range N, (s : ℝ) = (s : ℝ) ^ N := by simp
  rw [risingRatio, risingProd, ← hconst, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [add_div, div_self hs']

theorem risingRatio_eq_factorial_choose_div (s N : ℕ) (hs : 1 ≤ s) :
    risingRatio s N =
      ((N.factorial * (s + N - 1).choose N : ℕ) : ℝ) / (s : ℝ) ^ N := by
  rw [risingRatio_eq_div s N (by omega), risingProd_eq_ascFactorial,
    ← factorial_mul_choose_eq_ascFactorial s N]

/-- Lower bound `1 ≤ R_s(N)`: Bose occupation count exceeds the Gibbs-corrected count `s^N / N!`. -/
theorem one_le_risingRatio (s N : ℕ) (hs : 0 < s) : 1 ≤ risingRatio s N := by
  rw [risingRatio]
  apply Finset.one_le_prod₀
  intro k _
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hks : (0 : ℝ) ≤ (k : ℝ) / (s : ℝ) := div_nonneg hk (le_of_lt hsR)
  linarith

private theorem sum_range_id_real (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- Upper bound `R_s(N) ≤ exp(N(N-1)/(2s))`: exponential bound on Bose enhancement over `s^N / N!`. -/
theorem risingRatio_le_exp (s N : ℕ) (hs : 0 < s) :
    risingRatio s N ≤ Real.exp ((N : ℝ) * ((N : ℝ) - 1) / (2 * (s : ℝ))) := by
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hnonneg : ∀ k ∈ Finset.range N, (0 : ℝ) ≤ 1 + (k : ℝ) / (s : ℝ) := by
    intro k _
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have : (0 : ℝ) ≤ (k : ℝ) / (s : ℝ) := div_nonneg hk (le_of_lt hsR)
    linarith
  have hleexp : ∀ k ∈ Finset.range N, (1 + (k : ℝ) / (s : ℝ)) ≤ Real.exp ((k : ℝ) / (s : ℝ)) := by
    intro k _
    have h := Real.add_one_le_exp ((k : ℝ) / (s : ℝ))
    linarith
  rw [risingRatio]
  calc ∏ k ∈ Finset.range N, (1 + (k : ℝ) / (s : ℝ))
      ≤ ∏ k ∈ Finset.range N, Real.exp ((k : ℝ) / (s : ℝ)) :=
        Finset.prod_le_prod₀ hnonneg hleexp
    _ = Real.exp (∑ k ∈ Finset.range N, (k : ℝ) / (s : ℝ)) := (Real.exp_sum _ _).symm
    _ = Real.exp ((N : ℝ) * ((N : ℝ) - 1) / (2 * (s : ℝ))) := by
        congr 1
        rw [← Finset.sum_div, sum_range_id_real]
        ring

/-- Combined two-sided exponential sandwich `1 ≤ R_s(N) ≤ exp(N(N-1)/(2s))`. -/
theorem risingRatio_sandwich (s N : ℕ) (hs : 0 < s) :
    1 ≤ risingRatio s N ∧
      risingRatio s N ≤ Real.exp ((N : ℝ) * ((N : ℝ) - 1) / (2 * (s : ℝ))) :=
  ⟨one_le_risingRatio s N hs, risingRatio_le_exp s N hs⟩

/-! ### Part F. Finite probability entropy bound `H(p) ≤ ln χ` and sharpness -/

/-- Shannon differential-form entropy on a finite positive probability vector (`-∑ pᵢ log pᵢ`). -/
noncomputable def probEntropy {χ : ℕ} (p : Fin χ → ℝ) : ℝ :=
  -∑ i, p i * Real.log (p i)

/-- Maximum-entropy bound for `χ` outcomes: for `pᵢ > 0` summing to `1`, `H(p) ≤ ln χ`. -/
theorem probEntropy_le_log {χ : ℕ} (hχ : 1 ≤ χ) (p : Fin χ → ℝ)
    (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) :
    probEntropy p ≤ Real.log (χ : ℝ) := by
  have hχR : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
  have hχ0 : (χ : ℝ) ≠ 0 := ne_of_gt hχR
  have hterm : ∀ i ∈ Finset.univ, p i - 1 / (χ : ℝ) ≤ p i * Real.log ((χ : ℝ) * p i) := by
    intro i _
    have hpi := hp i
    have hpi0 : p i ≠ 0 := ne_of_gt hpi
    have hlog := Real.one_sub_inv_le_log_of_pos (mul_pos hχR hpi)
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpi)
    have hinv : p i * (1 - ((χ : ℝ) * p i)⁻¹) = p i - 1 / (χ : ℝ) := by
      field_simp [hpi0, hχ0]
    rwa [hinv] at hmul
  have hsumle := Finset.sum_le_sum hterm
  have hlhs : (∑ i : Fin χ, (p i - 1 / (χ : ℝ))) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hχ0]
    ring
  have hrhs : (∑ i : Fin χ, p i * Real.log ((χ : ℝ) * p i)) =
      Real.log (χ : ℝ) + ∑ i : Fin χ, p i * Real.log (p i) := by
    have h1 : ∀ i : Fin χ, p i * Real.log ((χ : ℝ) * p i) =
        Real.log (χ : ℝ) * p i + p i * Real.log (p i) := fun i => by
      rw [Real.log_mul (ne_of_gt hχR) (ne_of_gt (hp i)), mul_add]
      ring
    simp only [h1, Finset.sum_add_distrib]
    rw [← Finset.mul_sum]
    simp [hsum]
  rw [hlhs, hrhs] at hsumle
  rw [probEntropy]
  linarith

/-- Uniform distribution on `χ` outcomes attains the bound `H(1/χ,…,1/χ) = ln χ` (sharpness). -/
theorem probEntropy_uniform {χ : ℕ} (hχ : 1 ≤ χ) :
    probEntropy (fun _ : Fin χ => (1 : ℝ) / (χ : ℝ)) = Real.log (χ : ℝ) := by
  have hχR : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
  have hχ0 : (χ : ℝ) ≠ 0 := ne_of_gt hχR
  rw [probEntropy]
  simp only [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (ne_of_gt hχR), Real.log_one, zero_sub,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hχ0]

/-! ### Part G. Exact point spectrum and non-degeneracy of the number operator -/

/-- Coordinate formula for the diagonal number operator on finitely supported sequences. -/
theorem numOp_apply_coord (u : BFock) (m : ℕ) : (numOp u) m = (m : ℂ) * u m := by
  have hket : ∀ i : ℕ, (ket i) m = if i = m then (1 : ℂ) else 0 := by
    intro i
    by_cases h : i = m <;> simp [ket, h]
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g ihf ihg =>
      simp only [map_add, Finsupp.add_apply, ihf, ihg]
      ring
  | single k c =>
      have hs : (Finsupp.single k c : BFock) = c • ket k := by simp [ket]
      rw [hs, map_smul, numOp_eigen_ket]
      simp only [Finsupp.smul_apply, smul_eq_mul, hket]
      by_cases hkm : k = m
      · subst hkm
        simp [mul_comm]
      · simp [hkm]

/-- Exact point spectrum of `numOp` on algebraic Fock space: every eigenvalue on a nonzero vector is a
natural number, and every eigenvector is a nonzero scalar multiple of a single number basis vector
(1-dimensional eigenspaces, hence non-degenerate spectrum `ℕ`). -/
theorem numOp_eigen_nat_iff {u : BFock} {lam : ℂ} (hu : u ≠ 0) :
    numOp u = lam • u ↔ ∃ (m : ℕ) (c : ℂ), c ≠ 0 ∧ lam = (m : ℂ) ∧ u = c • ket m := by
  constructor
  · intro h
    have hex : ∃ m : ℕ, u m ≠ 0 := by
      by_contra hcon
      apply hu
      apply Finsupp.ext
      intro m
      simp only [Finsupp.zero_apply]
      by_contra hm
      exact hcon ⟨m, hm⟩
    obtain ⟨m, hm⟩ := hex
    have hc := congrArg (fun v : BFock => v m) h
    rw [numOp_apply_coord, Finsupp.smul_apply, smul_eq_mul] at hc
    have hlam : lam = (m : ℂ) := mul_right_cancel₀ hm hc.symm
    refine ⟨m, u m, hm, hlam, ?_⟩
    apply Finsupp.ext
    intro j
    by_cases hjm : j = m
    · subst hjm
      simp [ket]
    · have hcast : (j : ℂ) ≠ (m : ℂ) := by
        exact_mod_cast hjm
      have cj := congrArg (fun v : BFock => v j) h
      rw [numOp_apply_coord, Finsupp.smul_apply, smul_eq_mul, hlam] at cj
      have huj : u j = 0 := by
        have hmul : ((j : ℂ) - (m : ℂ)) * u j = 0 := by
          calc ((j : ℂ) - (m : ℂ)) * u j = (j : ℂ) * u j - (m : ℂ) * u j := by ring
            _ = 0 := sub_eq_zero.mpr cj
        rcases mul_eq_zero.mp hmul with h0 | h0
        · exact absurd (sub_eq_zero.mp h0) hcast
        · exact h0
      simp [ket, hjm, huj]
  · rintro ⟨m, c, hc0, rfl, rfl⟩
    simp [map_smul, numOp_eigen_ket, smul_smul, mul_comm]

/-- A nonzero eigenvector of `numOp` has a unique eigenvalue. -/
theorem numOp_eigenvalue_unique {u : BFock} {l1 l2 : ℂ}
    (h1 : numOp u = l1 • u) (h2 : numOp u = l2 • u) (hu : u ≠ 0) : l1 = l2 := by
  have hs : (l1 - l2) • u = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr (h1.symm.trans h2)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right hu)

/-! ### Part H. Particle-slot permutation invariance vs mode-position relabeling -/

/-- Occupation count vector of a labelled tuple `t` of `N` particle slots over `s` modes. -/
def labelCount {N s : ℕ} (t : Fin N → Fin s) (j : Fin s) : ℕ :=
  ∑ i : Fin N, if t i = j then 1 else 0

theorem labelCount_sum {N s : ℕ} (t : Fin N → Fin s) :
    ∑ j, labelCount t j = N := by
  simp only [labelCount]
  rw [Finset.sum_comm]
  simp

/-- Particle-slot permutation leaves the occupation label of a tuple completely invariant:
exchanging particle names changes no occupation state. -/
theorem labelCount_comp_perm {N s : ℕ} (π : Equiv.Perm (Fin N)) (t : Fin N → Fin s) :
    labelCount (fun i => t (π i)) = labelCount t := by
  funext j
  unfold labelCount
  exact Equiv.sum_comp π (fun i => if t i = j then (1 : ℕ) else 0)

theorem relabelOcc_injective {M : ℕ} (σ : Equiv.Perm (Fin (M + 1))) :
    Function.Injective (relabelOcc (M := M) σ) := by
  intro f g hfg
  apply Finsupp.ext
  intro j
  have h1 := congrArg (fun v => v (σ j)) hfg
  rw [relabelOcc_apply_self, relabelOcc_apply_self] at h1
  exact h1

/-- Exact fixed-point criterion: a mode-position relabeling fixes a label iff the label is symmetric
under that permutation. Mode relabelings therefore act non-trivially on generic basis states. -/
theorem relabelOcc_eq_self_iff {M : ℕ} (σ : Equiv.Perm (Fin (M + 1))) (f : OccLabel M) :
    relabelOcc σ f = f ↔ ∀ j, f (σ j) = f j := by
  constructor
  · intro h j
    have hval := congrArg (fun v => v (σ j)) h
    rw [relabelOcc_apply_self] at hval
    exact hval.symm
  · intro h
    apply Finsupp.ext
    intro k
    simp only [relabelOcc, Finsupp.mapDomain_equiv_apply]
    have hk := h (σ.symm k)
    rw [Equiv.apply_symm_apply] at hk
    exact hk.symm

theorem relabelOcc_ne_of_value_ne {M : ℕ} (σ : Equiv.Perm (Fin (M + 1))) (f : OccLabel M)
    (j : Fin (M + 1)) (hne : f j ≠ f (σ j)) : relabelOcc σ f ≠ f := by
  intro heq
  exact hne (((relabelOcc_eq_self_iff σ f).mp heq j).symm)

/-- Inner product on multi-mode finitely supported vectors. -/
noncomputable def mfockInner {M : ℕ} (u v : MFock M) : ℂ :=
  u.sum fun i a => (starRingEnd ℂ a) * v i

private theorem mfockInner_ket_left {M : ℕ} (f : OccLabel M) (v : MFock M) :
    mfockInner (mketM M f) v = v f := by
  simp [mfockInner, mketM]

theorem mfockInner_mketM {M : ℕ} (f g : OccLabel M) :
    mfockInner (mketM M f) (mketM M g) = if f = g then (1 : ℂ) else 0 := by
  rw [mfockInner_ket_left]
  by_cases h : f = g <;> simp [mketM, h]

/-- `R_σ` preserves inner products of basis states (unitary on sector basis spaces): mode-position
relabeling is a unitary permutation representation, in contrast to particle-label invariance. -/
theorem Lrelabel_basis_inner_preserved {M : ℕ} (σ : Equiv.Perm (Fin (M + 1))) (f g : OccLabel M) :
    mfockInner (Lrelabel σ (mketM M f)) (Lrelabel σ (mketM M g)) =
      mfockInner (mketM M f) (mketM M g) := by
  rw [Lrelabel_mketM, Lrelabel_mketM, mfockInner_mketM, mfockInner_mketM]
  simp [(relabelOcc_injective σ).eq_iff]

end CountingCost
