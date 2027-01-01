import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Mathematical-physics algebra verifications (§1.1, §1.2, §2.3)

All proofs below are elementary algebraic / analytic identities proved from definitions,
without modifying any standard physical theory:

1. Non-real anchor `u* = -(1+i)/√2`: `(u*)² = i`, `‖u*‖ = 1`, `u*` is not real, conjugate square `= -i`.
2. Two orthogonal projections `P_R, P_I` and rotation `J` on `ℝ²`: idempotence, mutual annihilation,
   sum `= I`, `J² = -I`, `det J = 1` (rotation invertible, projection collapses dimension).
3. Scale limit `z_ε = ε z → 0` as `ε → 0+` while `ε z ≠ 0` for every finite `ε > 0` and `z ≠ 0`.
4. Bosonic ladder operators on the algebraic (finitely supported) Fock space `ℕ →₀ ℂ`:
   basis action formulas, `[c, c†] = I` (`annOp ∘ adOp - adOp ∘ annOp = id`), and `N̂ e_n = n e_n`.
5. Unweighted shift `U` and lowering shift `D`: `D ∘ U = id`, `U ∘ D ≠ id`, `U` injective and not surjective
   (pure index successor, contrasted with weighted `c†` whose coefficient `√(n+1)` is non-1 in general).
6. Fermionic single-mode operators as `2 × 2` complex matrices: `c² = 0`, `(c†)² = 0`, `{c, c†} = I`,
   `N = c† c` with spectrum on basis states `{0, 1}`.
-/

open scoped Classical

universe u

namespace PhysicsAlgebra

/-! ### 1. Anchor `u*` and scale limit -/

noncomputable def uStarC : ℂ :=
  (↑(-(1 / Real.sqrt 2)) : ℂ) * (1 + Complex.I)

private theorem c_square : (-(1 / Real.sqrt 2)) * (-(1 / Real.sqrt 2)) = (1 / 2 : ℝ) := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  field_simp
  nlinarith [hsq]

private theorem uStarC_re : uStarC.re = -(1 / Real.sqrt 2) := by
  simp only [uStarC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  ring

theorem uStarC_im : uStarC.im = -(1 / Real.sqrt 2) := by
  simp only [uStarC, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  ring

theorem uStarC_mul_self : uStarC * uStarC = Complex.I := by
  apply Complex.ext
  · rw [Complex.mul_re, uStarC_re, uStarC_im, Complex.I_re]
    ring
  · rw [Complex.mul_im, uStarC_re, uStarC_im, Complex.I_im]
    nlinarith [c_square]

theorem uStarC_im_ne_zero : uStarC.im ≠ 0 := by
  rw [uStarC_im]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  intro h
  have : (0 : ℝ) = 1 / Real.sqrt 2 := by linarith
  linarith

theorem uStarC_not_real (r : ℝ) : (r : ℂ) ≠ uStarC := by
  intro h
  have him : (0 : ℝ) = uStarC.im := congrArg Complex.im h
  exact uStarC_im_ne_zero him.symm

theorem uStarC_normSq : Complex.normSq uStarC = 1 := by
  rw [Complex.normSq_apply, uStarC_re, uStarC_im]
  nlinarith [c_square]

theorem uStarC_norm : ‖uStarC‖ = 1 := by
  have h1 : ‖uStarC‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact uStarC_normSq
  have hnn : (0 : ℝ) ≤ ‖uStarC‖ := norm_nonneg _
  nlinarith

theorem uStarC_conj_sq : (starRingEnd ℂ) uStarC * (starRingEnd ℂ) uStarC = -Complex.I := by
  have h := congrArg (starRingEnd ℂ) uStarC_mul_self
  simpa [map_mul] using h

theorem scale_limit_at_zero (z : ℂ) :
    Filter.Tendsto (fun ε : ℝ => (ε : ℂ) * z) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc : Continuous (fun ε : ℝ => (ε : ℂ) * z) :=
    Complex.continuous_ofReal.mul continuous_const
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

theorem scale_nonzero (z : ℂ) (hz : z ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (ε : ℂ) * z ≠ 0 := by
  apply mul_ne_zero
  · exact_mod_cast ne_of_gt hε
  · exact hz

/-! ### 2. Orthogonal projections and rotation matrices on `ℝ²` -/

noncomputable def PR : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
noncomputable def PI : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
noncomputable def Jrot : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]

set_option linter.unusedSimpArgs false in
theorem PR_idempotent : PR * PR = PR := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [PR, Matrix.mul_apply, Fin.sum_univ_two]

theorem PI_idempotent : PI * PI = PI := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [PI, Matrix.mul_apply, Fin.sum_univ_two]

theorem PR_mul_PI_zero : PR * PI = 0 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [PR, PI, Matrix.mul_apply, Fin.sum_univ_two]

theorem PI_mul_PR_zero : PI * PR = 0 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [PR, PI, Matrix.mul_apply, Fin.sum_univ_two]

set_option linter.unusedSimpArgs false in
theorem PR_add_PI : PR + PI = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [PR, PI, Matrix.one_apply]

set_option linter.unusedSimpArgs false in
theorem Jrot_square : Jrot * Jrot = -1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [Jrot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem Jrot_det_one : Jrot.det = 1 := by
  simp [Jrot, Matrix.det_fin_two]

/-- Distinct images and rank collapse: projection `P_I` maps `e_0` to `0` whereas `J` maps `e_0` to `e_1`. -/
theorem PI_kills_first_basis :
    PI.mulVec (![1, 0] : Fin 2 → ℝ) = (0 : Fin 2 → ℝ) := by
  funext i
  fin_cases i <;> simp [PI, Matrix.mulVec, Fin.sum_univ_two, dotProduct]

theorem Jrot_maps_first_to_second :
    Jrot.mulVec (![1, 0] : Fin 2 → ℝ) = (![0, 1] : Fin 2 → ℝ) := by
  funext i
  fin_cases i <;> simp [Jrot, Matrix.mulVec, Fin.sum_univ_two, dotProduct]

/-! ### 3. Bosonic ladder operators on algebraic Fock space `ℕ →₀ ℂ` -/

abbrev BFock : Type := ℕ →₀ ℂ

noncomputable def ket (n : ℕ) : BFock := Finsupp.single n 1

private theorem single_eq_smul_ket (n : ℕ) (b : ℂ) : Finsupp.single n b = b • ket n := by
  simp [ket]

noncomputable def adTarget : ℕ → BFock :=
  fun n => (Real.sqrt ((n : ℝ) + 1) : ℂ) • ket (n + 1)

noncomputable def annTarget : ℕ → BFock :=
  fun n => match n with
    | 0 => 0
    | m + 1 => (Real.sqrt ((m : ℝ) + 1) : ℂ) • ket m

noncomputable def adOp : BFock →ₗ[ℂ] BFock := Finsupp.linearCombination ℂ adTarget
noncomputable def annOp : BFock →ₗ[ℂ] BFock := Finsupp.linearCombination ℂ annTarget
noncomputable def numOp : BFock →ₗ[ℂ] BFock := adOp.comp annOp

theorem adOp_ket (n : ℕ) :
    adOp (ket n) = (Real.sqrt ((n : ℝ) + 1) : ℂ) • ket (n + 1) := by
  simp [adOp, adTarget, ket]

theorem annOp_ket_zero : annOp (ket 0) = 0 := by
  simp [annOp, annTarget, ket]

theorem annOp_ket_succ (m : ℕ) :
    annOp (ket (m + 1)) = (Real.sqrt ((m : ℝ) + 1) : ℂ) • ket m := by
  simp [annOp, annTarget, ket]

private theorem sqrt_sq_complex (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

private theorem prod_ann_ad_ket (n : ℕ) :
    annOp (adOp (ket n)) =
      ((Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ)) • ket n := by
  rw [adOp_ket, map_smul]
  rw [annOp_ket_succ n, smul_smul]

/-- Canonical commutation relation on basis vectors: `c c† e_n - c† c e_n = e_n`. -/
theorem ccr_on_ket (n : ℕ) :
    annOp (adOp (ket n)) - adOp (annOp (ket n)) = ket n := by
  cases n with
  | zero =>
    rw [prod_ann_ad_ket, annOp_ket_zero, map_zero, sub_zero]
    have h0 : (Real.sqrt (((0 : ℕ) : ℝ) + 1) : ℂ) * (Real.sqrt (((0 : ℕ) : ℝ) + 1) : ℂ) = 1 := by
      rw [sqrt_sq_complex _ (by positivity)]
      norm_num
    rw [h0, one_smul]
  | succ m =>
    have e2 : adOp (annOp (ket (m + 1))) =
        ((Real.sqrt ((m : ℝ) + 1) : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ)) • ket (m + 1) := by
      rw [annOp_ket_succ m, map_smul, adOp_ket m, smul_smul]
    rw [prod_ann_ad_ket, e2, ← sub_smul]
    rw [sqrt_sq_complex _ (by positivity), sqrt_sq_complex _ (by positivity)]
    apply Eq.trans _ (one_smul ℂ (ket (m + 1)))
    congr 1
    push_cast
    ring

/-- Canonical commutation relation `[c, c†] = I` on algebraic Fock space. -/
theorem boson_ccr : annOp.comp adOp - adOp.comp annOp = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro n b
  rw [single_eq_smul_ket]
  simp only [map_smul, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
  rw [ccr_on_ket n]

/-- Particle number operator eigenvalue equation `N̂ |n⟩ = n |n⟩`. -/
theorem numOp_eigen_ket (n : ℕ) : numOp (ket n) = (n : ℂ) • ket n := by
  cases n with
  | zero =>
    simp [numOp, annOp_ket_zero]
  | succ m =>
    simp only [numOp, LinearMap.comp_apply, annOp_ket_succ, map_smul, adOp_ket]
    rw [smul_smul]
    congr 1
    rw [sqrt_sq_complex _ (by positivity)]
    push_cast
    ring

theorem vacuum_eigen : numOp (ket 0) = (0 : ℂ) • ket 0 := by
  simpa using numOp_eigen_ket 0

theorem vacuum_vec_ne_zero : ket 0 ≠ 0 := by
  simp [ket]

/-- Unweighted pure index successor and predecessor on basis states. -/
noncomputable def shiftTarget : ℕ → BFock := fun n => ket (n + 1)
noncomputable def downTarget : ℕ → BFock := fun n => match n with | 0 => 0 | m + 1 => ket m

noncomputable def Ushift : BFock →ₗ[ℂ] BFock := Finsupp.linearCombination ℂ shiftTarget
noncomputable def Ddown : BFock →ₗ[ℂ] BFock := Finsupp.linearCombination ℂ downTarget

theorem Ushift_ket (n : ℕ) : Ushift (ket n) = ket (n + 1) := by
  simp [Ushift, shiftTarget, ket]

theorem Ddown_ket_zero : Ddown (ket 0) = 0 := by
  simp [Ddown, downTarget, ket]

theorem Ddown_ket_succ (m : ℕ) : Ddown (ket (m + 1)) = ket m := by
  simp [Ddown, downTarget, ket]

theorem D_apply_U_ket (n : ℕ) : Ddown (Ushift (ket n)) = ket n := by
  rw [Ushift_ket]
  exact Ddown_ket_succ n

/-- Pure shift inverse relation `D ∘ U = id`. -/
theorem D_comp_U : Ddown.comp Ushift = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro n b
  rw [single_eq_smul_ket]
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [map_smul, map_smul, D_apply_U_ket]

/-- `U ∘ D ≠ id` because vacuum is annihilated on the left and not on the right. -/
theorem U_comp_D_ne_id : Ushift.comp Ddown ≠ LinearMap.id := by
  intro h
  have h0 := LinearMap.congr_fun h (ket 0)
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Ddown_ket_zero, map_zero] at h0
  exact vacuum_vec_ne_zero h0.symm

theorem Ushift_injective : Function.Injective Ushift := by
  intro x y hxy
  have h1 : Ddown (Ushift x) = x := by
    have := LinearMap.congr_fun D_comp_U x
    exact this
  have h2 : Ddown (Ushift y) = y := by
    have := LinearMap.congr_fun D_comp_U y
    exact this
  rw [← h1, ← h2, hxy]

theorem Ushift_not_surjective : ¬ Function.Surjective Ushift := by
  intro hs
  obtain ⟨v, hv⟩ := hs (ket 0)
  -- show ket 0 not in range of Ushift: if U v = ket 0 then applying D gives v = D(ket 0) = 0 then U 0 = 0 ≠ ket 0
  have h1 : Ddown (Ushift v) = v := LinearMap.congr_fun D_comp_U v
  rw [hv, Ddown_ket_zero] at h1
  subst h1
  rw [map_zero] at hv
  exact vacuum_vec_ne_zero hv.symm

/-! ### 4. Fermionic single-mode operators as `2 × 2` matrices -/

noncomputable def fAnn : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
noncomputable def fCreate : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 0]]

theorem ferm_ann_sq : fAnn * fAnn = 0 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [fAnn, Matrix.mul_apply, Fin.sum_univ_two]

theorem ferm_create_sq : fCreate * fCreate = 0 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [fCreate, Matrix.mul_apply, Fin.sum_univ_two]

set_option linter.unusedSimpArgs false in
theorem ferm_anticommutator : fAnn * fCreate + fCreate * fAnn = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [fAnn, fCreate, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

set_option linter.unusedSimpArgs false in
theorem ferm_num_matrix : fCreate * fAnn = Matrix.of ![![0, 0], ![0, 1]] := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [fAnn, fCreate, Matrix.mul_apply, Fin.sum_univ_two]

theorem ferm_num_eigen_one :
    (fCreate * fAnn).mulVec (![0, 1] : Fin 2 → ℂ) = (1 : ℂ) • (![0, 1] : Fin 2 → ℂ) := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, Fin.sum_univ_two, dotProduct, fCreate, fAnn, Matrix.mul_apply]

theorem ferm_num_eigen_zero :
    (fCreate * fAnn).mulVec (![1, 0] : Fin 2 → ℂ) = (0 : ℂ) • (![1, 0] : Fin 2 → ℂ) := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, Fin.sum_univ_two, dotProduct, fCreate, fAnn, Matrix.mul_apply]

end PhysicsAlgebra
