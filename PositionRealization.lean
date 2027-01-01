import PhysicsAlgebra
import SupplementaryMath
import QuantumStructures
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Finsupp.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Position–Realization Deviation: shared machine-checked lemmas

Connects the non-empty-seed / quantum-reduction algebra (`PhysicsAlgebra`, `SupplementaryMath`,
`QuantumStructures`) to a position–realization framework that `_analysis` can reuse:

Part A (single mode, algebraic Fock space `ℕ →₀ ℂ`):
- Weight operator `W` with `W |n⟩ = √(n+1) |n⟩` and exact factorization `c† = U ∘ W`.
- Deviation operator `Δ = c† - U`: `Δ|n⟩ = (√(n+1) - 1)|n+1⟩`, vanishing iff `n = 0`.
- No global normalization removes the deviation: `¬ ∃ c, c† = c • U`.
- Ordering of position shift and weight is non-commutative: `W ∘ U ≠ U ∘ W` (`(W∘U)|0⟩ = √2|2⟩`,
  `(U∘W)|0⟩ = |1⟩`).
- Pure shift `U` moves number eigenspaces with unit amplitude, unlike `c†`.

Part B (M+1 mode occupation labels and N-particle sectors):
- Multi-mode algebraic Fock space `MFock M` indexed by occupation labels `Fin (M+1) →₀ ℕ`;
  total number operator `NtotM` and single-mode creation `adM j` with local weight `√(f(j)+1)`.
- Basis creation jumps the sector `N → N+1`, and `adM` lands in the `N+1` number-eigenspace.
- Mode-position relabeling `relabelOcc σ` preserves total occupation sum, defines a sector
  self-equivalence `sectorRelabelEquiv`, and lifts to `Lrelabel` commuting with `NtotM` and
  intertwining creation operators: `a†_{σ(j)} ∘ R_σ = R_σ ∘ a†_j`.
- Stars-and-bars counting equals the genuine vector-space dimension (`Module.finrank`) of the
  span of sector basis vectors: `dim span{|n₁,…,n_{M+1}⟩ : Σ n_j = N} = C(M+N, N)`.
-/

open PhysicsAlgebra (BFock ket adOp Ushift numOp numOp_eigen_ket adOp_ket Ushift_ket)
open SupplementaryMath (OccupationSolution symOccupationEquiv occupation_solution_card_eq_choose)

open scoped Classical

noncomputable section

namespace PositionRealization

/-! ### Part A. Single-mode position shift vs weighted realization -/

/-- Position-diagonal weight operator `W |n⟩ = √(n+1) |n⟩`. -/
noncomputable def weightOp : BFock →ₗ[ℂ] BFock :=
  Finsupp.linearCombination ℂ (fun n => (Real.sqrt ((n : ℝ) + 1) : ℂ) • ket n)

theorem weightOp_ket (n : ℕ) :
    weightOp (ket n) = (Real.sqrt ((n : ℝ) + 1) : ℂ) • ket n := by
  simp [weightOp, ket]

/-- Exact factorization `c† = U ∘ W`: physical creation factors through pure position successor. -/
theorem adOp_eq_Ushift_comp_weightOp : adOp = Ushift.comp weightOp := by
  apply Finsupp.lhom_ext
  intro n b
  have hsingle : (Finsupp.single n b : BFock) = b • ket n := by simp [ket]
  rw [hsingle]
  simp [weightOp_ket, Ushift_ket, adOp_ket]

/-- Realization deviation operator `Δ = c† - U`. -/
noncomputable def devOp : BFock →ₗ[ℂ] BFock := adOp - Ushift

theorem ket_ne_zero (n : ℕ) : ket n ≠ 0 := by
  simp [ket]

theorem devOp_ket (n : ℕ) :
    devOp (ket n) = ((Real.sqrt ((n : ℝ) + 1) : ℂ) - 1) • ket (n + 1) := by
  rw [devOp, LinearMap.sub_apply, adOp_ket, Ushift_ket, sub_smul, one_smul]

/-- The deviation `c† - U` vanishes on a number basis vector iff it is the vacuum (`n = 0`). -/
theorem devOp_ket_eq_zero_iff (n : ℕ) : devOp (ket n) = 0 ↔ n = 0 := by
  rw [devOp_ket]
  constructor
  · intro h
    have hscalar : (Real.sqrt ((n : ℝ) + 1) : ℂ) - 1 = 0 :=
      (smul_eq_zero.mp h).resolve_right (ket_ne_zero _)
    have hc : (Real.sqrt ((n : ℝ) + 1) : ℂ) = 1 := sub_eq_zero.mp hscalar
    have hr : Real.sqrt ((n : ℝ) + 1) = 1 := by exact_mod_cast hc
    have hsq : (n : ℝ) + 1 = 1 := by
      calc (n : ℝ) + 1 = Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) :=
            (Real.mul_self_sqrt (by positivity)).symm
        _ = 1 * 1 := by rw [hr]
        _ = 1 := one_mul 1
    have hn : (n : ℝ) = 0 := by linarith
    exact_mod_cast hn
  · intro hn
    subst hn
    simp

/-- The deviation cannot be removed by a single global rescaling of the unweighted shift. -/
theorem adOp_ne_global_smul_Ushift : ¬ ∃ c : ℂ, adOp = c • Ushift := by
  rintro ⟨c, hc⟩
  have h0 := LinearMap.congr_fun hc (ket 0)
  have h1 := LinearMap.congr_fun hc (ket 1)
  simp only [LinearMap.smul_apply] at h0 h1
  rw [adOp_ket 0, Ushift_ket 0] at h0
  rw [adOp_ket 1, Ushift_ket 1] at h1
  have e0 := congrArg (fun v : BFock => v 1) h0
  norm_num [ket] at e0
  subst c
  have e1 := congrArg (fun v : BFock => v 2) h1
  norm_num [ket] at e1

/-- Position-diagonal weights and pure shifts do not commute (`W ∘ U ≠ U ∘ W`). -/
theorem weightOp_comp_Ushift_ne : weightOp.comp Ushift ≠ Ushift.comp weightOp := by
  intro h
  have h0 := LinearMap.congr_fun h (ket 0)
  have lhs : (weightOp.comp Ushift) (ket 0) = (Real.sqrt 2 : ℂ) • ket 1 := by
    rw [LinearMap.comp_apply]
    have hU : Ushift (ket (0 : ℕ)) = ket (1 : ℕ) := by simpa using Ushift_ket (0 : ℕ)
    rw [hU, weightOp_ket (1 : ℕ)]
    have hcast : (((1 : ℕ) : ℝ) + 1) = 2 := by norm_num
    rw [hcast]
  have rhs : (Ushift.comp weightOp) (ket 0) = ket 1 := by
    rw [LinearMap.comp_apply, weightOp_ket (0 : ℕ)]
    have hcast : (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
    rw [hcast]
    simp only [Real.sqrt_one, Complex.ofReal_one, one_smul]
    exact Ushift_ket (0 : ℕ)
  rw [lhs, rhs] at h0
  have e := congrArg (fun v : BFock => v (1 : ℕ)) h0
  norm_num [ket] at e

/-- Pure shift moves a number basis state to the next number eigenvalue with unit amplitude. -/
theorem numOp_Ushift_ket (n : ℕ) :
    numOp (Ushift (ket n)) = ((n + 1 : ℕ) : ℂ) • ket (n + 1) := by
  rw [Ushift_ket]
  exact numOp_eigen_ket (n + 1)

/-! ### Part B. Multi-mode occupation labels, sectors, and position relabeling -/

abbrev OccLabel (M : ℕ) : Type := Fin (M + 1) →₀ ℕ

abbrev MFock (M : ℕ) : Type := OccLabel M →₀ ℂ

noncomputable def mketM (M : ℕ) (f : OccLabel M) : MFock M := Finsupp.single f 1

private theorem singleM_eq_smul {M : ℕ} (f : OccLabel M) (b : ℂ) :
    (Finsupp.single f b : MFock M) = b • mketM M f := by
  simp [mketM]

/-- Total particle-number operator on the `(M+1)`-mode algebraic Fock space. -/
noncomputable def NtotM (M : ℕ) : MFock M →ₗ[ℂ] MFock M :=
  Finsupp.linearCombination ℂ
    (fun f => ((f.sum (fun _ => id) : ℕ) : ℂ) • mketM M f)

theorem NtotM_mketM (M : ℕ) (f : OccLabel M) :
    NtotM M (mketM M f) = ((f.sum (fun _ => id) : ℕ) : ℂ) • mketM M f := by
  simp [NtotM, mketM]

/-- Single-mode weighted creation target on occupation basis label `f` at position `j`. -/
noncomputable def adMTarget (M : ℕ) (j : Fin (M + 1)) (f : OccLabel M) : MFock M :=
  (Real.sqrt ((f j : ℝ) + 1) : ℂ) • mketM M (f + Finsupp.single j 1)

noncomputable def adM (M : ℕ) (j : Fin (M + 1)) : MFock M →ₗ[ℂ] MFock M :=
  Finsupp.linearCombination ℂ (adMTarget M j)

theorem adM_mketM (M : ℕ) (j : Fin (M + 1)) (f : OccLabel M) :
    adM M j (mketM M f) =
      (Real.sqrt ((f j : ℝ) + 1) : ℂ) • mketM M (f + Finsupp.single j 1) := by
  simp [adM, adMTarget, mketM]

theorem sum_id_add_single {M : ℕ} (f : OccLabel M) (j : Fin (M + 1)) :
    (f + Finsupp.single j 1).sum (fun _ => id) = f.sum (fun _ => id) + 1 := by
  have hzero : ∀ a : Fin (M + 1), id (0 : ℕ) = 0 := fun a => rfl
  have hadd : ∀ (a : Fin (M + 1)) (b1 b2 : ℕ), id (b1 + b2) = id b1 + id b2 :=
    fun a b1 b2 => rfl
  rw [Finsupp.sum_add_index' hzero hadd]
  simp

/-- The label update under creation raises the total occupation count by exactly one. -/
theorem adM_sector_step {M N : ℕ} {f : OccLabel M}
    (hf : f.sum (fun _ => id) = N) (j : Fin (M + 1)) :
    (f + Finsupp.single j 1).sum (fun _ => id) = N + 1 := by
  rw [sum_id_add_single, hf]

/-- Applying `a†_j` to an `N`-sector basis vector yields a vector in the `(N+1)`-eigenspace of `NtotM`. -/
theorem adM_land_in_succ_sector {M N : ℕ} {f : OccLabel M}
    (hf : f.sum (fun _ => id) = N) (j : Fin (M + 1)) :
    NtotM M (adM M j (mketM M f)) =
      ((N + 1 : ℕ) : ℂ) • adM M j (mketM M f) := by
  rw [adM_mketM]
  simp only [map_smul, NtotM_mketM, adM_sector_step hf]
  rw [smul_smul, smul_smul, mul_comm]

/-- Pushforward of an occupation label along a permutation `σ` of mode positions. -/
noncomputable def relabelOcc {M : ℕ} (σ : Equiv.Perm (Fin (M + 1))) (f : OccLabel M) : OccLabel M :=
  f.mapDomain ⇑σ

theorem relabelOcc_apply_self {M : ℕ} (σ : Equiv.Perm (Fin (M + 1))) (f : OccLabel M)
    (j : Fin (M + 1)) :
    (relabelOcc σ f) (σ j) = f j := by
  simp [relabelOcc, Finsupp.mapDomain_equiv_apply]

/-- Relabeling mode positions preserves total particle number (`sum` of occupation values). -/
theorem relabelOcc_sum {M : ℕ} (σ : Equiv.Perm (Fin (M + 1))) (f : OccLabel M) :
    (relabelOcc σ f).sum (fun _ => id) = f.sum (fun _ => id) := by
  have h1 : (relabelOcc σ f).sum (fun _ => id) =
      ∑ a : Fin (M + 1), (relabelOcc σ f) a :=
    Finsupp.sum_fintype _ _ (by intro a; rfl)
  have h2 : f.sum (fun _ => id) = ∑ a : Fin (M + 1), f a :=
    Finsupp.sum_fintype _ _ (by intro a; rfl)
  rw [h1, h2]
  simp only [relabelOcc, Finsupp.mapDomain_equiv_apply]
  simpa using Equiv.sum_comp σ.symm (fun a => f a)

theorem relabelOcc_add_single {M : ℕ} (σ : Equiv.Perm (Fin (M + 1))) (f : OccLabel M)
    (j : Fin (M + 1)) :
    relabelOcc σ (f + Finsupp.single j 1) = relabelOcc σ f + Finsupp.single (σ j) 1 := by
  simp [relabelOcc, Finsupp.mapDomain_add]

private theorem relabelOcc_comp_symm {M : ℕ} (σ : Equiv.Perm (Fin (M + 1))) (f : OccLabel M) :
    relabelOcc σ (relabelOcc σ.symm f) = f := by
  simp only [relabelOcc, ← Finsupp.mapDomain_comp]
  have hcomp : (⇑σ ∘ ⇑σ.symm) = id := by
    funext x
    exact σ.apply_symm_apply x
  rw [hcomp]
  exact Finsupp.mapDomain_id

private theorem relabelOcc_symm_comp {M : ℕ} (σ : Equiv.Perm (Fin (M + 1))) (f : OccLabel M) :
    relabelOcc σ.symm (relabelOcc σ f) = f :=
  relabelOcc_comp_symm σ.symm f

/-- Relabeling induces a self-equivalence of every fixed-`N` occupation sector. -/
noncomputable def sectorRelabelEquiv {M N : ℕ} (σ : Equiv.Perm (Fin (M + 1))) :
    OccupationSolution (Fin (M + 1)) N ≃ OccupationSolution (Fin (M + 1)) N where
  toFun s := ⟨relabelOcc σ s.1, (relabelOcc_sum σ s.1).trans s.2⟩
  invFun s := ⟨relabelOcc σ.symm s.1, (relabelOcc_sum σ.symm s.1).trans s.2⟩
  left_inv s := Subtype.ext (relabelOcc_symm_comp σ s.1)
  right_inv s := Subtype.ext (relabelOcc_comp_symm σ s.1)

/-- Linear extension of mode relabeling to multi-mode vectors (`R_σ`). -/
noncomputable def Lrelabel {M : ℕ} (σ : Equiv.Perm (Fin (M + 1))) :
    MFock M →ₗ[ℂ] MFock M :=
  Finsupp.linearCombination ℂ (fun f => mketM M (relabelOcc σ f))

theorem Lrelabel_mketM {M : ℕ} (σ : Equiv.Perm (Fin (M + 1))) (f : OccLabel M) :
    Lrelabel σ (mketM M f) = mketM M (relabelOcc σ f) := by
  simp [Lrelabel, mketM]

/-- `R_σ` commutes with total particle number: position permutation is an `N`-sector symmetry. -/
theorem Lrelabel_intertwine_NtotM {M : ℕ} (σ : Equiv.Perm (Fin (M + 1))) :
    (Lrelabel σ).comp (NtotM M) = (NtotM M).comp (Lrelabel σ) := by
  apply Finsupp.lhom_ext
  intro f b
  rw [singleM_eq_smul f b]
  simp only [LinearMap.comp_apply, map_smul, NtotM_mketM, Lrelabel_mketM]
  rw [relabelOcc_sum]

/-- Covariance of physical creation under position permutation:
`a†_{σ(j)} ∘ R_σ = R_σ ∘ a†_j` (weights attach to position roles, not intrinsic names). -/
theorem adM_intertwine_relabel {M : ℕ} (σ : Equiv.Perm (Fin (M + 1)))
    (j : Fin (M + 1)) :
    (adM M (σ j)).comp (Lrelabel σ) = (Lrelabel σ).comp (adM M j) := by
  apply Finsupp.lhom_ext
  intro f b
  rw [singleM_eq_smul f b]
  simp only [LinearMap.comp_apply, map_smul, Lrelabel_mketM, adM_mketM]
  rw [relabelOcc_apply_self, relabelOcc_add_single]

/-! ### Part C. Stars-and-bars count = sector subspace dimension -/

noncomputable instance sectorFintype (M N : ℕ) :
    Fintype (OccupationSolution (Fin (M + 1)) N) :=
  Fintype.ofEquiv (Sym (Fin (M + 1)) N) (symOccupationEquiv (Fin (M + 1)) N)

theorem sectorBasis_linearIndependent (M N : ℕ) :
    LinearIndependent ℂ
      (fun s : OccupationSolution (Fin (M + 1)) N => mketM M s.1) := by
  have hbase : LinearIndependent ℂ (fun i : OccLabel M => (Finsupp.single i (1 : ℂ) : MFock M)) :=
    Finsupp.linearIndependent_single_one (R := ℂ) (ι := OccLabel M)
  have hcomp := hbase.comp (fun s : OccupationSolution (Fin (M + 1)) N => s.1)
    Subtype.val_injective
  simpa [mketM, Function.comp_def] using hcomp

/-- The span of the `N`-particle basis vectors in `M+1` modes has dimension `C(M+N, N)`:
discrete stars-and-bars counting equals the vector-space dimension of the sector subspace. -/
theorem sector_finrank_eq_choose (M N : ℕ) :
    Module.finrank ℂ
      (Submodule.span ℂ
        (Set.range (fun s : OccupationSolution (Fin (M + 1)) N => mketM M s.1))) =
      (M + N).choose N := by
  rw [finrank_span_eq_card (sectorBasis_linearIndependent M N)]
  have hcard : Fintype.card (OccupationSolution (Fin (M + 1)) N) =
      Nat.card (OccupationSolution (Fin (M + 1)) N) :=
    Nat.card_eq_fintype_card.symm
  rw [hcard, occupation_solution_card_eq_choose]

private theorem sectorRelabelEquiv_val {M N : ℕ} (σ : Equiv.Perm (Fin (M + 1)))
    (s : OccupationSolution (Fin (M + 1)) N) :
    ((sectorRelabelEquiv σ) s).1 = relabelOcc σ s.1 := rfl

private theorem sectorRelabelEquiv_symm_val {M N : ℕ} (σ : Equiv.Perm (Fin (M + 1)))
    (s : OccupationSolution (Fin (M + 1)) N) :
    ((sectorRelabelEquiv σ.symm) s).1 = relabelOcc σ.symm s.1 := rfl

/-- Relabeling also preserves the dimension of every sector subspace:
the span of permuted sector basis vectors has the same dimension `C(M+N, N)`. -/
theorem relabeled_sector_finrank_eq_choose {M N : ℕ} (σ : Equiv.Perm (Fin (M + 1))) :
    Module.finrank ℂ
      (Submodule.span ℂ
        (Set.range (fun s : OccupationSolution (Fin (M + 1)) N =>
          Lrelabel σ (mketM M s.1)))) = (M + N).choose N := by
  have hrange : (Set.range (fun s : OccupationSolution (Fin (M + 1)) N =>
        Lrelabel σ (mketM M s.1))) =
      Set.range (fun s : OccupationSolution (Fin (M + 1)) N => mketM M s.1) := by
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨sectorRelabelEquiv σ s, ?_⟩
      rw [Lrelabel_mketM, sectorRelabelEquiv_val]
    · rintro ⟨s, rfl⟩
      refine ⟨sectorRelabelEquiv σ.symm s, ?_⟩
      rw [Lrelabel_mketM, sectorRelabelEquiv_symm_val, relabelOcc_comp_symm]
  rw [hrange]
  exact sector_finrank_eq_choose M N

end PositionRealization
