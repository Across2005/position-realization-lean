import QnPeano
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hilbert/Fock structure instances, mode occupation transfer, JC sector algebra,
# double commutant set algebra, and classical identity in the Q-model (Sections 2.3, 3.3, 5.2, 6.5, 7)

Verified here by machine:
1. `ℓ²(ℕ, ℂ)` inner product space and completeness instances (Mathlib typeclass synthesis).
   Note: separability via Gaussian-rational finite-support sequences is proved analytically on paper;
   Mathlib here does not expose `SeparableSpace (ℓ²(ℕ, ℂ))` as a direct instance, so we do not claim it here.
   Instead we machine-verify countability and `ℵ₀`-cardinality of the occupation-label type `ℕ →₀ ℕ`
   (which indexes the symmetric Fock basis and underlies the separability counting argument).
2. Two-mode single-excitation transfer: `|1_f,0_a⟩` and `|0_f,1_a⟩` are distinct vectors with distinct
   occupation labels but the SAME total-number eigenvalue `1`; exchange matrix commutes with `N_tot`
   and swaps the two basis vectors.
3. Jaynes–Cummings 3-state sector `{|1,g⟩, |0,e⟩, |0,g⟩}` (eqs. 39–40):
   `[H, N_exc] = 0` as exact matrices for all real `ω_c, ω_a, ħ, g`;
   `H_int/ħ` maps `|1,g⟩ ↦ g|0,e⟩` and `|0,e⟩ ↦ g|1,g⟩`, matrix element `= g ≠ 0` when `g ≠ 0`;
   `|0,g⟩` is a zero-eigenvalue dark state for both `N_exc` and `H`.
4. Double commutant set inclusion `A ⊆ A''`, antitonicity, and monotonicity over any `Mul` structure
   (the weak-topology von Neumann bicommutant theorem itself is cited, not re-proven here).
5. Classical identity and substitutivity on the `Q_n` sequence (contrast with Takeuti quantum set theory
   and Krause quasi-set theory / non-reflexive logic): `Q_n = Q_n`, substitution of equals in arbitrary
   predicates, and pairwise distinctness for distinct indices.
-/

open scoped lp Cardinal

universe u

namespace QuantumStructures

/-! ### 1. `ℓ²` instances and countable occupation-label sets -/

noncomputable instance (priority := 100) l2ComplexInnerProductSpace : InnerProductSpace ℂ (ℓ²(ℕ, ℂ)) :=
  inferInstance

theorem l2ComplexCompleteSpace : CompleteSpace (ℓ²(ℕ, ℂ)) := by
  infer_instance

theorem occLabels_countable : Countable (ℕ →₀ ℕ) := by
  infer_instance

theorem occLabels_infinite : Infinite (ℕ →₀ ℕ) := by
  exact Infinite.of_injective (fun n : ℕ => Finsupp.single 0 n) (by
    intro a b h
    have h0 := congrArg (fun f : ℕ →₀ ℕ => f 0) h
    simpa using h0)

theorem occLabels_card_aleph0 : #(ℕ →₀ ℕ) = (ℵ₀ : Cardinal.{0}) :=
  Cardinal.mk_eq_aleph0 (ℕ →₀ ℕ)

/-- Cardinality of a product ignores order (`|A × B| = |B × A|`), unlike ordered pair position. -/
theorem product_card_comm (A B : Type u) : #(A × B) = #(B × A) :=
  Cardinal.mk_congr (Equiv.prodComm A B)

/-! ### 2. Mode occupation transfer on two-mode Fock basis -/

abbrev TwoModeFock : Type := (ℕ × ℕ) →₀ ℂ

noncomputable def ket2 (n₁ n₂ : ℕ) : TwoModeFock := Finsupp.single (n₁, n₂) 1

noncomputable def Ntot : TwoModeFock →ₗ[ℂ] TwoModeFock :=
  Finsupp.linearCombination ℂ (fun p : ℕ × ℕ => ((p.1 + p.2 : ℕ) : ℂ) • ket2 p.1 p.2)

theorem Ntot_ket2 (n₁ n₂ : ℕ) :
    Ntot (ket2 n₁ n₂) = ((n₁ + n₂ : ℕ) : ℂ) • ket2 n₁ n₂ := by
  simp [Ntot, ket2]

theorem Ntot_eigen_10 : Ntot (ket2 1 0) = (1 : ℂ) • ket2 1 0 := by
  rw [Ntot_ket2]
  norm_num

theorem Ntot_eigen_01 : Ntot (ket2 0 1) = (1 : ℂ) • ket2 0 1 := by
  rw [Ntot_ket2]
  norm_num

/-- Occupation labels and state vectors change under mode transfer even though `N_tot` stays `1`. -/
theorem transfer_states_distinct : ket2 1 0 ≠ ket2 0 1 := by
  intro h
  have hval := congrArg (fun f : TwoModeFock => f (1, 0)) h
  simp [ket2] at hval

/-- Exchange operator matrix on `span{|1,0⟩, |0,1⟩}` and total number `= I`. -/
noncomputable def Xex : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
noncomputable def NfMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
noncomputable def NaMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]

theorem Nf_add_Na_eq_one : NfMat + NaMat = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [NfMat, NaMat]

theorem Xex_comm_Ntot : Xex * (NfMat + NaMat) = (NfMat + NaMat) * Xex := by
  rw [Nf_add_Na_eq_one]
  simp

theorem Xex_swaps_forward : Xex.mulVec ![1, 0] = ![0, 1] := by
  funext i
  fin_cases i <;> simp [Xex, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem Xex_swaps_backward : Xex.mulVec ![0, 1] = ![1, 0] := by
  funext i
  fin_cases i <;> simp [Xex, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### 3. Jaynes–Cummings excitation conservation and dark state (eqs. 39–40) -/

/-- Excitation number on basis order `(|1,g⟩, |0,e⟩, |0,g⟩)`. -/
noncomputable def Nexc3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]

/-- Interaction `H_int / ħ` restricted to the three lowest single-excitation/vacuum states. -/
noncomputable def Hint3 (g : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, g, 0], ![g, 0, 0], ![0, 0, 0]]

/-- Free energy part `H_0 = ħ ω_c a†a + ħ ω_a |e⟩⟨e|` on the same basis. -/
noncomputable def Hfree3 (ωc ωa ħ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![ħ * ωc, 0, 0], ![0, ħ * ωa, 0], ![0, 0, 0]]

noncomputable def Hjc3 (ωc ωa ħ g : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Hfree3 ωc ωa ħ + Hint3 g

theorem Hint3_comm_Nexc3 (g : ℝ) : Hint3 g * Nexc3 = Nexc3 * Hint3 g := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Hint3, Nexc3, Matrix.mul_apply, Fin.sum_univ_three]

theorem Hjc3_comm_Nexc3 (ωc ωa ħ g : ℝ) :
    Hjc3 ωc ωa ħ g * Nexc3 = Nexc3 * Hjc3 ωc ωa ħ g := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Hjc3, Hfree3, Hint3, Nexc3, Matrix.mul_apply, Fin.sum_univ_three]

theorem Hint3_maps_1g (g : ℝ) :
    (Hint3 g).mulVec (![1, 0, 0] : Fin 3 → ℝ) = g • (![0, 1, 0] : Fin 3 → ℝ) := by
  funext i
  fin_cases i <;> simp [Hint3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem Hint3_maps_0e (g : ℝ) :
    (Hint3 g).mulVec (![0, 1, 0] : Fin 3 → ℝ) = g • (![1, 0, 0] : Fin 3 → ℝ) := by
  funext i
  fin_cases i <;> simp [Hint3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem Hint3_matrix_element_ne_zero {g : ℝ} (hg : g ≠ 0) :
    Hint3 g 1 0 = g ∧ Hint3 g 1 0 ≠ 0 := by
  constructor <;> simp [Hint3, hg]

/-- `|0,g⟩` (index 2) is annihilated by `H` and has `N_exc` eigenvalue `0`. -/
theorem Hjc3_dark_state (ωc ωa ħ g : ℝ) :
    (Hjc3 ωc ωa ħ g).mulVec (![0, 0, 1] : Fin 3 → ℝ) = 0 ∧
      Nexc3.mulVec (![0, 0, 1] : Fin 3 → ℝ) = 0 := by
  constructor <;> funext i <;>
    fin_cases i <;>
    simp [Hjc3, Hfree3, Hint3, Nexc3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ### 4. Double commutant set algebra -/

/-- Set of elements commuting with every element of `A` (the centralizer / commutant set). -/
def commSet {R : Type*} [Mul R] (A : Set R) : Set R := {t | ∀ s ∈ A, t * s = s * t}

theorem subset_double_commSet {R : Type*} [Mul R] (A : Set R) :
    A ⊆ commSet (commSet A) := by
  intro a ha t ht
  exact (ht a ha).symm

theorem commSet_antitone {R : Type*} [Mul R] {A B : Set R} (hAB : A ⊆ B) :
    commSet B ⊆ commSet A := by
  intro t ht s hs
  exact ht s (hAB hs)

theorem double_commSet_mono {R : Type*} [Mul R] {A B : Set R} (hAB : A ⊆ B) :
    commSet (commSet A) ⊆ commSet (commSet B) :=
  commSet_antitone (commSet_antitone hAB)

/-! ### 5. Classical identity and substitutivity on `Q_n` (contrast with Takeuti / Krause) -/

theorem qseq_self_eq (a : ZFSet.{u}) (n : ℕ) : NonEmptySeed.Qseq a n = NonEmptySeed.Qseq a n :=
  rfl

/-- Full substitutivity of equals in arbitrary classical set-theoretic predicates `φ`. -/
theorem qseq_subst {β : Sort*} (a : ZFSet.{u}) (f : ZFSet.{u} → β) {m n : ℕ}
    (h : NonEmptySeed.Qseq a m = NonEmptySeed.Qseq a n) :
    f (NonEmptySeed.Qseq a m) = f (NonEmptySeed.Qseq a n) :=
  congrArg f h

/-- Distinct indices give provably distinct sets (from rank separation, not label convention). -/
theorem qseq_ne_of_index_ne (a : ZFSet.{u}) {m n : ℕ} (hmn : m ≠ n) :
    NonEmptySeed.Qseq a m ≠ NonEmptySeed.Qseq a n :=
  fun h => hmn ((NonEmptySeed.Qseq_inj_iff a).mp h)

end QuantumStructures
