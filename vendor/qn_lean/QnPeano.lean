import Mathlib.SetTheory.ZFC.Rank
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum

/-!
# Non-empty seed `Q_n` Peano structure: formal verification in Mathlib (`ZFSet`)

This file formalizes Section 2.2 of the paper
《非空种子、量子数与无限集合：从一维计数秩序到无限维度与绝对总体》.

Modeling choice (stronger than the paper's specific anchor `u*`):
the seed element is an arbitrary parameter `a : ZFSet.{u}` with `Q_0 = {a}`.
Since `a` ranges over all `ZFSet.{u}`, the `u* = -√i` case is covered as soon as `u*`
is represented as an element of `ZFSet`, and all structural theorems are proved uniformly
without needing to encode complex numbers inside `ZFSet`.

Universes:
- `ZFSet.{u}` itself has type `Type (u + 1)`, so `QType a` (a subtype of `ZFSet.{u}`) lives in `Type (u + 1)`.
-/

open Classical Ordinal ZFSet

universe u v

namespace NonEmptySeed

variable (a : ZFSet.{u})

/-- The set sequence `Q_n` with non-empty seed `Q_0 = {a}` and `Q_n = {Q_k | k < n}` for `n ≥ 1`. -/
noncomputable def Qseq (a : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => ({a} : ZFSet.{u})
  | n + 1 => ZFSet.range (fun k : Fin (n + 1) => Qseq a k.val)
termination_by x => x

@[simp]
theorem Qseq_zero : Qseq a 0 = ({a} : ZFSet.{u}) := by
  simp [Qseq]

theorem Qseq_succ (n : ℕ) :
    Qseq a (n + 1) = ZFSet.range (fun k : Fin (n + 1) => Qseq a k.val) := by
  simp [Qseq]

theorem Qseq_eq_range_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Qseq a n = ZFSet.range (fun k : Fin n => Qseq a k.val) := by
  cases n with
  | zero => omega
  | succ m => exact Qseq_succ a m

theorem Qseq_one : Qseq a 1 = ({Qseq a 0} : ZFSet.{u}) := by
  apply ZFSet.ext
  intro x
  rw [Qseq_succ, ZFSet.mem_range, ZFSet.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    have hk : k = 0 := Fin.eq_zero k
    simp [hk]
  · intro hx
    exact ⟨⟨0, by norm_num⟩, hx.symm⟩

/-- Base rank `α = ρ(Q_0)`. -/
noncomputable def alphaRank (a : ZFSet.{u}) : Ordinal.{u} :=
  (Qseq a 0).rank

theorem alphaRank_eq : alphaRank a = Order.succ a.rank := by
  simp [alphaRank]

theorem Qseq_mem_self_of_lt {n k : ℕ} (hk : k < n) : Qseq a k ∈ Qseq a n := by
  rw [Qseq_eq_range_of_pos a (by omega : 1 ≤ n), ZFSet.mem_range]
  exact ⟨⟨k, hk⟩, rfl⟩

theorem Qseq_mem_zero_iff {x : ZFSet.{u}} : x ∈ Qseq a 0 ↔ x = a := by
  simp

/-- Lemma 2.2: rank formula `ρ(Q_n) = α + n` for all `n ∈ ℕ` (ordinal addition). -/
theorem rank_Qseq (n : ℕ) :
    (Qseq a n).rank = alphaRank a + (n : Ordinal.{u}) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      simp [alphaRank]
    | succ n =>
      have hle : (Qseq a (n + 1)).rank ≤ alphaRank a + ((n + 1 : ℕ) : Ordinal.{u}) := by
        rw [Qseq_succ, ZFSet.rank_range]
        apply Ordinal.iSup_le
        intro i
        have hi := ih i.val i.isLt
        rw [hi, Order.succ_eq_add_one, add_assoc, ← Nat.cast_add_one]
        have hlt : i.val < n + 1 := i.isLt
        exact add_le_add le_rfl (Nat.cast_le.mpr (by omega : i.val + 1 ≤ n + 1))
      have hge : alphaRank a + ((n + 1 : ℕ) : Ordinal.{u}) ≤ (Qseq a (n + 1)).rank := by
        have hmem : Qseq a n ∈ Qseq a (n + 1) := Qseq_mem_self_of_lt a (Nat.lt_succ_self n)
        have hlt := ZFSet.rank_lt_of_mem hmem
        rw [ih n (Nat.lt_succ_self n)] at hlt
        have hs := Order.succ_le_of_lt hlt
        rw [Order.succ_eq_add_one, add_assoc, ← Nat.cast_add_one] at hs
        exact hs
      exact le_antisymm hle hge

/-- Lemma 2.2 (corollary): pairwise distinctness of `Q_m` and `Q_n`. -/
theorem Qseq_injective : Function.Injective (Qseq a) := by
  intro m n h
  have hr := congrArg ZFSet.rank h
  rw [rank_Qseq, rank_Qseq] at hr
  exact Nat.cast_inj.mp (add_left_cancel hr)

@[simp]
theorem Qseq_inj_iff {m n : ℕ} : Qseq a m = Qseq a n ↔ m = n :=
  (Qseq_injective a).eq_iff

/-- Theorem 2.3, cardinality part: `Set.ncard` form (`n = 0 ↦ 1`, `n ≥ 1 ↦ n`). -/
theorem ncard_Qseq_zero : (↑(Qseq a 0) : Set ZFSet.{u}).ncard = 1 := by
  simp

theorem ncard_Qseq_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (↑(Qseq a n) : Set ZFSet.{u}).ncard = n := by
  rw [Qseq_eq_range_of_pos a hn]
  have hcoe : (↑(ZFSet.range (fun k : Fin n => Qseq a k.val)) : Set ZFSet.{u}) =
      Set.range (fun k : Fin n => Qseq a k.val) :=
    ZFSet.coe_range _
  rw [hcoe]
  have hinj : Function.Injective (fun k : Fin n => Qseq a k.val) := by
    intro i j hij
    exact Fin.ext (Qseq_injective a hij)
  rw [Set.ncard_range_of_injective hinj]
  simp [Nat.card_eq_fintype_card]

theorem ncard_Qseq (n : ℕ) :
    (↑(Qseq a n) : Set ZFSet.{u}).ncard = if n = 0 then 1 else n := by
  by_cases h : n = 0
  · subst h; simp
  · simp [h, ncard_Qseq_of_pos a (by omega : 1 ≤ n)]

/-- `Q_0 ≠ ∅` (non-empty seed). -/
theorem Qseq_zero_ne_empty : Qseq a 0 ≠ (∅ : ZFSet.{u}) := by
  intro h
  have hnc := ncard_Qseq_zero a
  rw [h] at hnc
  simp at hnc

/-- Underlying `ZFSet` universe containing all the `Q_n` (so `Qset a` itself is a set). -/
noncomputable def Qset (a : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (Qseq a)

theorem mem_Qset_iff {x : ZFSet.{u}} : x ∈ Qset a ↔ ∃ n, Qseq a n = x := by
  simp [Qset]

/-- Proposition 2.1 (set of all `Q_n` exists in ZFC, corresponding to Replacement on the sequence). -/
theorem qset_exists : ∃ S : ZFSet.{u}, ∀ x : ZFSet.{u}, x ∈ S ↔ ∃ n, Qseq a n = x :=
  ⟨Qset a, fun _ => mem_Qset_iff a⟩


/-- Lean subtype `Q` of elements of the family `Q_n`; every element has a canonical index. -/
abbrev QType (a : ZFSet.{u}) := {q : ZFSet.{u} // q ∈ Set.range (Qseq a)}

noncomputable def F (a : ZFSet.{u}) (n : ℕ) : QType a :=
  ⟨Qseq a n, ⟨n, rfl⟩⟩

noncomputable def Qindex (a : ZFSet.{u}) (q : QType a) : ℕ :=
  Nat.find q.property

theorem Qindex_spec (q : QType a) : Qseq a (Qindex a q) = (q : ZFSet.{u}) :=
  Nat.find_spec q.property

theorem Qindex_eq_of_val_eq (q : QType a) {n : ℕ} (h : (q : ZFSet.{u}) = Qseq a n) :
    Qindex a q = n := by
  have h1 : Qseq a (Qindex a q) = Qseq a n := by
    rw [Qindex_spec, h]
  exact Qseq_injective a h1

@[simp]
theorem Qindex_F (n : ℕ) : Qindex a (F a n) = n :=
  Qindex_eq_of_val_eq a (F a n) rfl

theorem F_ext (q : QType a) : F a (Qindex a q) = q := by
  apply Subtype.ext
  exact Qindex_spec a q

/-- Designated initial element `Q_0` of the Peano structure. -/
noncomputable def Qzero (a : ZFSet.{u}) : QType a :=
  F a 0

/-- Structure successor `s_Q` defined via canonical index (well-defined by pairwise distinctness). -/
noncomputable def sQ (a : ZFSet.{u}) (q : QType a) : QType a :=
  F a (Qindex a q + 1)

theorem sQ_eq_F (n : ℕ) : sQ a (F a n) = F a (n + 1) := by
  simp [sQ]

theorem Qindex_sQ (q : QType a) : Qindex a (sQ a q) = Qindex a q + 1 := by
  simp [sQ]

/-! ### Peano axioms P1–P5 (set induction form) -/

theorem peano_P1_val : (Qzero a : ZFSet.{u}) = ({a} : ZFSet.{u}) := by
  simp [Qzero, F]

theorem peano_P1_mem : (Qzero a : ZFSet.{u}) ∈ Qset a := by
  rw [mem_Qset_iff]
  exact ⟨0, rfl⟩

theorem peano_P2_mem (q : QType a) : (sQ a q : ZFSet.{u}) ∈ Qset a := by
  rw [mem_Qset_iff]
  exact ⟨Qindex a q + 1, rfl⟩

theorem peano_P3_injective : Function.Injective (sQ a) := by
  intro q₁ q₂ h
  have hF : F a (Qindex a q₁ + 1) = F a (Qindex a q₂ + 1) := h
  have hv := congrArg Subtype.val hF
  have hseq : Qseq a (Qindex a q₁ + 1) = Qseq a (Qindex a q₂ + 1) := hv
  have hnat : Qindex a q₁ + 1 = Qindex a q₂ + 1 := Qseq_injective a hseq
  have hidx : Qindex a q₁ = Qindex a q₂ := Nat.succ_injective hnat
  calc q₁ = F a (Qindex a q₁) := (F_ext a q₁).symm
    _ = F a (Qindex a q₂) := by rw [hidx]
    _ = q₂ := F_ext a q₂

theorem peano_P4 : Qzero a ∉ Set.range (sQ a) := by
  rintro ⟨q, hq⟩
  have hidx : Qindex a (sQ a q) = Qindex a (Qzero a) := by rw [hq]
  rw [Qindex_sQ, show Qzero a = F a 0 from rfl, Qindex_F] at hidx
  omega

theorem peano_P5 (A : Set (QType a)) (h0 : Qzero a ∈ A)
    (hs : ∀ q ∈ A, sQ a q ∈ A) : A = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  have hB : ∀ n : ℕ, F a n ∈ A := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have hmem := hs (F a n) ih
      rw [sQ_eq_F] at hmem
      exact hmem
  have hqB : F a (Qindex a q) ∈ A := hB (Qindex a q)
  rwa [F_ext] at hqB

/-- First-order induction schema instances for arbitrary predicates on `Q`. -/
theorem peano_induction_schema (φ : QType a → Prop) (h0 : φ (Qzero a))
    (hs : ∀ q, φ q → φ (sQ a q)) (q : QType a) : φ q := by
  have h := peano_P5 a {x | φ x} h0 (fun x hx => hs x hx)
  have : q ∈ {x | φ x} := by rw [h]; trivial
  exact this

/-! ### Theorem 2.5: full isomorphism -/

theorem F_injective : Function.Injective (F a) := by
  intro m n h
  have hv := congrArg Subtype.val h
  exact Qseq_injective a hv

theorem F_surjective : Function.Surjective (F a) := by
  intro q
  exact ⟨Qindex a q, F_ext a q⟩

theorem F_bijective : Function.Bijective (F a) :=
  ⟨F_injective a, F_surjective a⟩

/-- The totality `Q` is an infinite type (image of an infinite domain under a bijection). -/
theorem infinite_QType : Infinite (QType a) :=
  Infinite.of_injective (F a) (F_injective a)

theorem F_zero : F a 0 = Qzero a := rfl

theorem F_succ (n : ℕ) : F a (n + 1) = sQ a (F a n) :=
  (sQ_eq_F a n).symm

/-- Canonical equivalence `ℕ ≃ Q` transporting `0` and successor. -/
noncomputable def peanoEquiv : ℕ ≃ QType a :=
  Equiv.ofBijective (F a) (F_bijective a)

theorem peanoEquiv_zero : peanoEquiv a 0 = Qzero a := rfl

theorem peanoEquiv_succ (n : ℕ) : peanoEquiv a (n + 1) = sQ a (peanoEquiv a n) :=
  F_succ a n

/-- Inverse isomorphism `ι = F⁻¹` gives the numeric position map. -/
noncomputable def posMap (a : ZFSet.{u}) : QType a → ℕ :=
  Qindex a

theorem posMap_F (n : ℕ) : posMap a (F a n) = n := Qindex_F a n

theorem posMap_Qzero : posMap a (Qzero a) = 0 := by
  simp [posMap, Qzero]

theorem posMap_sQ (q : QType a) : posMap a (sQ a q) = posMap a q + 1 :=
  Qindex_sQ a q

/-- Explicit position vs cardinality separation at the seed. -/
theorem position_card_separation :
    posMap a (Qzero a) = 0 ∧
    (↑(Qzero a : ZFSet.{u}) : Set ZFSet.{u}).ncard = 1 ∧
    (Qzero a : ZFSet.{u}) ≠ ∅ := by
  exact ⟨posMap_Qzero a, ncard_Qseq_zero a, Qseq_zero_ne_empty a⟩

/-- Position predecessor characterization: `x` has position index `< n` iff `x ∈ Q_n` as sets for `n ≥ 1`;
for `n = 0` the position predecessor set is empty while `Q_0 ≠ ∅`. -/
theorem position_predecessor_pos {n : ℕ} (hn : 1 ≤ n) (x : QType a) :
    posMap a x < n ↔ (x : ZFSet.{u}) ∈ Qseq a n := by
  rw [Qseq_eq_range_of_pos a hn, ZFSet.mem_range]
  constructor
  · intro h
    exact ⟨⟨posMap a x, h⟩, Qindex_spec a x⟩
  · rintro ⟨k, hk⟩
    have hv : Qseq a k.val = (x : ZFSet.{u}) := hk
    have hidx : Qindex a x = k.val := Qindex_eq_of_val_eq a x hv.symm
    show Qindex a x < n
    omega

theorem position_predecessor_zero :
    (∀ x : QType a, ¬ posMap a x < 0) ∧ (Qzero a : ZFSet.{u}) ≠ ∅ := by
  exact ⟨fun x h => Nat.not_lt_zero _ h, Qseq_zero_ne_empty a⟩

/-! ### Proposition 2.6: initial algebra unique recursion (NNO universal property) -/

theorem unique_recursion {X : Type v} (x₀ : X) (h : X → X) :
    ∃! u : QType a → X, u (Qzero a) = x₀ ∧ ∀ q, u (sQ a q) = h (u q) := by
  refine ⟨fun q => Nat.rec x₀ (fun _ r => h r) (Qindex a q), ?_, ?_⟩
  · constructor
    · have hq0 : Qindex a (Qzero a) = 0 := Qindex_F a 0
      show Nat.rec x₀ (fun _ r => h r) (Qindex a (Qzero a)) = x₀
      rw [hq0]
      rfl
    · intro q
      show Nat.rec x₀ (fun _ r => h r) (Qindex a (sQ a q)) =
        h (Nat.rec x₀ (fun _ r => h r) (Qindex a q))
      rw [Qindex_sQ]
  · rintro u₁ ⟨hu₁0, hu₁s⟩
    funext q
    have hF : ∀ n, u₁ (F a n) = Nat.rec x₀ (fun _ r => h r) n := by
      intro n
      induction n with
      | zero => exact hu₁0
      | succ n ih =>
        have step := hu₁s (F a n)
        rw [← F_succ] at step
        rw [step, ih]
    have hh := hF (Qindex a q)
    rwa [F_ext] at hh

/-! ### Note 2.7: von Neumann recurrence boundary and non-ordinal properties -/

theorem anchor_ne_singleton : a ≠ ({a} : ZFSet.{u}) := by
  intro h
  have hmem : a ∈ ({a} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
  rw [← h] at hmem
  exact ZFSet.mem_irrefl a hmem

/-- Bounded natural-index membership characterization for `n ≥ 1`. -/
theorem mem_Qseq_of_pos_iff {n : ℕ} (hn : 1 ≤ n) {x : ZFSet.{u}} :
    x ∈ Qseq a n ↔ ∃ k : ℕ, k < n ∧ Qseq a k = x := by
  rw [Qseq_eq_range_of_pos a hn, ZFSet.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.val, k.isLt, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, rfl⟩

/-- `Q_{n+1} = Q_n ∪ {Q_n}` holds precisely for `n ≥ 1`. -/
theorem Qseq_succ_union_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Qseq a (n + 1) = Qseq a n ∪ ({Qseq a n} : ZFSet.{u}) := by
  apply ZFSet.ext
  intro x
  rw [mem_Qseq_of_pos_iff a (by omega : 1 ≤ n + 1), ZFSet.mem_union,
      mem_Qseq_of_pos_iff a hn, ZFSet.mem_singleton]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases Nat.lt_or_eq_of_le (by omega : k ≤ n) with h | h
    · exact Or.inl ⟨k, h, rfl⟩
    · exact Or.inr (congrArg (Qseq a) h)
  · rintro (⟨k, hk, rfl⟩ | h)
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨n, by omega, h.symm⟩

/-- At `n = 0` the union successor identity fails. -/
theorem Q1_ne_Q0_union :
    Qseq a 1 ≠ Qseq a 0 ∪ ({Qseq a 0} : ZFSet.{u}) := by
  intro h
  have hc := congrArg (fun z : ZFSet.{u} => (↑z : Set ZFSet.{u}).ncard) h
  have hset : (↑(Qseq a 0 ∪ ({Qseq a 0} : ZFSet.{u})) : Set ZFSet.{u}) =
      ({a, ({a} : ZFSet.{u})} : Set ZFSet.{u}) := by
    ext z
    simp [Qseq_zero, or_comm]
  rw [hset, Set.ncard_pair (anchor_ne_singleton a)] at hc
  have h1nc : (↑(Qseq a 1) : Set ZFSet.{u}).ncard = 1 := ncard_Qseq_of_pos a (by norm_num)
  rw [h1nc] at hc
  norm_num at hc

theorem u_not_mem_Q1 : a ∉ Qseq a 1 := by
  intro h
  rw [Qseq_one, ZFSet.mem_singleton, Qseq_zero] at h
  exact anchor_ne_singleton a h

theorem Q0_mem_Q1 : Qseq a 0 ∈ Qseq a 1 := by
  rw [Qseq_one]
  exact ZFSet.mem_singleton.mpr rfl

theorem a_mem_Q0 : a ∈ Qseq a 0 := by
  rw [Qseq_zero]
  exact ZFSet.mem_singleton.mpr rfl

theorem not_isTransitive_Q1 : ¬ (Qseq a 1).IsTransitive := by
  intro ht
  exact u_not_mem_Q1 a (ht.mem_trans (a_mem_Q0 a) (Q0_mem_Q1 a))

theorem not_isOrdinal_Q1 : ¬ (Qseq a 1).IsOrdinal := by
  intro ho
  exact not_isTransitive_Q1 a ho.isTransitive

/-! ### Concrete instance check with anchor `a = ∅` -/

example : Qseq (∅ : ZFSet.{0}) 0 = ({∅} : ZFSet.{0}) ∧
    (↑(Qseq (∅ : ZFSet.{0}) 0) : Set ZFSet.{0}).ncard = 1 :=
  ⟨Qseq_zero ∅, ncard_Qseq_zero ∅⟩

end NonEmptySeed
