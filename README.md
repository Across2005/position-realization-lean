# Position, Occupation Numbers, and Realization Deviations — Lean 4 Formalization

Lean 4 / Mathlib formal verification accompanying the manuscript:

*Positions, Occupation Numbers, and Realization Deviations: A Structural Account of Quantum Counting and Relabeling Symmetries*

**Author**: Yue Zheng (郑越), Civil Aviation University of China.

This repository formalizes the mathematical core of the cross-programme paper connecting the non-empty seed / quantum-reduction study with the author's studies on entropy dimension, dimension coupling, complexity geometrization, and emergent geometry. All proofs are genuine Lean 4 theorems: **no `sorry`, no `admit`, and no `theorem ... : True` placeholders**.

Philosophical interpretations and physical correspondences are explicitly separated from mathematical theorems. Nothing here modifies Peano arithmetic, Cantor's power-set theorem, ZFC, or standard quantum mechanics, and the classical set-theoretic/operator-algebraic models are not equated with Takeuti's quantum set theory or Krause's quasi-set theory.

## Pinned environment

- **Lean toolchain**: `leanprover/lean4:v4.35.0-rc2` (`lean-toolchain`)
- **Mathlib git revision**: `3b2fec77445bc056c5a530b305e8b8bdeceb4d33`

## Verified results summary

`python verify_all.py` compiles the four vendored dependency modules **from source** (`vendor/qn_lean/`, byte-identical copies of the author's `nonempty-seed-lean` modules `QnPeano`, `PhysicsAlgebra`, `SupplementaryMath`, `QuantumStructures`), then compiles the two main modules and runs `#print axioms` on all **48 public theorems**.

- `PositionRealization.lean` (**22 public theorems**, namespace `PositionRealization`):
  - Weight operator `W` and factorization `c† = U ∘ W` (`adOp_eq_Ushift_comp_weightOp`);
  - Deviation operator `Δ = c† - U`: `Δ|n⟩ = (√(n+1) − 1)|n+1⟩`, vanishes iff `n = 0` (`devOp_ket_eq_zero_iff`), and `c† ≠ c • U` for any global scalar `c` (`adOp_ne_global_smul_Ushift`);
  - Non-commutativity `W ∘ U ≠ U ∘ W` (`weightOp_comp_Ushift_ne`);
  - Multi-mode algebraic Fock model `MFock M` over occupation labels `Fin (M+1) →₀ ℕ`, total number operator `NtotM`, weighted creation `adM`, and sector jump into the `(N+1)` eigenspace (`adM_land_in_succ_sector`);
  - Position-relabeling invariance and covariance: `relabelOcc_sum`, `[R_σ, Ntot] = 0` (`Lrelabel_intertwine_NtotM`), and `a†_{σ(j)} ∘ R_σ = R_σ ∘ a†_j` (`adM_intertwine_relabel`);
  - Sector basis linear independence and exact subspace dimension `Module.finrank = C(M+N, N)` (`sector_finrank_eq_choose`), invariant under relabeling (`relabeled_sector_finrank_eq_choose`).

- `CountingAndCost.lean` (**26 public theorems**, namespace `CountingCost`):
  - Iterated creation vs pure shift: `(c†)^k |0⟩ = √(k!) |k⟩` (`createIter_eq_sqrt_factorial`), exact Fock inner products (`createIter_inner_self`, `shiftIter_inner_self`), and squared norm ratio `= k!` (`creation_to_shift_inner_ratio`);
  - Explicit position–weight commutator on basis vectors (`comm_weightOp_Ushift_ket`);
  - Factorial identity `N! * C(s+N-1, N) = s.ascFactorial N` (`factorial_mul_choose_eq_ascFactorial`);
  - Bose bunching ratio bounds `1 ≤ R_s(N) ≤ exp(N(N-1)/(2s))` (`risingRatio_sandwich`, with explicit `choose` form `risingRatio_eq_factorial_choose_div`), which imply the dilute-limit recovery of `s^N/N!` for `N_r^2/s_r → 0`;
  - Finite probability entropy bound `H(p) ≤ ln χ` (`probEntropy_le_log`) and its attainment by the uniform distribution (`probEntropy_uniform`) — an exact analytic core for the bond-dimension–entropy inequality without placeholders;
  - Exact point spectrum of the number operator on algebraic Fock space: every eigenvalue on a nonzero finitely supported vector is a natural number and every eigenspace is 1-dimensional (`numOp_apply_coord`, `numOp_eigen_nat_iff`, `numOp_eigenvalue_unique`);
  - Distinction between particle-slot permutation invariance (`labelCount_sum`, `labelCount_comp_perm`: particle-label exchange leaves occupation states invariant) and mode-position relabeling as a unitary permutation representation on basis states (`relabelOcc_injective`, `relabelOcc_eq_self_iff`, `relabelOcc_ne_of_value_ne`, `mfockInner_mketM`, `Lrelabel_basis_inner_preserved`).

`#print axioms` reports only `[propext, Classical.choice, Quot.sound]` for every one of the 48 theorems (`sorryAx = 0`). See `verification_report.json` and `axiom_audit.log`.

## Numerical replay

`python numerical_checks.py` uses **only the Python standard library** (`fractions`, `decimal` with 60-digit precision, `math`) and exits with code 0 iff all checks pass:

- 66 brute-force enumerations of occupation tuples vs `C(s+N-1, N)`;
- Exact factorial inner-product ratios `k!`;
- Exact lower bounds and 60-digit upper bounds for `R_s(N)`;
- Dilute-limit sequence `s_r = r^4, N_r = r` converging to `R = 1`;
- Exact rational two-mode commutator `[diag(e₀,e₁), X]` vanishing iff `e₀ = e₁`;
- 60-digit entropy bound `H(p) ≤ ln χ` checks and uniform-attainment checks;
- Brute-force verification of $S_N$ particle-slot permutation orbits over all labelled tuples (orbit invariance of `labelCount` and orbit count `= C(s+N-1,N)`);
- Entropy per particle extensivity checks with `lgamma`, doubling-nonextensivity check of naive `s^N` counting, and `ρ·Δs(ρ) → 1/2` convergence checks.

## Reproducing on another machine

1. Install `elan` with Lean toolchain `leanprover/lean4:v4.35.0-rc2` (or run `lake` inside a checkout with this toolchain).
2. Have a Lake project directory with Mathlib at commit `3b2fec77445bc056c5a530b305e8b8bdeceb4d33` built (`.lake` populated).
3. Run:
   ```bash
   export MATHLIB_PROJECT_DIR=/path/to/your/mathlib-project   # PowerShell: $env:MATHLIB_PROJECT_DIR=...
   python verify_all.py
   python numerical_checks.py
   ```
   `verify_all.py` builds all `.olean` files into the repository directory from source (it does **not** require pre-existing `.olean` files). Full build and axiom audit take about two minutes on a typical desktop.

## Provenance of vendored files

`vendor/qn_lean/*.lean` are unmodified source copies of four modules from the author's verified repository `Across2005/nonempty-seed-lean` (also underlying aiXiv:2701.00019), included verbatim so this repository's proofs replay from a single checkout. Their own public theorems are recompiled and kernel-checked during `verify_all.py`.
