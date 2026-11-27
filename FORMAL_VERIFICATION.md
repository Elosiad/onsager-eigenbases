# Formal Verification & Reproducibility Record (`OnsagerEigenbases`)

**Audit Date**: `2026-11-28`  
**Lean Toolchain**: `leanprover/lean4:v4.30.0-rc2`  
**Mathlib Revision**: `dd8018895f7ab7c4c48a71aaf598b0675f228033`  
**Audit Log**: [`records/lean-audit.txt`](records/lean-audit.txt)  
**SymPy Verification Record**: [`records/verification.json`](records/verification.json)

---

## 1. Build, Audit, and Axiom Hygiene Summary

- `lake build`: **PASSED** (`3309` jobs, exit code `0`).
- `lake env lean -DwarningAsError=true Audit.lean`: **PASSED** (exit code `0`, summarized in [`records/lean-audit.txt`](records/lean-audit.txt)).
- **Forbidden Construct Scan** (`\bsorry\b|\badmit\b|\baxiom\b|native_decide` across `OnsagerEigenbases/*.lean`, `OnsagerEigenbases.lean`, `Audit.lean`): **0 matches**.
- **Axiom Dependencies**: Every audited theorem depends exclusively on the standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.
- **SymPy Exact Verification** (`python verify.py`): **PASSED** (`verify.py PASSED`, exit code `0`).

---

## 2. Declaration-to-Theorem Correspondence Table

| Paper / Problem Statement | Lean 4 Declaration | Source File | Axioms |
|---|---|---|---|
| Dolan–Grady relations in $`\mathfrak{sl}_2[t,t^{-1}]`$ | `OnsagerEigenbases.dolan_grady_A`, `OnsagerEigenbases.dolan_grady_B` | [`LoopAlgebra.lean`](OnsagerEigenbases/LoopAlgebra.lean) | `[propext, Classical.choice, Quot.sound]` |
| Lemma 2.2: Closed-form $`A_k, B_k, \psi_{k+1}, \tilde\psi_{k+1}`$ for all $`k \in \mathbb{N}`$ | `OnsagerEigenbases.A_rec_eq`, `B_rec_eq`, `psi_rec_eq`, `tilde_psi_rec_eq` | [`LoopAlgebra.lean`](OnsagerEigenbases/LoopAlgebra.lean) | `[propext, Classical.choice, Quot.sound]` |
| Lemma 2.1: 1D character twist $`\chi_{\alpha,\alpha^*}`$ recursions | `OnsagerEigenbases.chi_A_zero`, `chi_B_zero`, `chi_A_succ`, `chi_B_succ`, `chi_psi_eq`, `chi_tilde_psi_eq` | [`LoopAlgebra.lean`](OnsagerEigenbases/LoopAlgebra.lean) | `[propext, Classical.choice, Quot.sound]` |
| Lemma 2.3: Invertibility & conjugation $`P_X(t)^{-1} M_X(t) P_X(t) = H`$ | `OnsagerEigenbases.isUnit_det_P_fam`, `OnsagerEigenbases.conj_P_fam_eq_H` | [`LoopAlgebra.lean`](OnsagerEigenbases/LoopAlgebra.lean) | `[propext, Classical.choice, Quot.sound]` |
| Table 2: Explicit $`2\times 2`$ transition matrices $`P_Y(t)^{-1} P_X(t)`$ | `OnsagerEigenbases.trans_A_B`, `trans_A_psi`, `trans_A_tpsi`, `trans_B_psi`, `trans_B_tpsi`, `trans_psi_tpsi` | [`LoopAlgebra.lean`](OnsagerEigenbases/LoopAlgebra.lean) | `[propext, Classical.choice, Quot.sound]` |
| NC1: Singular parameter $`t = -1`$ reducible collapse | `OnsagerEigenbases.nc1_t_neg_one_collapse` | [`LoopAlgebra.lean`](OnsagerEigenbases/LoopAlgebra.lean) | `[propext, Classical.choice, Quot.sound]` |
| NC2: Nilpotent element $`X_{\mathrm{bad}}^2 = 0,\ X_{\mathrm{bad}} \neq 0`$ | `OnsagerEigenbases.nc2_nilpotent_element` | [`LoopAlgebra.lean`](OnsagerEigenbases/LoopAlgebra.lean) | `[propext, Classical.choice, Quot.sound]` |
| Section 3(a)–(c): $`\mathrm{Sym}^d(\mathbb{F}^2)`$ weight basis, $`H`$-spectrum, $`\mathrm{GL}_2`$-equivariance | `OnsagerEigenbases.symBasis_linearIndependent`, `symBasis_span`, `symDeriv_H_symBasis`, `symDeriv_equivariant` | [`TensorEigenbasis.lean`](OnsagerEigenbases/TensorEigenbasis.lean) | `[propext, Classical.choice, Quot.sound]` |
| Proposition 3.1(ii)–(iii): Single-factor $`\mathrm{Sym}^d(P)`$ triangular zero entries and diagonal entries | `OnsagerEigenbases.symPowerMatrix_upper_zero`, `symPowerMatrix_lower_zero`, `symPowerMatrix_diag_of_upper`, `symPowerMatrix_diag_of_lower` | [`TensorEigenbasis.lean`](OnsagerEigenbases/TensorEigenbasis.lean) | `[propext, Classical.choice, Quot.sound]` |
| Multi-factor tensor basis, functoriality, equivariance | `OnsagerEigenbases.multiSymBasis_linearIndependent`, `multiSymBasis_span`, `multiGL_sym_mul`, `multiDeriv_equivariant` | [`TensorEigenbasis.lean`](OnsagerEigenbases/TensorEigenbasis.lean) | `[propext, Classical.choice, Quot.sound]` |
| Theorem 1.1(1)–(2): Problems 11.1 & 11.2(i)–(iv) (eigenvectors & diagonal matrix form) | `OnsagerEigenbases.problems_11_1_and_11_2`, `OnsagerEigenbases.onsagerOp_toMatrix_diagonal` | [`TensorEigenbasis.lean`](OnsagerEigenbases/TensorEigenbasis.lean) | `[propext, Classical.choice, Quot.sound]` |
| Theorem 1.1(3): Problem 11.3 (operator & Kronecker entrywise transition matrices) | `OnsagerEigenbases.problem_11_3_transition_operator`, `OnsagerEigenbases.problem_11_3_kronecker_entries` | [`TensorEigenbasis.lean`](OnsagerEigenbases/TensorEigenbasis.lean) | `[propext, Classical.choice, Quot.sound]` |
| Corollary 3.2(1): Lower triangularity & diagonal entries of $`T_{\psi\to A}, T_{\tilde\psi\to B}`$ | `OnsagerEigenbases.corollary_transition_lower_triangular_psi_A`, `corollary_transition_diag_psi_A`, `corollary_transition_lower_triangular_tpsi_B`, `corollary_transition_diag_tpsi_B` | [`TensorEigenbasis.lean`](OnsagerEigenbases/TensorEigenbasis.lean) | `[propext, Classical.choice, Quot.sound]` |
| Corollary 3.2(2): Upper triangularity & diagonal entries of $`T_{\tilde\psi\to A}, T_{\psi\to B}`$ | `OnsagerEigenbases.corollary_transition_upper_triangular_tpsi_A`, `corollary_transition_diag_tpsi_A`, `corollary_transition_upper_triangular_psi_B`, `corollary_transition_diag_psi_B` | [`TensorEigenbasis.lean`](OnsagerEigenbases/TensorEigenbasis.lean) | `[propext, Classical.choice, Quot.sound]` |

---

## 3. Standalone SymPy Verification Summary

[`verify.py`](verify.py) independently verified:
- Dolan–Grady relations and recursive-to-closed-form equality for $`k = 0,1,2,3,4`$.
- All four $`2\times 2`$ conjugators $`P_X(t)^{-1} M_X(t) P_X(t) = H`$ and all six explicit closed-form $`2\times 2`$ transitions (including $`P_B(t)^{-1}P_\psi(t)`$ and $`P_B(t)^{-1}P_{\tilde\psi}(t)`$ and the four zero positions).
- Symmetric power diagonalization $`\mathrm{Sym}^d(P_X)^{-1} \rho_d(M_X) \mathrm{Sym}^d(P_X) = \rho_d(H)`$ for $`d = 1, 2, 3, 4`$.
- General binomial-sum matrix entry formula (Proposition 3.1, proved analytically in `paper.tex` and checked symbolically here rather than via Lean) vs direct tensor action vs monomial basis via $`D_d = \mathrm{diag}(\binom{d}{0},\dots,\binom{d}{d})`$, plus boundary/off-diagonal binomial specializations and triangularity of the four $`\mathrm{Sym}^d`$ transition generators for $`d = 1, 2, 3, 4`$.
- Full twisted tensor test on $`V = \mathbb{F}_{1/3,-1/5} \otimes V_1(2) \otimes V_2(3)`$ ($`\dim V = 6`$) across $`k = 0,1,2,3`$ for all four families, all $`16`$ Kronecker transition matrices, and lexicographic triangularity with exact diagonal entries for $`T_{\psi\to A}, T_{\tilde\psi\to B}, T_{\tilde\psi\to A}, T_{\psi\to B}`$.
- Negative controls NC1 ($`t = -1`$ collapse) and NC2 (nonzero nilpotent element $`X_{\mathrm{bad}}^2 = 0`$ on $`V_1(2)`$).
