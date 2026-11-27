import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Loop Algebra Realization and 2×2 Diagonalization for Onsager Recursive Bases

This module formalizes the `sl_2` loop-algebra evaluation (Roan's embedding at `t ≠ 0, ±1`),
the Dolan–Grady relations, the closed-form scalar factorizations of the four recursive bases
`A_k, B_k, ψ_{k+1}, \tilde{ψ}_{k+1}` from Jae-Ho Lee (arXiv:2611.28581v1, Lemmas 3.2, 3.5, 4.1),
the 1D character twist recursions, the `k`-independent `2×2` conjugators `P_X(t)`,
explicit `2×2` transition matrices `P_Y(t)⁻¹ * P_X(t)`, and the two negative controls.
-/

namespace OnsagerEigenbases

open Matrix

section Definitions

variable {F : Type*} [Field F]

/-- Lie bracket `[A, B] = A * B - B * A` in any associative ring. -/
abbrev lieBracket {α : Type*} [Ring α] (A B : α) : α := A * B - B * A

/-- Cartan generator `H = diag(1, -1)`. -/
def H_mat : Matrix (Fin 2) (Fin 2) F := !![1, 0; 0, -1]

/-- First Onsager generator `A_0 = M_A` under evaluation at `t`. -/
def M_A : Matrix (Fin 2) (Fin 2) F := !![0, 1; 1, 0]

/-- Second Onsager generator `B_0(t) = M_B(t)` under evaluation at `t`. -/
def M_B (t : F) : Matrix (Fin 2) (Fin 2) F := !![0, t; t⁻¹, 0]

/-- Normalized matrix for `ψ_{k+1}` at parameter `t`. -/
def M_psi (t : F) : Matrix (Fin 2) (Fin 2) F :=
  !![(t - 1) / (t + 1), 2 * t / (t + 1); 2 / (t + 1), (1 - t) / (t + 1)]

/-- Normalized matrix for `\tilde{ψ}_{k+1}` at parameter `t`. -/
def M_tpsi (t : F) : Matrix (Fin 2) (Fin 2) F :=
  !![(1 - t) / (t + 1), 2 * t / (t + 1); 2 / (t + 1), (t - 1) / (t + 1)]

/-- Evaluation spectral parameter `z = (t + t⁻¹) / 2`. -/
def evalZ (t : F) : F := (t + t⁻¹) / 2

/-- First step element `ψ_1(t) = (A_0 + B_0)/2 - [A_0, B_0]/4`. -/
def psi1 (t : F) : Matrix (Fin 2) (Fin 2) F :=
  (2 : F)⁻¹ • (M_A + M_B t) - (4 : F)⁻¹ • lieBracket M_A (M_B t)

/-- Recursive triple `(A_k, B_k, ψ_{k+1})` following Lee (Lemmas 3.2 and 3.5). -/
def recTriple (t : F) : ℕ → Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F
  | 0 => (M_A, M_B t, psi1 t)
  | k + 1 =>
    let (_, _, pk1) := recTriple t k
    let aNext := (2 : F)⁻¹ • lieBracket pk1 M_A - pk1
    let bNext := (2 : F)⁻¹ • lieBracket (M_B t) pk1 - pk1
    let pNext := (2 : F)⁻¹ • (aNext + bNext) - (4 : F)⁻¹ • lieBracket aNext (M_B t)
    (aNext, bNext, pNext)

/-- Recursive sequence `A_k` on the evaluation module at `t`. -/
def A_rec (t : F) (k : ℕ) : Matrix (Fin 2) (Fin 2) F := (recTriple t k).1

/-- Recursive sequence `B_k` on the evaluation module at `t`. -/
def B_rec (t : F) (k : ℕ) : Matrix (Fin 2) (Fin 2) F := (recTriple t k).2.1

/-- Recursive sequence `ψ_{k+1}` (indexed by `k : ℕ`) on the evaluation module at `t`. -/
def psi_rec (t : F) (k : ℕ) : Matrix (Fin 2) (Fin 2) F := (recTriple t k).2.2

/-- Recursive sequence `\tilde{ψ}_{k+1} = A_k + B_k - ψ_{k+1}` on the evaluation module at `t`. -/
def tilde_psi_rec (t : F) (k : ℕ) : Matrix (Fin 2) (Fin 2) F :=
  A_rec t k + B_rec t k - psi_rec t k

/-- Closed-form scalar coefficient for `A_k` and `B_k`. -/
def coeff_AB (t : F) (k : ℕ) : F :=
  ((-1 : F) ^ k) * ((1 + evalZ t) ^ k) / ((2 : F) ^ k)

/-- Closed-form scalar coefficient for `ψ_{k+1}` and `\tilde{ψ}_{k+1}`. -/
def coeff_psi (t : F) (k : ℕ) : F :=
  ((-1 : F) ^ k) * ((1 + evalZ t) ^ (k + 1)) / ((2 : F) ^ (k + 1))

/-! ### Dolan–Grady Relations -/

theorem dolan_grady_A (t : F) (ht : t ≠ 0) :
    lieBracket M_A (lieBracket M_A (lieBracket M_A (M_B t))) = (4 : F) • lieBracket M_A (M_B t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lieBracket, M_A, M_B] <;>
    field_simp [ht] <;> ring

theorem dolan_grady_B (t : F) (ht : t ≠ 0) :
    lieBracket (M_B t) (lieBracket (M_B t) (lieBracket (M_B t) M_A)) = (4 : F) • lieBracket (M_B t) M_A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lieBracket, M_A, M_B] <;>
    field_simp [ht] <;> ring

end Definitions

section ClosedForms

variable {F : Type*} [Field F] [CharZero F]

lemma one_add_evalZ (t : F) (ht : t ≠ 0) :
    1 + evalZ t = (t + 1) ^ 2 / (2 * t) := by
  simp only [evalZ]
  field_simp [ht]
  ring

lemma psi1_eq_smul_M_psi (t : F) (ht : t ≠ 0) (htm1 : t ≠ -1) :
    psi1 t = ((1 + evalZ t) / 2) • M_psi t := by
  have ht1 : t + 1 ≠ 0 := by intro h; apply htm1; linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [psi1, evalZ, lieBracket, M_A, M_B, M_psi] <;>
    field_simp [ht, ht1] <;> ring

lemma step_A_M_psi (t : F) (htm1 : t ≠ -1) :
    (2 : F)⁻¹ • lieBracket (M_psi t) M_A - M_psi t = -M_A := by
  have ht1 : t + 1 ≠ 0 := by intro h; apply htm1; linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lieBracket, M_A, M_psi] <;>
    field_simp [ht1] <;> ring

lemma step_B_M_psi (t : F) (ht : t ≠ 0) (htm1 : t ≠ -1) :
    (2 : F)⁻¹ • lieBracket (M_B t) (M_psi t) - M_psi t = -M_B t := by
  have ht1 : t + 1 ≠ 0 := by intro h; apply htm1; linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lieBracket, M_B, M_psi] <;>
    field_simp [ht, ht1] <;> ring

lemma tpsi_identity (t : F) (ht : t ≠ 0) (htm1 : t ≠ -1) :
    M_A + M_B t - ((1 + evalZ t) / 2) • M_psi t = ((1 + evalZ t) / 2) • M_tpsi t := by
  have ht1 : t + 1 ≠ 0 := by intro h; apply htm1; linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalZ, M_A, M_B, M_psi, M_tpsi] <;>
    field_simp [ht, ht1] <;> ring

omit [CharZero F] in
lemma lieBracket_mat_smul_left (c : F) (X Y : Matrix (Fin 2) (Fin 2) F) :
    lieBracket (c • X) Y = c • lieBracket X Y := by
  simp [lieBracket, smul_sub]

omit [CharZero F] in
lemma lieBracket_mat_smul_right (c : F) (X Y : Matrix (Fin 2) (Fin 2) F) :
    lieBracket X (c • Y) = c • lieBracket X Y := by
  simp [lieBracket, smul_sub]

lemma coeff_psi_eq_mul (t : F) (k : ℕ) :
    coeff_psi t k = coeff_AB t k * ((1 + evalZ t) / 2) := by
  simp only [coeff_psi, coeff_AB, pow_succ]
  ring

lemma coeff_AB_succ (t : F) (k : ℕ) :
    coeff_AB t (k + 1) = -coeff_psi t k := by
  simp only [coeff_AB, coeff_psi, pow_succ]
  ring

lemma recTriple_closed (t : F) (ht : t ≠ 0) (htm1 : t ≠ -1) :
    ∀ k : ℕ, recTriple t k = (coeff_AB t k • M_A, coeff_AB t k • M_B t, coeff_psi t k • M_psi t)
  | 0 => by
    simp only [recTriple, coeff_AB, pow_zero, one_mul, div_one, one_smul, coeff_psi, zero_add, pow_one]
    rw [psi1_eq_smul_M_psi t ht htm1]
  | k + 1 => by
    have ih := recTriple_closed t ht htm1 k
    simp only [recTriple, ih]
    have ha : (2 : F)⁻¹ • lieBracket (coeff_psi t k • M_psi t) M_A - coeff_psi t k • M_psi t =
        coeff_AB t (k + 1) • M_A := by
      rw [lieBracket_mat_smul_left, smul_comm (2 : F)⁻¹, ← smul_sub, step_A_M_psi t htm1,
        smul_neg, ← neg_smul, ← coeff_AB_succ]
    have hb : (2 : F)⁻¹ • lieBracket (M_B t) (coeff_psi t k • M_psi t) - coeff_psi t k • M_psi t =
        coeff_AB t (k + 1) • M_B t := by
      rw [lieBracket_mat_smul_right, smul_comm (2 : F)⁻¹, ← smul_sub, step_B_M_psi t ht htm1,
        smul_neg, ← neg_smul, ← coeff_AB_succ]
    have hp : (2 : F)⁻¹ • (coeff_AB t (k + 1) • M_A + coeff_AB t (k + 1) • M_B t) -
        (4 : F)⁻¹ • lieBracket (coeff_AB t (k + 1) • M_A) (M_B t) =
        coeff_psi t (k + 1) • M_psi t := by
      rw [← smul_add, lieBracket_mat_smul_left, smul_comm (2 : F)⁻¹, smul_comm (4 : F)⁻¹, ← smul_sub]
      change coeff_AB t (k + 1) • psi1 t = coeff_psi t (k + 1) • M_psi t
      rw [psi1_eq_smul_M_psi t ht htm1, smul_smul, ← coeff_psi_eq_mul]
    rw [ha, hb, hp]

theorem A_rec_eq (t : F) (ht : t ≠ 0) (htm1 : t ≠ -1) (k : ℕ) :
    A_rec t k = coeff_AB t k • M_A := by
  simp [A_rec, recTriple_closed t ht htm1 k]

theorem B_rec_eq (t : F) (ht : t ≠ 0) (htm1 : t ≠ -1) (k : ℕ) :
    B_rec t k = coeff_AB t k • M_B t := by
  simp [B_rec, recTriple_closed t ht htm1 k]

theorem psi_rec_eq (t : F) (ht : t ≠ 0) (htm1 : t ≠ -1) (k : ℕ) :
    psi_rec t k = coeff_psi t k • M_psi t := by
  simp [psi_rec, recTriple_closed t ht htm1 k]

theorem tilde_psi_rec_eq (t : F) (ht : t ≠ 0) (htm1 : t ≠ -1) (k : ℕ) :
    tilde_psi_rec t k = coeff_psi t k • M_tpsi t := by
  simp only [tilde_psi_rec, A_rec_eq t ht htm1 k, B_rec_eq t ht htm1 k, psi_rec_eq t ht htm1 k]
  rw [coeff_psi_eq_mul t k, ← smul_smul, ← smul_add, ← smul_sub, tpsi_identity t ht htm1,
    smul_smul, ← coeff_psi_eq_mul]

end ClosedForms

section CharacterTwist

variable {F : Type*} [Field F] [CharZero F]

/-- Recursive scalar triple `(χ(A_k), χ(B_k), χ(ψ_{k+1}))` on the 1D module `F_{α, α*}`. -/
def chiTriple (α α_star : F) : ℕ → F × F × F
  | 0 => (α, α_star, (α + α_star) / 2)
  | k + 1 =>
    let (_, _, pk1) := chiTriple α α_star k
    let aNext := -pk1
    let bNext := -pk1
    let pNext := (aNext + bNext) / 2
    (aNext, bNext, pNext)

omit [CharZero F] in
def chi_A (α α_star : F) (k : ℕ) : F := (chiTriple α α_star k).1
omit [CharZero F] in
def chi_B (α α_star : F) (k : ℕ) : F := (chiTriple α α_star k).2.1
omit [CharZero F] in
def chi_psi (α α_star : F) (k : ℕ) : F := (chiTriple α α_star k).2.2
omit [CharZero F] in
def chi_tilde_psi (α α_star : F) (k : ℕ) : F :=
  chi_A α α_star k + chi_B α α_star k - chi_psi α α_star k

lemma chi_psi_eq (α α_star : F) :
    ∀ k : ℕ, chi_psi α α_star k = ((-1 : F) ^ k) * (α + α_star) / 2
  | 0 => by simp [chi_psi, chiTriple]
  | k + 1 => by
    have ih := chi_psi_eq α α_star k
    simp only [chi_psi, chiTriple]
    change (-chi_psi α α_star k + -chi_psi α α_star k) / 2 = _
    rw [ih, pow_succ]
    field_simp
    ring

omit [CharZero F] in
theorem chi_A_zero (α α_star : F) : chi_A α α_star 0 = α := rfl

omit [CharZero F] in
theorem chi_B_zero (α α_star : F) : chi_B α α_star 0 = α_star := rfl

theorem chi_A_succ (α α_star : F) (k : ℕ) :
    chi_A α α_star (k + 1) = ((-1 : F) ^ (k + 1)) * (α + α_star) / 2 := by
  simp only [chi_A, chiTriple]
  change -chi_psi α α_star k = _
  rw [chi_psi_eq, pow_succ]
  field_simp

theorem chi_B_succ (α α_star : F) (k : ℕ) :
    chi_B α α_star (k + 1) = ((-1 : F) ^ (k + 1)) * (α + α_star) / 2 := by
  simp only [chi_B, chiTriple]
  change -chi_psi α α_star k = _
  rw [chi_psi_eq, pow_succ]
  field_simp

theorem chi_tilde_psi_eq (α α_star : F) :
    ∀ k : ℕ, chi_tilde_psi α α_star k = ((-1 : F) ^ k) * (α + α_star) / 2
  | 0 => by
    simp only [chi_tilde_psi, chi_A, chi_B, chi_psi, chiTriple, pow_zero, one_mul]
    field_simp
    ring
  | k + 1 => by
    simp only [chi_tilde_psi]
    rw [chi_A_succ, chi_B_succ, chi_psi_eq]
    field_simp
    ring

end CharacterTwist

section Conjugators

variable {F : Type*} [Field F]

/-- Index type for the four recursive families `A, B, ψ, \tilde{ψ}`. -/
inductive Family
  | A | B | psi | tpsi
  deriving DecidableEq, Repr

/-- Normalized `2×2` generator matrix `M_X(t)` for family `X`. -/
def M_fam (t : F) : Family → Matrix (Fin 2) (Fin 2) F
  | .A => M_A
  | .B => M_B t
  | .psi => M_psi t
  | .tpsi => M_tpsi t

/-- Scalar coefficient for family `X` at index `k`. -/
def coeff_fam (t : F) (k : ℕ) : Family → F
  | .A => coeff_AB t k
  | .B => coeff_AB t k
  | .psi => coeff_psi t k
  | .tpsi => coeff_psi t k

/-- 1D character scalar for family `X` at index `k`. -/
def chi_fam (α α_star : F) (k : ℕ) : Family → F
  | .A => chi_A α α_star k
  | .B => chi_B α α_star k
  | .psi => chi_psi α α_star k
  | .tpsi => chi_tilde_psi α α_star k

/-- Recursive matrix at index `k` for family `X`. -/
def rec_fam (t : F) (k : ℕ) : Family → Matrix (Fin 2) (Fin 2) F
  | .A => A_rec t k
  | .B => B_rec t k
  | .psi => psi_rec t k
  | .tpsi => tilde_psi_rec t k

theorem rec_fam_eq [CharZero F] (t : F) (ht : t ≠ 0) (htm1 : t ≠ -1) (k : ℕ) (X : Family) :
    rec_fam t k X = coeff_fam t k X • M_fam t X := by
  cases X
  · exact A_rec_eq t ht htm1 k
  · exact B_rec_eq t ht htm1 k
  · exact psi_rec_eq t ht htm1 k
  · exact tilde_psi_rec_eq t ht htm1 k

def P_A : Matrix (Fin 2) (Fin 2) F := !![1, 1; 1, -1]
def P_B (t : F) : Matrix (Fin 2) (Fin 2) F := !![t, t; 1, -1]
def P_psi (t : F) : Matrix (Fin 2) (Fin 2) F := !![t, -1; 1, 1]
def P_tpsi (t : F) : Matrix (Fin 2) (Fin 2) F := !![1, -t; 1, 1]

/-- Conjugator matrix `P_X(t)` for family `X`. -/
def P_fam (t : F) : Family → Matrix (Fin 2) (Fin 2) F
  | .A => P_A
  | .B => P_B t
  | .psi => P_psi t
  | .tpsi => P_tpsi t

theorem det_P_A : (P_A : Matrix (Fin 2) (Fin 2) F).det = -2 := by
  simp [P_A, Matrix.det_fin_two]
  ring

theorem det_P_B (t : F) : (P_B t).det = -2 * t := by
  simp [P_B, Matrix.det_fin_two]
  ring

theorem det_P_psi (t : F) : (P_psi t).det = t + 1 := by
  simp [P_psi, Matrix.det_fin_two]

theorem det_P_tpsi (t : F) : (P_tpsi t).det = 1 + t := by
  simp [P_tpsi, Matrix.det_fin_two]

theorem isUnit_det_P_fam [CharZero F] (t : F) (ht : t ≠ 0) (htm1 : t ≠ -1) (X : Family) :
    IsUnit (P_fam t X).det := by
  have ht1 : t + 1 ≠ 0 := by intro h; apply htm1; linear_combination h
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  cases X
  · simp only [P_fam, det_P_A]; exact (neg_ne_zero.mpr h2).isUnit
  · simp only [P_fam, det_P_B]; exact (mul_ne_zero (neg_ne_zero.mpr h2) ht).isUnit
  · simp only [P_fam, det_P_psi]; exact ht1.isUnit
  · simp only [P_fam, det_P_tpsi]; exact (add_comm (1 : F) t ▸ ht1).isUnit

lemma P_mul_H_eq_M_mul_P [CharZero F] (t : F) (ht : t ≠ 0) (htm1 : t ≠ -1) (X : Family) :
    M_fam t X * P_fam t X = P_fam t X * H_mat := by
  have ht1 : t + 1 ≠ 0 := by intro h; apply htm1; linear_combination h
  cases X <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [M_fam, P_fam, M_A, M_B, M_psi, M_tpsi, P_A, P_B, P_psi, P_tpsi, H_mat] <;>
    field_simp [ht, ht1] <;> ring

theorem conj_P_fam_eq_H [CharZero F] (t : F) (ht : t ≠ 0) (htm1 : t ≠ -1) (X : Family) :
    (P_fam t X)⁻¹ * M_fam t X * P_fam t X = H_mat := by
  have hunit := isUnit_det_P_fam t ht htm1 X
  calc
    (P_fam t X)⁻¹ * M_fam t X * P_fam t X
      = (P_fam t X)⁻¹ * (M_fam t X * P_fam t X) := by rw [Matrix.mul_assoc]
    _ = (P_fam t X)⁻¹ * (P_fam t X * H_mat) := by rw [P_mul_H_eq_M_mul_P t ht htm1 X]
    _ = ((P_fam t X)⁻¹ * P_fam t X) * H_mat := by rw [Matrix.mul_assoc]
    _ = 1 * H_mat := by rw [Matrix.nonsing_inv_mul _ hunit]
    _ = H_mat := Matrix.one_mul H_mat

/-! ### Explicit 2×2 Inverses and Transition Matrices -/

theorem P_A_inv_eq [CharZero F] :
    (P_A : Matrix (Fin 2) (Fin 2) F)⁻¹ = !![(2 : F)⁻¹, (2 : F)⁻¹; (2 : F)⁻¹, -(2 : F)⁻¹] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_A] <;> norm_num

theorem P_B_inv_eq [CharZero F] (t : F) (ht : t ≠ 0) :
    (P_B t)⁻¹ = !![(2 * t)⁻¹, (2 : F)⁻¹; (2 * t)⁻¹, -(2 : F)⁻¹] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_B] <;>
    field_simp [ht] <;> ring

theorem P_psi_inv_eq (t : F) (htm1 : t ≠ -1) :
    (P_psi t)⁻¹ = !![(t + 1)⁻¹, (t + 1)⁻¹; -(t + 1)⁻¹, t * (t + 1)⁻¹] := by
  have ht1 : t + 1 ≠ 0 := by intro h; apply htm1; linear_combination h
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_psi] <;>
    field_simp [ht1] <;> ring

theorem P_tpsi_inv_eq (t : F) (htm1 : t ≠ -1) :
    (P_tpsi t)⁻¹ = !![(t + 1)⁻¹, t * (t + 1)⁻¹; -(t + 1)⁻¹, (t + 1)⁻¹] := by
  have ht1 : t + 1 ≠ 0 := by intro h; apply htm1; linear_combination h
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_tpsi] <;>
    field_simp [ht1] <;> ring

theorem trans_A_B [CharZero F] (t : F) :
    (P_A : Matrix (Fin 2) (Fin 2) F)⁻¹ * P_B t =
      (2 : F)⁻¹ • !![t + 1, t - 1; t - 1, t + 1] := by
  rw [P_A_inv_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_B] <;> ring

theorem trans_A_psi [CharZero F] (t : F) :
    (P_A : Matrix (Fin 2) (Fin 2) F)⁻¹ * P_psi t =
      (2 : F)⁻¹ • !![t + 1, 0; t - 1, -2] := by
  rw [P_A_inv_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_psi] <;> ring

theorem trans_A_tpsi [CharZero F] (t : F) :
    (P_A : Matrix (Fin 2) (Fin 2) F)⁻¹ * P_tpsi t =
      (2 : F)⁻¹ • !![2, 1 - t; 0, -(t + 1)] := by
  rw [P_A_inv_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_tpsi] <;> ring

theorem trans_psi_tpsi (t : F) (htm1 : t ≠ -1) :
    (P_psi t)⁻¹ * P_tpsi t =
      (t + 1)⁻¹ • !![2, 1 - t; t - 1, 2 * t] := by
  have ht1 : t + 1 ≠ 0 := by intro h; apply htm1; linear_combination h
  rw [P_psi_inv_eq t htm1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_tpsi] <;>
    field_simp [ht1] <;> ring

theorem trans_B_psi [CharZero F] (t : F) (ht : t ≠ 0) :
    (P_B t)⁻¹ * P_psi t =
      (2 * t)⁻¹ • !![2 * t, t - 1; 0, -(t + 1)] := by
  rw [P_B_inv_eq t ht]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_psi] <;>
    field_simp [ht] <;> ring

theorem trans_B_tpsi [CharZero F] (t : F) (ht : t ≠ 0) :
    (P_B t)⁻¹ * P_tpsi t =
      (2 * t)⁻¹ • !![t + 1, 0; 1 - t, -2 * t] := by
  rw [P_B_inv_eq t ht]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_tpsi] <;>
    field_simp [ht] <;> ring

/-! ### Triangularity and Diagonal Entries of 2×2 Transition Generators -/

lemma trans_A_psi_zero_01 [CharZero F] (t : F) :
    ((P_A : Matrix (Fin 2) (Fin 2) F)⁻¹ * P_psi t) 0 1 = 0 := by
  rw [trans_A_psi]
  simp

lemma trans_B_tpsi_zero_01 [CharZero F] (t : F) (ht : t ≠ 0) :
    ((P_B t)⁻¹ * P_tpsi t) 0 1 = 0 := by
  rw [trans_B_tpsi t ht]
  simp

lemma trans_A_tpsi_zero_10 [CharZero F] (t : F) :
    ((P_A : Matrix (Fin 2) (Fin 2) F)⁻¹ * P_tpsi t) 1 0 = 0 := by
  rw [trans_A_tpsi]
  simp

lemma trans_B_psi_zero_10 [CharZero F] (t : F) (ht : t ≠ 0) :
    ((P_B t)⁻¹ * P_psi t) 1 0 = 0 := by
  rw [trans_B_psi t ht]
  simp

lemma trans_A_psi_00 [CharZero F] (t : F) :
    ((P_A : Matrix (Fin 2) (Fin 2) F)⁻¹ * P_psi t) 0 0 = (t + 1) / 2 := by
  rw [trans_A_psi]
  simp [div_eq_inv_mul]

lemma trans_A_psi_11 [CharZero F] (t : F) :
    ((P_A : Matrix (Fin 2) (Fin 2) F)⁻¹ * P_psi t) 1 1 = -1 := by
  rw [trans_A_psi]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    smul_eq_mul]
  field_simp

lemma trans_B_tpsi_00 [CharZero F] (t : F) (ht : t ≠ 0) :
    ((P_B t)⁻¹ * P_tpsi t) 0 0 = (t + 1) / (2 * t) := by
  rw [trans_B_tpsi t ht]
  simp [div_eq_inv_mul]

lemma trans_B_tpsi_11 [CharZero F] (t : F) (ht : t ≠ 0) :
    ((P_B t)⁻¹ * P_tpsi t) 1 1 = -1 := by
  rw [trans_B_tpsi t ht]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    smul_eq_mul]
  field_simp [ht]

lemma trans_A_tpsi_00 [CharZero F] (t : F) :
    ((P_A : Matrix (Fin 2) (Fin 2) F)⁻¹ * P_tpsi t) 0 0 = 1 := by
  rw [trans_A_tpsi]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul]
  field_simp

lemma trans_A_tpsi_11 [CharZero F] (t : F) :
    ((P_A : Matrix (Fin 2) (Fin 2) F)⁻¹ * P_tpsi t) 1 1 = -(t + 1) / 2 := by
  rw [trans_A_tpsi]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    smul_eq_mul]
  field_simp

lemma trans_B_psi_00 [CharZero F] (t : F) (ht : t ≠ 0) :
    ((P_B t)⁻¹ * P_psi t) 0 0 = 1 := by
  rw [trans_B_psi t ht]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul]
  field_simp [ht]

lemma trans_B_psi_11 [CharZero F] (t : F) (ht : t ≠ 0) :
    ((P_B t)⁻¹ * P_psi t) 1 1 = -(t + 1) / (2 * t) := by
  rw [trans_B_psi t ht]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    smul_eq_mul]
  field_simp [ht]

/-! ### Negative Controls -/

/-- NC1: At `t = -1`, `A_0 + B_0(-1) = 0` and `ψ_1(-1) = 0` (reducible collapse). -/
theorem nc1_t_neg_one_collapse :
    (M_A + M_B (-1 : F) = 0) ∧ (psi1 (-1 : F) = 0) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M_A, M_B]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [psi1, lieBracket, M_A, M_B]

/-- NC2: Over any field with `i^2 = -1`, the Lie algebra element
`X_bad = A_0 + (i / (t - t⁻¹)) • [A_0, B_0(t)]` is nonzero and nilpotent (`X_bad^2 = 0`),
hence non-diagonalizable for `t ≠ 0, ±1`. -/
theorem nc2_nilpotent_element (t i : F) (hi : i ^ 2 = -1)
    (ht : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1) :
    let X_bad : Matrix (Fin 2) (Fin 2) F := M_A + (i / (t - t⁻¹)) • lieBracket M_A (M_B t)
    X_bad ≠ 0 ∧ X_bad * X_bad = 0 := by
  have htsq : t ^ 2 - 1 ≠ 0 := by
    have h1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
    have h2 : t + 1 ≠ 0 := by intro h; apply htm1; linear_combination h
    have heq : t ^ 2 - 1 = (t - 1) * (t + 1) := by ring
    rw [heq]
    exact mul_ne_zero h1 h2
  have hdiff : t - t⁻¹ ≠ 0 := by
    have heq : t - t⁻¹ = (t ^ 2 - 1) / t := by field_simp [ht]
    rw [heq]
    exact div_ne_zero htsq ht
  dsimp only
  constructor
  · intro hzero
    have h01 := congrFun (congrFun hzero 0) 1
    simp [lieBracket, M_A, M_B] at h01
  · ext r s
    fin_cases r <;> fin_cases s <;>
      simp [lieBracket, M_A, M_B] <;>
      field_simp [ht, hdiff, htsq] <;>
      · try rw [hi]
        ring

end Conjugators

end OnsagerEigenbases
