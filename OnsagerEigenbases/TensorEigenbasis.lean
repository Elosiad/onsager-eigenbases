import OnsagerEigenbases.LoopAlgebra
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.PiLex
import Mathlib.Tactic

/-!
# Symmetric Power Representations, Multi-Factor Twisted Tensor Modules, and Resolution of Problems 11.1–11.3

This module realizes `V_d = Sym^d(F^2)` as the `Equiv.Perm (Fin d)`-invariant subspace of
`FinTensor d F := (Fin d → Fin 2) → F`, and realizes the twisted tensor product module
`V = F_{α, α*} ⊗ ⨂_{r=1}^m V_{d_r}(t_r)` as the multi-factor symmetric subspace
`MultiSymSubspace d F ⊆ ((∀ r : Fin m, Fin (d r) → Fin 2) → F)`.

We prove:
1. Single-factor basis `symBasis d j` (`j : Fin (d + 1)`), linear independence, spanning,
   `Sym^d(H) e_j = (d - 2j) e_j`, functoriality `symGL d (P * Q) = symGL d P ∘ₗ symGL d Q`,
   and Lie/group equivariance `symDeriv d M ∘ₗ symGL d P = symGL d P ∘ₗ symDeriv d N` when `M * P = P * N`.
2. Multi-factor basis `multiSymBasis d j`, functoriality, equivariance, and simultaneous resolution
   of Lee's Problems 11.1, 11.2(i)–(iv), and 11.3 for arbitrary `m : ℕ`, `d : Fin m → ℕ`,
   `t : Fin m → F` (`t r ≠ 0, -1`), and arbitrary `α, α* : F`.
-/

namespace OnsagerEigenbases

open Matrix

section SingleFactor

variable {F : Type*} [Field F]

/-- Ambient tensor space `(F^2)^{\otimes d}` realized as functions `(Fin d → Fin 2) → F`. -/
abbrev FinTensor (d : ℕ) (F : Type*) := (Fin d → Fin 2) → F

/-- Number of `1`-entries in a tuple `idx : Fin d → Fin 2`. -/
def onesCount {d : ℕ} (idx : Fin d → Fin 2) : ℕ :=
  (Finset.univ.filter (fun s => idx s = 1)).card

lemma onesCount_le {d : ℕ} (idx : Fin d → Fin 2) : onesCount idx ≤ d := by
  simpa [onesCount] using Finset.card_filter_le (Finset.univ : Finset (Fin d)) (fun s => idx s = 1)

/-- Symmetric subspace `Sym^d(F^2) ⊆ (F^2)^{\otimes d}` of permutation-invariant tensors. -/
def SymSubspace (d : ℕ) (F : Type*) [Field F] : Submodule F (FinTensor d F) where
  carrier := { f | ∀ (σ : Equiv.Perm (Fin d)) (idx : Fin d → Fin 2), f (idx ∘ σ) = f idx }
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hg σ idx => by simp [hf σ idx, hg σ idx]
  smul_mem' := fun c _ hf σ idx => by simp [hf σ idx]

/-- Explicit symmetric basis vector `e_j^{(d)}` = indicator of tuples with `j` ones. -/
def symBasis (d : ℕ) (j : Fin (d + 1)) : FinTensor d F :=
  fun idx => if onesCount idx = j.val then 1 else 0

/-- Canonical witness tuple with exactly `j` ones (at indices `< j`). -/
def symWitness (d : ℕ) (j : Fin (d + 1)) : Fin d → Fin 2 :=
  fun s => if s.val < j.val then 1 else 0

lemma symWitness_eq_one_iff (d : ℕ) (j : Fin (d + 1)) (s : Fin d) :
    symWitness d j s = 1 ↔ s.val < j.val := by
  simp only [symWitness]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma onesCount_symWitness (d : ℕ) (j : Fin (d + 1)) :
    onesCount (symWitness d j) = j.val := by
  simp only [onesCount]
  have hfilter : Finset.univ.filter (fun s : Fin d => symWitness d j s = 1) =
      Finset.univ.filter (fun s : Fin d => s.val < j.val) := by
    ext s
    simp [symWitness_eq_one_iff]
  rw [hfilter]
  symm
  calc
    j.val = (Finset.univ : Finset (Fin j.val)).card := (Finset.card_fin j.val).symm
    _ = (Finset.univ.filter (fun s : Fin d => s.val < j.val)).card := by
      refine Finset.card_bij (fun (a : Fin j.val) _ =>
          (⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.lt_succ_iff.mp j.isLt)⟩ : Fin d)) ?_ ?_ ?_
      · intro a _
        simp [a.isLt]
      · intro a b _ _ hab
        simpa [Fin.ext_iff] using hab
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact ⟨⟨s.val, hs⟩, Finset.mem_univ _, by ext; rfl⟩

lemma onesCount_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (idx : Fin d → Fin 2) :
    onesCount (idx ∘ σ) = onesCount idx := by
  simp only [onesCount]
  refine Finset.card_bij (fun s _ => σ s) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hs ⊢
    exact hs
  · intro a b _ _ hab
    exact σ.injective hab
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨σ.symm u, by simp [hu], by simp⟩

lemma symBasis_mem (d : ℕ) (j : Fin (d + 1)) :
    (symBasis d j : FinTensor d F) ∈ SymSubspace d F := by
  intro σ idx
  simp [symBasis, onesCount_comp_perm]

/-- Symmetric basis element bundled in `SymSubspace d F`. -/
def symBasisElem (d : ℕ) (j : Fin (d + 1)) : SymSubspace d F :=
  ⟨symBasis d j, symBasis_mem d j⟩

lemma symBasis_symWitness (d : ℕ) (j j' : Fin (d + 1)) :
    (symBasis d j : FinTensor d F) (symWitness d j') = if j' = j then 1 else 0 := by
  simp only [symBasis, onesCount_symWitness]
  by_cases h : j' = j
  · subst h; simp
  · have hne : j'.val ≠ j.val := fun hv => h (Fin.ext hv)
    simp [h, hne]

lemma fin_two_eq_zero_of_ne_one (x : Fin 2) (hx : x ≠ 1) : x = 0 := by
  omega

lemma exists_perm_symWitness (d : ℕ) (j : Fin (d + 1)) (idx : Fin d → Fin 2)
    (h : onesCount idx = j.val) :
    ∃ σ : Equiv.Perm (Fin d), symWitness d j ∘ σ = idx := by
  have hcard1 : Fintype.card {s : Fin d // idx s = 1} =
      Fintype.card {s : Fin d // symWitness d j s = 1} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    change onesCount idx = onesCount (symWitness d j)
    rw [h, onesCount_symWitness]
  have hcard0 : Fintype.card {s : Fin d // ¬ idx s = 1} =
      Fintype.card {s : Fin d // ¬ symWitness d j s = 1} := by
    have h1 := Fintype.card_subtype_compl (fun s : Fin d => idx s = 1)
    have h2 := Fintype.card_subtype_compl (fun s : Fin d => symWitness d j s = 1)
    omega
  let e1 : {s : Fin d // idx s = 1} ≃ {s : Fin d // symWitness d j s = 1} :=
    Fintype.equivOfCardEq hcard1
  let e0 : {s : Fin d // ¬ idx s = 1} ≃ {s : Fin d // ¬ symWitness d j s = 1} :=
    Fintype.equivOfCardEq hcard0
  let σ : Equiv.Perm (Fin d) :=
    (Equiv.sumCompl (fun s : Fin d => idx s = 1)).symm.trans
      ((Equiv.sumCongr e1 e0).trans (Equiv.sumCompl (fun s : Fin d => symWitness d j s = 1)))
  refine ⟨σ, ?_⟩
  ext s
  simp only [Function.comp_apply, σ, Equiv.trans_apply]
  by_cases hs : idx s = 1
  · have hleft : (Equiv.sumCompl (fun s : Fin d => idx s = 1)).symm s = Sum.inl ⟨s, hs⟩ := by
      apply (Equiv.sumCompl _).injective
      simp
    rw [hleft, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    rw [(e1 ⟨s, hs⟩).2, hs]
  · have hright : (Equiv.sumCompl (fun s : Fin d => idx s = 1)).symm s = Sum.inr ⟨s, hs⟩ := by
      apply (Equiv.sumCompl _).injective
      simp
    rw [hright, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
    have hidx0 : idx s = 0 := fin_two_eq_zero_of_ne_one (idx s) hs
    have hw0 : symWitness d j (e0 ⟨s, hs⟩).1 = 0 :=
      fin_two_eq_zero_of_ne_one _ (e0 ⟨s, hs⟩).2
    rw [hw0, hidx0]

theorem symBasis_linearIndependent (d : ℕ) [Nontrivial F] :
    LinearIndependent F (symBasisElem (F := F) d) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hval := congrArg (fun x : SymSubspace d F => (x : FinTensor d F) (symWitness d j)) hc
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hval
  change ∑ i : Fin (d + 1), c i * symBasis (F := F) d i (symWitness d j) = 0 at hval
  simp_rw [symBasis_symWitness] at hval
  simpa using hval

theorem symBasis_span (d : ℕ) :
    Submodule.span F (Set.range (symBasisElem (F := F) d)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hdecomp : f = ∑ j : Fin (d + 1), (f : FinTensor d F) (symWitness d j) • symBasisElem d j := by
    ext idx
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    change (f : FinTensor d F) idx =
      ∑ j : Fin (d + 1), (f : FinTensor d F) (symWitness d j) * symBasis (F := F) d j idx
    let j0 : Fin (d + 1) := ⟨onesCount idx, Nat.lt_succ_of_le (onesCount_le idx)⟩
    have hj0 : ∀ j : Fin (d + 1),
        (f : FinTensor d F) (symWitness d j) * symBasis (F := F) d j idx =
          if j = j0 then (f : FinTensor d F) (symWitness d j0) else 0 := by
      intro j
      simp only [symBasis]
      by_cases h : j = j0
      · subst h; simp [j0]
      · have hne : onesCount idx ≠ j.val := fun heq => h (Fin.ext heq.symm)
        simp [h, hne]
    simp_rw [hj0]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    obtain ⟨σ, hσ⟩ := exists_perm_symWitness d j0 idx rfl
    have hinv := f.2 σ (symWitness d j0)
    simpa [hσ] using hinv
  rw [hdecomp]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Canonical weight basis of `SymSubspace d F ≅ Sym^d(F^2)`. -/
noncomputable def symBasis_basis (d : ℕ) [Nontrivial F] :
    Module.Basis (Fin (d + 1)) F (SymSubspace d F) :=
  Module.Basis.mk (symBasis_linearIndependent d) (by rw [symBasis_span])

lemma symBasis_basis_apply (d : ℕ) [Nontrivial F] (j : Fin (d + 1)) :
    symBasis_basis (F := F) d j = symBasisElem d j := by
  simp [symBasis_basis]

/-- Single-site Lie derivation on `FinTensor d F`. -/
def siteDeriv (d : ℕ) (s : Fin d) (M : Matrix (Fin 2) (Fin 2) F) :
    FinTensor d F →ₗ[F] FinTensor d F where
  toFun f idx := ∑ b : Fin 2, M (idx s) b * f (Function.update idx s b)
  map_add' f g := by
    ext idx
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext idx
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

/-- Induced `sl_2(F)` Lie derivation `ρ_d(M)` on `FinTensor d F`. -/
def symDeriv (d : ℕ) (M : Matrix (Fin 2) (Fin 2) F) :
    FinTensor d F →ₗ[F] FinTensor d F :=
  ∑ s : Fin d, siteDeriv d s M

/-- Induced `GL_2(F)` group action `Sym^d(P)` on `FinTensor d F`. -/
def symGL (d : ℕ) (P : Matrix (Fin 2) (Fin 2) F) :
    FinTensor d F →ₗ[F] FinTensor d F where
  toFun f idx := ∑ idx' : Fin d → Fin 2, (∏ s : Fin d, P (idx s) (idx' s)) * f idx'
  map_add' f g := by
    ext idx
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext idx
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx' _ => ?_
    ring

theorem symGL_one (d : ℕ) : symGL d (1 : Matrix (Fin 2) (Fin 2) F) = LinearMap.id := by
  refine LinearMap.ext fun f => funext fun idx => ?_
  simp only [symGL, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
  have hprod : ∀ idx' : Fin d → Fin 2,
      (∏ s : Fin d, (1 : Matrix (Fin 2) (Fin 2) F) (idx s) (idx' s)) * f idx' =
        if idx' = idx then f idx else 0 := by
    intro idx'
    by_cases h : idx' = idx
    · subst h; simp
    · have hex : ∃ s : Fin d, idx s ≠ idx' s := by
        by_contra hforall
        push Not at hforall
        exact h (funext fun s => (hforall s).symm)
      rcases hex with ⟨s0, hs0⟩
      have hzero : ∏ s : Fin d, (1 : Matrix (Fin 2) (Fin 2) F) (idx s) (idx' s) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s0) (by simp [hs0])
      simp [h, hzero]
  simp_rw [hprod]
  simp

theorem symGL_mul (d : ℕ) (P Q : Matrix (Fin 2) (Fin 2) F) :
    symGL d P ∘ₗ symGL d Q = symGL d (P * Q) := by
  refine LinearMap.ext fun f => funext fun idx => ?_
  simp only [LinearMap.comp_apply, symGL, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx'' _ => ?_
  have hsum : ∑ idx' : Fin d → Fin 2,
      (∏ s : Fin d, P (idx s) (idx' s)) * ((∏ s : Fin d, Q (idx' s) (idx'' s)) * f idx'') =
      (∑ idx' : Fin d → Fin 2, ∏ s : Fin d, (P (idx s) (idx' s) * Q (idx' s) (idx'' s))) * f idx'' := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx' _ => ?_
    rw [← mul_assoc, Finset.prod_mul_distrib]
  rw [hsum]
  congr 1
  simp only [Matrix.mul_apply]
  rw [Fintype.prod_sum (fun s b => P (idx s) b * Q b (idx'' s))]

theorem symGL_mapsTo_sym (d : ℕ) (P : Matrix (Fin 2) (Fin 2) F) {f : FinTensor d F}
    (hf : f ∈ SymSubspace d F) : symGL d P f ∈ SymSubspace d F := by
  intro σ idx
  simp only [symGL, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
  let e : (Fin d → Fin 2) ≃ (Fin d → Fin 2) :=
    { toFun := fun idx' => idx' ∘ σ
      invFun := fun idx' => idx' ∘ σ.symm
      left_inv := fun idx' => by ext s; simp
      right_inv := fun idx' => by ext s; simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun idx' _ => ?_
  simp only [e, Equiv.coe_fn_mk, Function.comp_apply]
  rw [hf σ idx']
  congr 1
  exact Equiv.prod_comp σ (fun s => P (idx s) (idx' s))

theorem symDeriv_mapsTo_sym (d : ℕ) (M : Matrix (Fin 2) (Fin 2) F) {f : FinTensor d F}
    (hf : f ∈ SymSubspace d F) : symDeriv d M f ∈ SymSubspace d F := by
  intro σ idx
  simp only [symDeriv, LinearMap.sum_apply, Finset.sum_apply, siteDeriv,
    LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
  symm
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  have hcomp : Function.update (idx ∘ σ) s b = (Function.update idx (σ s) b) ∘ σ := by
    ext x
    by_cases hx : x = s
    · subst hx; simp
    · have hσ : σ x ≠ σ s := fun h => hx (σ.injective h)
      simp [hx, hσ]
  rw [hcomp]
  exact (hf σ (Function.update idx (σ s) b)).symm

theorem siteDeriv_H_symBasis (d : ℕ) (j : Fin (d + 1)) (s : Fin d) :
    siteDeriv d s (H_mat (F := F)) (symBasis d j) =
      fun idx => (if idx s = 0 then (1 : F) else -1) * symBasis d j idx := by
  ext idx
  by_cases h0 : idx s = 0
  · have hu : Function.update idx s 0 = idx := Function.update_eq_self_iff.mpr h0.symm
    simp [siteDeriv, Fin.sum_univ_two, H_mat, h0, hu]
  · have h1 : idx s = 1 := by omega
    have hu : Function.update idx s 1 = idx := Function.update_eq_self_iff.mpr h1.symm
    simp [siteDeriv, Fin.sum_univ_two, H_mat, h1, hu]

theorem symDeriv_H_symBasis (d : ℕ) (j : Fin (d + 1)) :
    symDeriv d (H_mat (F := F)) (symBasis d j) =
      ((d : F) - 2 * (j.val : F)) • symBasis d j := by
  ext idx
  simp only [symDeriv, LinearMap.sum_apply, Finset.sum_apply, siteDeriv_H_symBasis,
    Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_mul]
  by_cases h : onesCount idx = j.val
  · have hsum : ∑ s : Fin d, (if idx s = 0 then (1 : F) else -1) =
        (d : F) - 2 * (j.val : F) := by
      have hite : ∀ s : Fin d,
          (if idx s = 0 then (1 : F) else -1) = (1 : F) - 2 * (if idx s = 1 then (1 : F) else 0) := by
        intro s
        by_cases hs : idx s = 0
        · simp [hs]
        · have hs1 : idx s = 1 := by omega
          simp [hs1]; ring
      simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_one, ← Finset.mul_sum, Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun s : Fin d => idx s = 1)).card = j.val := h
      simp [hcard]
    rw [hsum]
  · simp [symBasis, h]

theorem symDeriv_equivariant (d : ℕ) (M N P : Matrix (Fin 2) (Fin 2) F)
    (hMN : M * P = P * N) :
    symDeriv d M ∘ₗ symGL d P = symGL d P ∘ₗ symDeriv d N := by
  refine LinearMap.ext fun f => funext fun idx => ?_
  simp only [LinearMap.comp_apply, symDeriv, LinearMap.sum_apply, Finset.sum_apply,
    siteDeriv, symGL, LinearMap.coe_mk, AddHom.coe_mk]
  have hsite : ∀ s : Fin d,
      (∑ b : Fin 2, M (idx s) b *
        ∑ idx' : Fin d → Fin 2, (∏ u : Fin d, P (Function.update idx s b u) (idx' u)) * f idx') =
      (∑ idx'' : Fin d → Fin 2, (∏ u : Fin d, P (idx u) (idx'' u)) *
        ∑ a : Fin 2, N (idx'' s) a * f (Function.update idx'' s a)) := by
    intro s
    have hlhs : (∑ b : Fin 2, M (idx s) b *
        ∑ idx' : Fin d → Fin 2, (∏ u : Fin d, P (Function.update idx s b u) (idx' u)) * f idx') =
        ∑ idx' : Fin d → Fin 2, (M * P) (idx s) (idx' s) *
          (∏ u ∈ Finset.univ.erase s, P (idx u) (idx' u)) * f idx' := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx' _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hsplit := Finset.mul_prod_erase Finset.univ
        (fun u => P (Function.update idx s b u) (idx' u)) (Finset.mem_univ s)
      have herase : ∏ u ∈ Finset.univ.erase s, P (Function.update idx s b u) (idx' u) =
          ∏ u ∈ Finset.univ.erase s, P (idx u) (idx' u) := by
        refine Finset.prod_congr rfl fun u hu => ?_
        have hus : u ≠ s := (Finset.mem_erase.mp hu).1
        simp [Function.update_of_ne hus]
      dsimp only at hsplit
      rw [Function.update_self, herase] at hsplit
      rw [← hsplit]
      ring
    have hrhs : (∑ idx'' : Fin d → Fin 2, (∏ u : Fin d, P (idx u) (idx'' u)) *
        ∑ a : Fin 2, N (idx'' s) a * f (Function.update idx'' s a)) =
        ∑ idx' : Fin d → Fin 2, (P * N) (idx s) (idx' s) *
          (∏ u ∈ Finset.univ.erase s, P (idx u) (idx' u)) * f idx' := by
      simp_rw [Finset.mul_sum]
      let φ : ((Fin d → Fin 2) × Fin 2) ≃ ((Fin d → Fin 2) × Fin 2) :=
        { toFun := fun p => (Function.update p.1 s p.2, p.1 s)
          invFun := fun p => (Function.update p.1 s p.2, p.1 s)
          left_inv := fun p => by
            ext
            · simp [Function.update_idem]
            · simp
          right_inv := fun p => by
            ext
            · simp [Function.update_idem]
            · simp }
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp φ]
      dsimp only [φ]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun idx' _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Equiv.coe_fn_mk, Function.update_self, Function.update_idem,
        Function.update_eq_self]
      have hsplit := Finset.mul_prod_erase Finset.univ
        (fun u => P (idx u) (Function.update idx' s b u)) (Finset.mem_univ s)
      have herase : ∏ u ∈ Finset.univ.erase s, P (idx u) (Function.update idx' s b u) =
          ∏ u ∈ Finset.univ.erase s, P (idx u) (idx' u) := by
        refine Finset.prod_congr rfl fun u hu => ?_
        have hus : u ≠ s := (Finset.mem_erase.mp hu).1
        simp [Function.update_of_ne hus]
      dsimp only at hsplit
      rw [Function.update_self, herase] at hsplit
      rw [← hsplit]
      ring
    rw [hlhs, hrhs, hMN]
  simp_rw [hsite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx'' _ => ?_
  rw [← Finset.mul_sum]

end SingleFactor

section MultiFactor

variable {F : Type*} [Field F] [CharZero F]

/-- Multi-factor ambient tensor space `⨂_{r=1}^m (F^2)^{\otimes d_r}`. -/
abbrev MultiTensor {m : ℕ} (d : Fin m → ℕ) (F : Type*) :=
  (∀ r : Fin m, Fin (d r) → Fin 2) → F

/-- Multi-factor symmetric subspace `⨂_{r=1}^m Sym^{d_r}(F^2)`. -/
def MultiSymSubspace {m : ℕ} (d : Fin m → ℕ) (F : Type*) [Field F] :
    Submodule F (MultiTensor d F) where
  carrier := { f | ∀ (σ : ∀ r : Fin m, Equiv.Perm (Fin (d r)))
      (idx : ∀ r : Fin m, Fin (d r) → Fin 2),
      f (fun r => idx r ∘ σ r) = f idx }
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hg σ idx => by simp [hf σ idx, hg σ idx]
  smul_mem' := fun c _ hf σ idx => by simp [hf σ idx]

/-- Standard product weight basis `e_{\mathbf{j}}` of `MultiSymSubspace d F`. -/
def multiSymBasis {m : ℕ} (d : Fin m → ℕ) (j : ∀ r : Fin m, Fin (d r + 1)) :
    MultiTensor d F :=
  fun idx => ∏ r : Fin m, symBasis (d r) (j r) (idx r)

/-- Canonical witness for multi-index `j`. -/
def multiWitness {m : ℕ} (d : Fin m → ℕ) (j : ∀ r : Fin m, Fin (d r + 1)) :
    ∀ r : Fin m, Fin (d r) → Fin 2 :=
  fun r => symWitness (d r) (j r)

omit [CharZero F] in
lemma multiSymBasis_mem {m : ℕ} (d : Fin m → ℕ) (j : ∀ r : Fin m, Fin (d r + 1)) :
    (multiSymBasis d j : MultiTensor d F) ∈ MultiSymSubspace d F := by
  intro σ idx
  simp only [multiSymBasis]
  refine Finset.prod_congr rfl fun r _ => ?_
  exact symBasis_mem (d r) (j r) (σ r) (idx r)

/-- Multi-factor basis vector bundled in `MultiSymSubspace d F`. -/
def multiSymBasisElem {m : ℕ} (d : Fin m → ℕ) (j : ∀ r : Fin m, Fin (d r + 1)) :
    MultiSymSubspace d F :=
  ⟨multiSymBasis d j, multiSymBasis_mem d j⟩

omit [CharZero F] in
lemma multiSymBasis_witness {m : ℕ} (d : Fin m → ℕ)
    (j j' : ∀ r : Fin m, Fin (d r + 1)) :
    (multiSymBasis d j : MultiTensor d F) (multiWitness d j') =
      if j' = j then 1 else 0 := by
  simp only [multiSymBasis, multiWitness, symBasis_symWitness]
  by_cases h : j' = j
  · subst h; simp
  · have hex : ∃ r : Fin m, j' r ≠ j r := by
      by_contra hforall
      push Not at hforall
      exact h (funext hforall)
    rcases hex with ⟨r0, hr0⟩
    have hzero : ∏ r : Fin m, (if j' r = j r then (1 : F) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r0) (by simp [hr0])
    simp [h, hzero]

omit [CharZero F] in
theorem multiSymBasis_linearIndependent {m : ℕ} (d : Fin m → ℕ) :
    LinearIndependent F (multiSymBasisElem (F := F) d) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hval := congrArg (fun x : MultiSymSubspace d F =>
      (x : MultiTensor d F) (multiWitness d j)) hc
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hval
  change ∑ i : (∀ r : Fin m, Fin (d r + 1)),
      c i * multiSymBasis (F := F) d i (multiWitness d j) = 0 at hval
  simp_rw [multiSymBasis_witness] at hval
  simpa using hval

omit [CharZero F] in
theorem multiSymBasis_span {m : ℕ} (d : Fin m → ℕ) :
    Submodule.span F (Set.range (multiSymBasisElem (F := F) d)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hdecomp : f = ∑ j : (∀ r : Fin m, Fin (d r + 1)),
      (f : MultiTensor d F) (multiWitness d j) • multiSymBasisElem d j := by
    ext idx
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    change (f : MultiTensor d F) idx =
      ∑ j : (∀ r : Fin m, Fin (d r + 1)),
        (f : MultiTensor d F) (multiWitness d j) * multiSymBasis (F := F) d j idx
    let j0 : ∀ r : Fin m, Fin (d r + 1) :=
      fun r => ⟨onesCount (idx r), Nat.lt_succ_of_le (onesCount_le (idx r))⟩
    have hj0 : ∀ j : (∀ r : Fin m, Fin (d r + 1)),
        (f : MultiTensor d F) (multiWitness d j) * multiSymBasis (F := F) d j idx =
          if j = j0 then (f : MultiTensor d F) (multiWitness d j0) else 0 := by
      intro j
      by_cases h : j = j0
      · subst h
        have h1 : multiSymBasis (F := F) d j0 idx = 1 := by
          simp only [multiSymBasis]
          refine Finset.prod_eq_one fun r _ => ?_
          simp [symBasis, j0]
        simp [h1]
      · have hex : ∃ r : Fin m, j r ≠ j0 r := by
          by_contra hforall
          push Not at hforall
          exact h (funext hforall)
        rcases hex with ⟨r0, hr0⟩
        have hne : onesCount (idx r0) ≠ (j r0).val :=
          fun heq => hr0 (Fin.ext heq.symm)
        have h0 : multiSymBasis (F := F) d j idx = 0 := by
          simp only [multiSymBasis]
          exact Finset.prod_eq_zero (Finset.mem_univ r0) (by simp [symBasis, hne])
        simp [h, h0]
    simp_rw [hj0]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hperm : ∀ r : Fin m, ∃ σr : Equiv.Perm (Fin (d r)),
        symWitness (d r) (j0 r) ∘ σr = idx r :=
      fun r => exists_perm_symWitness (d r) (j0 r) (idx r) rfl
    let σ : ∀ r : Fin m, Equiv.Perm (Fin (d r)) := fun r => Classical.choose (hperm r)
    have hσ : (fun r => multiWitness d j0 r ∘ σ r) = idx :=
      funext fun r => Classical.choose_spec (hperm r)
    have hinv := f.2 σ (multiWitness d j0)
    simpa [hσ] using hinv
  rw [hdecomp]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Canonical product weight basis of `MultiSymSubspace d F`. -/
noncomputable def multiSymBasis_basis {m : ℕ} (d : Fin m → ℕ) :
    Module.Basis (∀ r : Fin m, Fin (d r + 1)) F (MultiSymSubspace d F) :=
  Module.Basis.mk (multiSymBasis_linearIndependent d) (by rw [multiSymBasis_span])

omit [CharZero F] in
lemma multiSymBasis_basis_apply {m : ℕ} (d : Fin m → ℕ)
    (j : ∀ r : Fin m, Fin (d r + 1)) :
    multiSymBasis_basis (F := F) d j = multiSymBasisElem d j := by
  simp [multiSymBasis_basis]

/-- Multi-factor `GL_2` tensor action `⨂_{r=1}^m Sym^{d_r}(P_r)` on `MultiTensor d F`. -/
def multiGL {m : ℕ} (d : Fin m → ℕ) (P : Fin m → Matrix (Fin 2) (Fin 2) F) :
    MultiTensor d F →ₗ[F] MultiTensor d F where
  toFun f idx := ∑ idx' : (∀ r : Fin m, Fin (d r) → Fin 2),
    (∏ r : Fin m, ∏ s : Fin (d r), P r (idx r s) (idx' r s)) * f idx'
  map_add' f g := by
    ext idx
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext idx
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx' _ => ?_
    ring

/-- Single-factor single-site Lie derivation on `MultiTensor d F`. -/
def multiSiteDeriv {m : ℕ} (d : Fin m → ℕ) (r : Fin m) (s : Fin (d r))
    (M : Matrix (Fin 2) (Fin 2) F) : MultiTensor d F →ₗ[F] MultiTensor d F where
  toFun f idx := ∑ b : Fin 2, M (idx r s) b *
    f (Function.update idx r (Function.update (idx r) s b))
  map_add' f g := by
    ext idx
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext idx
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

/-- Multi-factor Lie algebra action `∑_r I ⊗ ... ⊗ ρ_{d_r}(M_r) ⊗ ... ⊗ I`. -/
def multiDeriv {m : ℕ} (d : Fin m → ℕ) (M : Fin m → Matrix (Fin 2) (Fin 2) F) :
    MultiTensor d F →ₗ[F] MultiTensor d F :=
  ∑ r : Fin m, ∑ s : Fin (d r), multiSiteDeriv d r s (M r)

omit [CharZero F] in
theorem multiGL_one {m : ℕ} (d : Fin m → ℕ) :
    multiGL d (fun _ => (1 : Matrix (Fin 2) (Fin 2) F)) = LinearMap.id := by
  refine LinearMap.ext fun f => funext fun idx => ?_
  simp only [multiGL, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
  have hprod : ∀ idx' : (∀ r : Fin m, Fin (d r) → Fin 2),
      (∏ r : Fin m, ∏ s : Fin (d r), (1 : Matrix (Fin 2) (Fin 2) F) (idx r s) (idx' r s)) * f idx' =
        if idx' = idx then f idx else 0 := by
    intro idx'
    by_cases h : idx' = idx
    · subst h; simp
    · have hex : ∃ r : Fin m, ∃ s : Fin (d r), idx r s ≠ idx' r s := by
        by_contra hforall
        push Not at hforall
        exact h (funext fun r => funext fun s => (hforall r s).symm)
      rcases hex with ⟨r0, s0, hrs⟩
      have hzero : ∏ r : Fin m, ∏ s : Fin (d r),
          (1 : Matrix (Fin 2) (Fin 2) F) (idx r s) (idx' r s) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r0)
          (Finset.prod_eq_zero (Finset.mem_univ s0) (by simp [hrs]))
      simp [h, hzero]
  simp_rw [hprod]
  simp

omit [CharZero F] in
theorem multiGL_mul {m : ℕ} (d : Fin m → ℕ)
    (P Q : Fin m → Matrix (Fin 2) (Fin 2) F) :
    multiGL d P ∘ₗ multiGL d Q = multiGL d (fun r => P r * Q r) := by
  refine LinearMap.ext fun f => funext fun idx => ?_
  simp only [LinearMap.comp_apply, multiGL, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx'' _ => ?_
  have hsum : ∑ idx' : (∀ r : Fin m, Fin (d r) → Fin 2),
      (∏ r : Fin m, ∏ s : Fin (d r), P r (idx r s) (idx' r s)) *
        ((∏ r : Fin m, ∏ s : Fin (d r), Q r (idx' r s) (idx'' r s)) * f idx'') =
      (∑ idx' : (∀ r : Fin m, Fin (d r) → Fin 2),
        ∏ r : Fin m, ∏ s : Fin (d r), (P r (idx r s) (idx' r s) * Q r (idx' r s) (idx'' r s))) * f idx'' := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx' _ => ?_
    rw [← mul_assoc]
    congr 1
    simp_rw [← Finset.prod_mul_distrib]
  rw [hsum]
  congr 1
  have hpi : (∏ r : Fin m, ∏ s : Fin (d r), (P r * Q r) (idx r s) (idx'' r s)) =
      ∏ r : Fin m, ∑ g : Fin (d r) → Fin 2,
        ∏ s : Fin (d r), (P r (idx r s) (g s) * Q r (g s) (idx'' r s)) := by
    refine Finset.prod_congr rfl fun r _ => ?_
    simp only [Matrix.mul_apply]
    exact Fintype.prod_sum (fun s b => P r (idx r s) b * Q r b (idx'' r s))
  rw [hpi]
  symm
  exact Fintype.prod_sum
    (fun (r : Fin m) (g : Fin (d r) → Fin 2) =>
      ∏ s : Fin (d r), P r (idx r s) (g s) * Q r (g s) (idx'' r s))

omit [CharZero F] in
theorem multiGL_mapsTo_sym {m : ℕ} (d : Fin m → ℕ)
    (P : Fin m → Matrix (Fin 2) (Fin 2) F) {f : MultiTensor d F}
    (hf : f ∈ MultiSymSubspace d F) : multiGL d P f ∈ MultiSymSubspace d F := by
  intro σ idx
  simp only [multiGL, LinearMap.coe_mk, AddHom.coe_mk]
  let e : (∀ r : Fin m, Fin (d r) → Fin 2) ≃ (∀ r : Fin m, Fin (d r) → Fin 2) :=
    { toFun := fun idx' r => idx' r ∘ σ r
      invFun := fun idx' r => idx' r ∘ (σ r).symm
      left_inv := fun idx' => by ext r s; simp
      right_inv := fun idx' => by ext r s; simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun idx' _ => ?_
  simp only [e, Equiv.coe_fn_mk]
  rw [hf σ idx']
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  exact Equiv.prod_comp (σ r) (fun s => P r (idx r s) (idx' r s))

omit [CharZero F] in
theorem multiDeriv_mapsTo_sym {m : ℕ} (d : Fin m → ℕ)
    (M : Fin m → Matrix (Fin 2) (Fin 2) F) {f : MultiTensor d F}
    (hf : f ∈ MultiSymSubspace d F) : multiDeriv d M f ∈ MultiSymSubspace d F := by
  intro σ idx
  simp only [multiDeriv, LinearMap.sum_apply, Finset.sum_apply, multiSiteDeriv,
    LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun r _ => ?_
  symm
  rw [← Equiv.sum_comp (σ r)]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  have hcomp : Function.update (fun r' => idx r' ∘ σ r') r (Function.update (idx r ∘ σ r) s b) =
      fun r' => (Function.update idx r (Function.update (idx r) (σ r s) b)) r' ∘ σ r' := by
    ext r' x
    by_cases hr : r' = r
    · subst hr
      simp only [Function.update_self, Function.comp_apply]
      by_cases hx : x = s
      · subst hx; simp
      · have hσ : σ r' x ≠ σ r' s := fun h => hx ((σ r').injective h)
        simp [hx, hσ]
    · simp [Function.update_of_ne hr]
  rw [hcomp]
  exact (hf σ (Function.update idx r (Function.update (idx r) (σ r s) b))).symm

omit [CharZero F] in
theorem multiSiteDeriv_smul {m : ℕ} (d : Fin m → ℕ) (r : Fin m) (s : Fin (d r))
    (c : F) (M : Matrix (Fin 2) (Fin 2) F) :
    multiSiteDeriv d r s (c • M) = c • multiSiteDeriv d r s M := by
  refine LinearMap.ext fun f => funext fun idx => ?_
  simp only [multiSiteDeriv, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

omit [CharZero F] in
theorem multiDeriv_smul_H {m : ℕ} (d : Fin m → ℕ) (c : Fin m → F)
    (j : ∀ r : Fin m, Fin (d r + 1)) :
    multiDeriv d (fun r => c r • (H_mat (F := F))) (multiSymBasis d j) =
      (∑ r : Fin m, c r * ((d r : F) - 2 * ((j r).val : F))) • multiSymBasis d j := by
  ext idx
  simp only [multiDeriv, LinearMap.sum_apply, Finset.sum_apply, multiSiteDeriv_smul,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum, mul_assoc]
  congr 1
  have hsite : ∀ s : Fin (d r),
      multiSiteDeriv d r s (H_mat (F := F)) (multiSymBasis d j) idx =
        (if idx r s = 0 then (1 : F) else -1) * multiSymBasis d j idx := by
    intro s
    by_cases h0 : idx r s = 0
    · have hu : Function.update (idx r) s 0 = idx r := Function.update_eq_self_iff.mpr h0.symm
      simp [multiSiteDeriv, Fin.sum_univ_two, H_mat, h0, hu]
    · have h1 : idx r s = 1 := by omega
      have hu : Function.update (idx r) s 1 = idx r := Function.update_eq_self_iff.mpr h1.symm
      simp [multiSiteDeriv, Fin.sum_univ_two, H_mat, h1, hu]
  simp_rw [hsite, ← Finset.sum_mul]
  by_cases hr : onesCount (idx r) = (j r).val
  · have hsum : ∑ s : Fin (d r), (if idx r s = 0 then (1 : F) else -1) =
        (d r : F) - 2 * ((j r).val : F) := by
      have hite : ∀ s : Fin (d r),
          (if idx r s = 0 then (1 : F) else -1) =
            (1 : F) - 2 * (if idx r s = 1 then (1 : F) else 0) := by
        intro s
        by_cases hs : idx r s = 0
        · simp [hs]
        · have hs1 : idx r s = 1 := by omega
          simp [hs1]; ring
      simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_one, ← Finset.mul_sum, Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun s : Fin (d r) => idx r s = 1)).card = (j r).val := hr
      simp [hcard]
    rw [hsum]
  · have hzero : multiSymBasis (F := F) d j idx = 0 := by
      simp only [multiSymBasis]
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [symBasis, hr])
    simp [hzero]

omit [CharZero F] in
theorem multiDeriv_equivariant {m : ℕ} (d : Fin m → ℕ)
    (M N P : Fin m → Matrix (Fin 2) (Fin 2) F)
    (hMN : ∀ r : Fin m, M r * P r = P r * N r) :
    multiDeriv d M ∘ₗ multiGL d P = multiGL d P ∘ₗ multiDeriv d N := by
  refine LinearMap.ext fun f => funext fun idx => ?_
  simp only [LinearMap.comp_apply, multiDeriv, LinearMap.sum_apply, Finset.sum_apply,
    multiSiteDeriv, multiGL, LinearMap.coe_mk, AddHom.coe_mk]
  have hsite : ∀ r : Fin m, ∀ s : Fin (d r),
      (∑ b : Fin 2, M r (idx r s) b *
        ∑ idx' : (∀ r' : Fin m, Fin (d r') → Fin 2),
          (∏ r' : Fin m, ∏ s' : Fin (d r'),
            P r' (Function.update idx r (Function.update (idx r) s b) r' s') (idx' r' s')) * f idx') =
      (∑ idx'' : (∀ r' : Fin m, Fin (d r') → Fin 2),
        (∏ r' : Fin m, ∏ s' : Fin (d r'), P r' (idx r' s') (idx'' r' s')) *
          ∑ a : Fin 2, N r (idx'' r s) a *
            f (Function.update idx'' r (Function.update (idx'' r) s a))) := by
    intro r s
    have hlhs : (∑ b : Fin 2, M r (idx r s) b *
        ∑ idx' : (∀ r' : Fin m, Fin (d r') → Fin 2),
          (∏ r' : Fin m, ∏ s' : Fin (d r'),
            P r' (Function.update idx r (Function.update (idx r) s b) r' s') (idx' r' s')) * f idx') =
        ∑ idx' : (∀ r' : Fin m, Fin (d r') → Fin 2),
          (M r * P r) (idx r s) (idx' r s) *
            ((∏ u ∈ Finset.univ.erase s, P r (idx r u) (idx' r u)) *
              (∏ r' ∈ Finset.univ.erase r, ∏ s' : Fin (d r'), P r' (idx r' s') (idx' r' s'))) * f idx' := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx' _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hsplit_r := Finset.mul_prod_erase Finset.univ
        (fun r' => ∏ s' : Fin (d r'),
          P r' (Function.update idx r (Function.update (idx r) s b) r' s') (idx' r' s'))
        (Finset.mem_univ r)
      have herase_r : (∏ r' ∈ Finset.univ.erase r, ∏ s' : Fin (d r'),
            P r' (Function.update idx r (Function.update (idx r) s b) r' s') (idx' r' s')) =
          (∏ r' ∈ Finset.univ.erase r, ∏ s' : Fin (d r'), P r' (idx r' s') (idx' r' s')) := by
        refine Finset.prod_congr rfl fun r' hr' => ?_
        have hrne : r' ≠ r := (Finset.mem_erase.mp hr').1
        refine Finset.prod_congr rfl fun s' _ => ?_
        simp [Function.update_of_ne hrne]
      have hsplit_s := Finset.mul_prod_erase Finset.univ
        (fun s' => P r (Function.update idx r (Function.update (idx r) s b) r s') (idx' r s'))
        (Finset.mem_univ s)
      have herase_s : (∏ s' ∈ Finset.univ.erase s,
            P r (Function.update (idx r) s b s') (idx' r s')) =
          (∏ s' ∈ Finset.univ.erase s, P r (idx r s') (idx' r s')) := by
        refine Finset.prod_congr rfl fun s' hs' => ?_
        have hsne : s' ≠ s := (Finset.mem_erase.mp hs').1
        simp [Function.update_of_ne hsne]
      dsimp only at hsplit_r hsplit_s
      simp only [Function.update_self] at hsplit_r hsplit_s
      rw [herase_s] at hsplit_s
      rw [herase_r, ← hsplit_s] at hsplit_r
      rw [← hsplit_r]
      ring
    have hrhs : (∑ idx'' : (∀ r' : Fin m, Fin (d r') → Fin 2),
        (∏ r' : Fin m, ∏ s' : Fin (d r'), P r' (idx r' s') (idx'' r' s')) *
          ∑ a : Fin 2, N r (idx'' r s) a *
            f (Function.update idx'' r (Function.update (idx'' r) s a))) =
        ∑ idx' : (∀ r' : Fin m, Fin (d r') → Fin 2),
          (P r * N r) (idx r s) (idx' r s) *
            ((∏ u ∈ Finset.univ.erase s, P r (idx r u) (idx' r u)) *
              (∏ r' ∈ Finset.univ.erase r, ∏ s' : Fin (d r'), P r' (idx r' s') (idx' r' s'))) * f idx' := by
      simp_rw [Finset.mul_sum]
      let φ : ((∀ r' : Fin m, Fin (d r') → Fin 2) × Fin 2) ≃
          ((∀ r' : Fin m, Fin (d r') → Fin 2) × Fin 2) :=
        { toFun := fun p => (Function.update p.1 r (Function.update (p.1 r) s p.2), p.1 r s)
          invFun := fun p => (Function.update p.1 r (Function.update (p.1 r) s p.2), p.1 r s)
          left_inv := fun p => by
            ext r' s'
            · by_cases hr : r' = r
              · subst hr; simp [Function.update_idem]
              · simp [Function.update_of_ne hr]
            · simp
          right_inv := fun p => by
            ext r' s'
            · by_cases hr : r' = r
              · subst hr; simp [Function.update_idem]
              · simp [Function.update_of_ne hr]
            · simp }
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp φ]
      dsimp only [φ]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun idx' _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Equiv.coe_fn_mk, Function.update_self]
      have hupd : Function.update (Function.update idx' r (Function.update (idx' r) s b)) r
          (Function.update (Function.update (idx' r) s b) s (idx' r s)) = idx' := by
        ext r' s'
        by_cases hr : r' = r
        · subst hr; simp [Function.update_idem]
        · simp [Function.update_of_ne hr]
      rw [hupd]
      have hsplit_r := Finset.mul_prod_erase Finset.univ
        (fun r' => ∏ s' : Fin (d r'),
          P r' (idx r' s') (Function.update idx' r (Function.update (idx' r) s b) r' s'))
        (Finset.mem_univ r)
      have herase_r : (∏ r' ∈ Finset.univ.erase r, ∏ s' : Fin (d r'),
            P r' (idx r' s') (Function.update idx' r (Function.update (idx' r) s b) r' s')) =
          (∏ r' ∈ Finset.univ.erase r, ∏ s' : Fin (d r'), P r' (idx r' s') (idx' r' s')) := by
        refine Finset.prod_congr rfl fun r' hr' => ?_
        have hrne : r' ≠ r := (Finset.mem_erase.mp hr').1
        refine Finset.prod_congr rfl fun s' _ => ?_
        simp [Function.update_of_ne hrne]
      have hsplit_s := Finset.mul_prod_erase Finset.univ
        (fun s' => P r (idx r s') (Function.update idx' r (Function.update (idx' r) s b) r s'))
        (Finset.mem_univ s)
      have herase_s : (∏ s' ∈ Finset.univ.erase s,
            P r (idx r s') (Function.update (idx' r) s b s')) =
          (∏ s' ∈ Finset.univ.erase s, P r (idx r s') (idx' r s')) := by
        refine Finset.prod_congr rfl fun s' hs' => ?_
        have hsne : s' ≠ s := (Finset.mem_erase.mp hs').1
        simp [Function.update_of_ne hsne]
      dsimp only at hsplit_r hsplit_s
      simp only [Function.update_self] at hsplit_r hsplit_s
      rw [herase_s] at hsplit_s
      rw [herase_r, ← hsplit_s] at hsplit_r
      rw [← hsplit_r]
      ring
    rw [hlhs, hrhs, hMN r]
  have hswap : (∑ r : Fin m, ∑ s : Fin (d r), ∑ b : Fin 2,
      M r (idx r s) b * ∑ idx' : (∀ r' : Fin m, Fin (d r') → Fin 2),
        (∏ r' : Fin m, ∏ s' : Fin (d r'),
          P r' (Function.update idx r (Function.update (idx r) s b) r' s') (idx' r' s')) * f idx') =
      ∑ r : Fin m, ∑ s : Fin (d r), ∑ idx'' : (∀ r' : Fin m, Fin (d r') → Fin 2),
        (∏ r' : Fin m, ∏ s' : Fin (d r'), P r' (idx r' s') (idx'' r' s')) *
          ∑ a : Fin 2, N r (idx'' r s) a *
            f (Function.update idx'' r (Function.update (idx'' r) s a)) :=
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => hsite r s
  rw [hswap]
  have hinner : ∀ r : Fin m,
      (∑ s : Fin (d r), ∑ idx'' : (∀ r' : Fin m, Fin (d r') → Fin 2),
        (∏ r' : Fin m, ∏ s' : Fin (d r'), P r' (idx r' s') (idx'' r' s')) *
          ∑ a : Fin 2, N r (idx'' r s) a *
            f (Function.update idx'' r (Function.update (idx'' r) s a))) =
      ∑ idx'' : (∀ r' : Fin m, Fin (d r') → Fin 2),
        (∏ r' : Fin m, ∏ s' : Fin (d r'), P r' (idx r' s') (idx'' r' s')) *
          ∑ s : Fin (d r), ∑ a : Fin 2, N r (idx'' r s) a *
            f (Function.update idx'' r (Function.update (idx'' r) s a)) := by
    intro r
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx'' _ => ?_
    rw [← Finset.mul_sum]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx'' _ => ?_
  rw [← Finset.mul_sum]

/-! ### Restriction to `MultiSymSubspace` and Resolution of Problems 11.1, 11.2, 11.3 -/

/-- Restricted `GL_2` tensor action on `MultiSymSubspace d F`. -/
def multiGL_sym {m : ℕ} (d : Fin m → ℕ) (P : Fin m → Matrix (Fin 2) (Fin 2) F) :
    MultiSymSubspace d F →ₗ[F] MultiSymSubspace d F :=
  (multiGL d P).restrict (fun _ hf => multiGL_mapsTo_sym d P hf)

omit [CharZero F] in
theorem multiGL_sym_one {m : ℕ} (d : Fin m → ℕ) :
    multiGL_sym d (fun _ => (1 : Matrix (Fin 2) (Fin 2) F)) = LinearMap.id := by
  ext ⟨f, hf⟩ idx
  exact congrFun (congrArg (fun L : MultiTensor d F →ₗ[F] MultiTensor d F => L f) (multiGL_one d)) idx

omit [CharZero F] in
theorem multiGL_sym_mul {m : ℕ} (d : Fin m → ℕ)
    (P Q : Fin m → Matrix (Fin 2) (Fin 2) F) :
    multiGL_sym d P ∘ₗ multiGL_sym d Q = multiGL_sym d (fun r => P r * Q r) := by
  ext ⟨f, hf⟩ idx
  exact congrFun (congrArg (fun L : MultiTensor d F →ₗ[F] MultiTensor d F => L f)
    (multiGL_mul d P Q)) idx

/-- Linear equivalence `⨂_r Sym^{d_r}(P_X(t_r))` on `MultiSymSubspace d F`. -/
noncomputable def multiGL_equiv {m : ℕ} (d : Fin m → ℕ)
    (P : Fin m → Matrix (Fin 2) (Fin 2) F)
    (hP : ∀ r : Fin m, IsUnit (P r).det) :
    MultiSymSubspace d F ≃ₗ[F] MultiSymSubspace d F :=
  LinearEquiv.ofLinear (multiGL_sym d P) (multiGL_sym d (fun r => (P r)⁻¹))
    (by
      rw [multiGL_sym_mul]
      have h1 : (fun r => P r * (P r)⁻¹) = fun _ => (1 : Matrix (Fin 2) (Fin 2) F) :=
        funext fun r => Matrix.mul_nonsing_inv _ (hP r)
      rw [h1]
      exact multiGL_sym_one d)
    (by
      rw [multiGL_sym_mul]
      have h1 : (fun r => (P r)⁻¹ * P r) = fun _ => (1 : Matrix (Fin 2) (Fin 2) F) :=
        funext fun r => Matrix.nonsing_inv_mul _ (hP r)
      rw [h1]
      exact multiGL_sym_one d)

/-- Twisted Onsager action of `(X, k)` on `V = F_{α, α*} ⊗ ⨂_{r=1}^m V_{d_r}(t_r)`. -/
def onsagerOp {m : ℕ} (d : Fin m → ℕ) (t : Fin m → F) (α α_star : F)
    (X : Family) (k : ℕ) : MultiSymSubspace d F →ₗ[F] MultiSymSubspace d F :=
  (chi_fam α α_star k X) • LinearMap.id +
    (multiDeriv d (fun r => rec_fam (t r) k X)).restrict
      (fun _ hf => multiDeriv_mapsTo_sym d (fun r => rec_fam (t r) k X) hf)

/-- Explicit `k`-independent common eigenbasis `{v^{(X)}_j}` of `V` for family `X`. -/
noncomputable def familyEigenbasis {m : ℕ} (d : Fin m → ℕ) (t : Fin m → F)
    (ht : ∀ r : Fin m, t r ≠ 0 ∧ t r ≠ -1) (X : Family) :
    Module.Basis (∀ r : Fin m, Fin (d r + 1)) F (MultiSymSubspace d F) :=
  (multiSymBasis_basis d).map
    (multiGL_equiv d (fun r => P_fam (t r) X)
      (fun r => isUnit_det_P_fam (t r) (ht r).1 (ht r).2 X))

/-- Exact predicted eigenvalue of `onsagerOp ... X k` on `familyEigenbasis ... X j`. -/
def onsagerEigenvalue {m : ℕ} (d : Fin m → ℕ) (t : Fin m → F) (α α_star : F)
    (X : Family) (k : ℕ) (j : ∀ r : Fin m, Fin (d r + 1)) : F :=
  chi_fam α α_star k X +
    ∑ r : Fin m, coeff_fam (t r) k X * ((d r : F) - 2 * ((j r).val : F))

/-- **Complete Resolution of Problems 11.1 & 11.2(i)–(iv) of arXiv:2611.28581v1**:
For any `m : ℕ`, `d : Fin m → ℕ`, `t : Fin m → F` (`t r ≠ 0, -1`), and `α, α* : F`,
for every family `X ∈ {A, B, ψ, \tilde{ψ}}` and every `k : ℕ`, `familyEigenbasis d t ht X`
is a `k`-independent basis of `V` consisting of common eigenvectors of `onsagerOp d t α α_star X k`
with exact eigenvalue `onsagerEigenvalue d t α α_star X k j`. -/
theorem problems_11_1_and_11_2 {m : ℕ} (d : Fin m → ℕ) (t : Fin m → F)
    (ht : ∀ r : Fin m, t r ≠ 0 ∧ t r ≠ -1) (α α_star : F)
    (X : Family) (k : ℕ) (j : ∀ r : Fin m, Fin (d r + 1)) :
    onsagerOp d t α α_star X k (familyEigenbasis d t ht X j) =
      onsagerEigenvalue d t α α_star X k j • familyEigenbasis d t ht X j := by
  have hP : ∀ r : Fin m, rec_fam (t r) k X * P_fam (t r) X =
      P_fam (t r) X * (coeff_fam (t r) k X • H_mat) := by
    intro r
    rw [rec_fam_eq (t r) (ht r).1 (ht r).2 k X, Matrix.smul_mul,
      P_mul_H_eq_M_mul_P (t r) (ht r).1 (ht r).2 X, Matrix.mul_smul]
  have heq : multiDeriv d (fun r => rec_fam (t r) k X)
      (multiGL d (fun r => P_fam (t r) X) (multiSymBasis d j)) =
      multiGL d (fun r => P_fam (t r) X)
        (multiDeriv d (fun r => coeff_fam (t r) k X • (H_mat (F := F))) (multiSymBasis d j)) :=
    congrArg (fun L : MultiTensor d F →ₗ[F] MultiTensor d F => L (multiSymBasis d j))
      (multiDeriv_equivariant d _ _ _ hP)
  have hbasis_coe : (familyEigenbasis d t ht X j : MultiTensor d F) =
      multiGL d (fun r => P_fam (t r) X) (multiSymBasis d j) := by
    simp [familyEigenbasis, multiGL_equiv, multiGL_sym, multiSymBasis_basis_apply, multiSymBasisElem]
  ext idx
  simp only [onsagerOp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.restrict_apply, Submodule.coe_add, Submodule.coe_smul_of_tower,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, onsagerEigenvalue]
  rw [hbasis_coe, heq, multiDeriv_smul_H, LinearMap.map_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [add_mul]

/-- Matrix form of Problems 11.1 & 11.2: in `familyEigenbasis d t ht X`, every `onsagerOp ... X k`
is strictly diagonal with diagonal entries `onsagerEigenvalue d t α α_star X k`. -/
theorem onsagerOp_toMatrix_diagonal {m : ℕ} (d : Fin m → ℕ) (t : Fin m → F)
    (ht : ∀ r : Fin m, t r ≠ 0 ∧ t r ≠ -1) (α α_star : F) (X : Family) (k : ℕ) :
    LinearMap.toMatrix (familyEigenbasis d t ht X) (familyEigenbasis d t ht X)
      (onsagerOp d t α α_star X k) =
      Matrix.diagonal (onsagerEigenvalue d t α α_star X k) := by
  ext i j
  rw [LinearMap.toMatrix_apply, problems_11_1_and_11_2, map_smul,
    Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Single-factor matrix entries of `Sym^d(P)` in `symBasis_basis d`. -/
noncomputable def symPowerMatrix (d : ℕ) (P : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  LinearMap.toMatrix (symBasis_basis (F := F) d) (symBasis_basis (F := F) d)
    ((symGL d P).restrict (fun _ hf => symGL_mapsTo_sym d P hf))

/-- **Complete Resolution of Problem 11.3 of arXiv:2611.28581v1**:
The change-of-basis map from `familyEigenbasis d t ht Y` to `familyEigenbasis d t ht X`
is `⨂_{r=1}^m Sym^{d_r}(P_Y(t_r)⁻¹ * P_X(t_r))` (relative to `familyEigenbasis d t ht Y`),
and its transition matrix entries factor as the exact Kronecker product
`∏ r : Fin m, symPowerMatrix (d r) ((P_fam (t r) Y)⁻¹ * P_fam (t r) X) (i r) (j r)`. -/
theorem problem_11_3_transition_operator {m : ℕ} (d : Fin m → ℕ) (t : Fin m → F)
    (ht : ∀ r : Fin m, t r ≠ 0 ∧ t r ≠ -1) (X Y : Family)
    (j : ∀ r : Fin m, Fin (d r + 1)) :
    familyEigenbasis d t ht X j =
      multiGL_sym d (fun r => P_fam (t r) Y)
        (multiGL_sym d (fun r => (P_fam (t r) Y)⁻¹ * P_fam (t r) X)
          (multiSymBasisElem d j)) := by
  have h1 : (familyEigenbasis d t ht X j) =
      multiGL_sym d (fun r => P_fam (t r) X) (multiSymBasisElem d j) := by
    simp [familyEigenbasis, multiGL_equiv, multiSymBasis_basis_apply]
  rw [h1]
  have hcomp := congrArg (fun L : MultiSymSubspace d F →ₗ[F] MultiSymSubspace d F =>
      L (multiSymBasisElem d j))
    (multiGL_sym_mul d (fun r => P_fam (t r) Y) (fun r => (P_fam (t r) Y)⁻¹ * P_fam (t r) X))
  dsimp only [LinearMap.comp_apply] at hcomp
  rw [hcomp]
  congr 2
  funext r
  rw [← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_P_fam (t r) (ht r).1 (ht r).2 Y),
    Matrix.one_mul]

/-- Entrywise Kronecker factorization of the transition matrix `T_{X → Y}` in `familyEigenbasis d t ht Y`. -/
theorem problem_11_3_kronecker_entries {m : ℕ} (d : Fin m → ℕ) (t : Fin m → F)
    (ht : ∀ r : Fin m, t r ≠ 0 ∧ t r ≠ -1) (X Y : Family)
    (i j : ∀ r : Fin m, Fin (d r + 1)) :
    (familyEigenbasis d t ht Y).repr (familyEigenbasis d t ht X j) i =
      ∏ r : Fin m, symPowerMatrix (d r) ((P_fam (t r) Y)⁻¹ * P_fam (t r) X) (i r) (j r) := by
  have hrepr : (familyEigenbasis d t ht Y).repr (familyEigenbasis d t ht X j) =
      (multiSymBasis_basis d).repr
        (multiGL_sym d (fun r => (P_fam (t r) Y)⁻¹ * P_fam (t r) X) (multiSymBasisElem d j)) := by
    rw [problem_11_3_transition_operator]
    simp only [familyEigenbasis, Module.Basis.map_repr]
    change (multiSymBasis_basis d).repr
        ((multiGL_equiv d (fun r => P_fam (t r) Y)
          (fun r => isUnit_det_P_fam (t r) (ht r).1 (ht r).2 Y)).symm
          ((multiGL_equiv d (fun r => P_fam (t r) Y)
            (fun r => isUnit_det_P_fam (t r) (ht r).1 (ht r).2 Y))
            (multiGL_sym d (fun r => (P_fam (t r) Y)⁻¹ * P_fam (t r) X)
              (multiSymBasisElem d j)))) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [hrepr]
  have hcoeff_multi : ∀ (v : MultiSymSubspace d F),
      (multiSymBasis_basis d).repr v i = (v : MultiTensor d F) (multiWitness d i) := by
    intro v
    have hv := (multiSymBasis_basis d).sum_repr v
    have hval := congrArg (fun w : MultiSymSubspace d F =>
        (w : MultiTensor d F) (multiWitness d i)) hv
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hval
    have hcoe : ∀ k : (∀ r : Fin m, Fin (d r + 1)),
        ((multiSymBasis_basis (F := F) d k : MultiSymSubspace d F) : MultiTensor d F)
          (multiWitness d i) = if i = k then 1 else 0 := by
      intro k
      rw [multiSymBasis_basis_apply]
      exact multiSymBasis_witness d k i
    simp_rw [hcoe] at hval
    simpa [eq_comm] using hval.symm
  have hcoeff_single : ∀ (r : Fin m) (v : SymSubspace (d r) F),
      (symBasis_basis (d r)).repr v (i r) = (v : FinTensor (d r) F) (symWitness (d r) (i r)) := by
    intro r v
    have hv := (symBasis_basis (d r)).sum_repr v
    have hval := congrArg (fun w : SymSubspace (d r) F =>
        (w : FinTensor (d r) F) (symWitness (d r) (i r))) hv
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hval
    have hcoe : ∀ k : Fin (d r + 1),
        ((symBasis_basis (F := F) (d r) k : SymSubspace (d r) F) : FinTensor (d r) F)
          (symWitness (d r) (i r)) = if i r = k then 1 else 0 := by
      intro k
      rw [symBasis_basis_apply]
      exact symBasis_symWitness (d r) k (i r)
    simp_rw [hcoe] at hval
    simpa [eq_comm] using hval.symm
  set Q : ∀ r : Fin m, Matrix (Fin 2) (Fin 2) F := fun r => (P_fam (t r) Y)⁻¹ * P_fam (t r) X
  rw [hcoeff_multi]
  simp only [symPowerMatrix, LinearMap.toMatrix_apply]
  have hrhs : ∀ r : Fin m,
      ((symBasis_basis (d r)).repr
        (((symGL (d r) (Q r)).restrict (fun _ hf => symGL_mapsTo_sym (d r) (Q r) hf))
          (symBasis_basis (d r) (j r)))) (i r) =
      (symGL (d r) (Q r) (symBasis (d r) (j r))) (symWitness (d r) (i r)) := by
    intro r
    rw [hcoeff_single r, symBasis_basis_apply]
    rfl
  change _ = ∏ r : Fin m, ((symBasis_basis (d r)).repr
        (((symGL (d r) (Q r)).restrict (fun _ hf => symGL_mapsTo_sym (d r) (Q r) hf))
          (symBasis_basis (d r) (j r)))) (i r)
  simp_rw [hrhs]
  change (multiGL d Q (multiSymBasis d j)) (multiWitness d i) =
    ∏ r : Fin m, symGL (d r) (Q r) (symBasis (d r) (j r)) (symWitness (d r) (i r))
  simp only [multiGL, LinearMap.coe_mk, AddHom.coe_mk, symGL, multiSymBasis, multiWitness]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (r : Fin m) (g : Fin (d r) → Fin 2) =>
    (∏ s : Fin (d r), Q r (symWitness (d r) (i r) s) (g s)) * symBasis (d r) (j r) g)).symm

/-! ### Triangularity of Single-Factor Symmetric Power and Multi-Factor Transitions -/

section Triangularity

variable {F : Type*} [Field F]

lemma symPowerMatrix_eq_symGL (d : ℕ) (P : Matrix (Fin 2) (Fin 2) F)
    (i j : Fin (d + 1)) :
    symPowerMatrix d P i j = (symGL d P (symBasis d j)) (symWitness d i) := by
  have hcoeff : ∀ v : SymSubspace d F,
      (symBasis_basis (F := F) d).repr v i = (v : FinTensor d F) (symWitness d i) := by
    intro v
    have hv := (symBasis_basis (F := F) d).sum_repr v
    have hval := congrArg (fun w : SymSubspace d F =>
        (w : FinTensor d F) (symWitness d i)) hv
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hval
    have hcoe : ∀ k : Fin (d + 1),
        ((symBasis_basis (F := F) d k : SymSubspace d F) : FinTensor d F)
          (symWitness d i) = if i = k then 1 else 0 := by
      intro k
      rw [symBasis_basis_apply]
      exact symBasis_symWitness d k i
    simp_rw [hcoe] at hval
    simpa [eq_comm] using hval.symm
  simp only [symPowerMatrix, LinearMap.toMatrix_apply]
  rw [hcoeff, symBasis_basis_apply]
  rfl

private lemma exists_witness_one_idx_zero {d : ℕ} {i j : Fin (d + 1)}
    (hij : j < i) (idx' : Fin d → Fin 2) (hones : onesCount idx' = j.val) :
    ∃ s0 : Fin d, symWitness d i s0 = 1 ∧ idx' s0 = 0 := by
  let S : Finset (Fin d) := Finset.univ.filter (fun s => symWitness d i s = 1)
  let T : Finset (Fin d) := Finset.univ.filter (fun s => idx' s = 1)
  have hS : S.card = i.val := by
    simpa [S, onesCount] using onesCount_symWitness d i
  have hT : T.card = j.val := by
    simpa [T, onesCount] using hones
  have hnot : ¬ S ⊆ T := by
    intro hsub
    have hle := Finset.card_le_card hsub
    have hlt : j.val < i.val := hij
    omega
  obtain ⟨s0, hs0S, hs0T⟩ := Finset.not_subset.mp hnot
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs0S
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hs0T
  exact ⟨s0, hs0S, fin_two_eq_zero_of_ne_one _ hs0T⟩

private lemma exists_witness_zero_idx_one {d : ℕ} {i j : Fin (d + 1)}
    (hij : i < j) (idx' : Fin d → Fin 2) (hones : onesCount idx' = j.val) :
    ∃ s0 : Fin d, symWitness d i s0 = 0 ∧ idx' s0 = 1 := by
  let S : Finset (Fin d) := Finset.univ.filter (fun s => symWitness d i s = 1)
  let T : Finset (Fin d) := Finset.univ.filter (fun s => idx' s = 1)
  have hS : S.card = i.val := by
    simpa [S, onesCount] using onesCount_symWitness d i
  have hT : T.card = j.val := by
    simpa [T, onesCount] using hones
  have hnot : ¬ T ⊆ S := by
    intro hsub
    have hle := Finset.card_le_card hsub
    have hlt : i.val < j.val := hij
    omega
  obtain ⟨s0, hs0T, hs0S⟩ := Finset.not_subset.mp hnot
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hs0T
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs0S
  exact ⟨s0, fin_two_eq_zero_of_ne_one _ hs0S, hs0T⟩

private lemma exists_mismatch_of_ne_witness {d : ℕ} (i : Fin (d + 1))
    (idx' : Fin d → Fin 2) (hones : onesCount idx' = i.val) (hne : idx' ≠ symWitness d i) :
    (∃ s0 : Fin d, symWitness d i s0 = 1 ∧ idx' s0 = 0) ∧
    (∃ s1 : Fin d, symWitness d i s1 = 0 ∧ idx' s1 = 1) := by
  let S : Finset (Fin d) := Finset.univ.filter (fun s => symWitness d i s = 1)
  let T : Finset (Fin d) := Finset.univ.filter (fun s => idx' s = 1)
  have hS : S.card = i.val := by
    simpa [S, onesCount] using onesCount_symWitness d i
  have hT : T.card = i.val := by
    simpa [T, onesCount] using hones
  have hST : S ≠ T := by
    intro heq
    apply hne
    ext s
    have hiff : idx' s = 1 ↔ symWitness d i s = 1 := by
      have hm : s ∈ T ↔ s ∈ S := by rw [heq]
      simpa [S, T] using hm
    by_cases h1 : symWitness d i s = 1
    · rw [h1, hiff.mpr h1]
    · have h0w := fin_two_eq_zero_of_ne_one _ h1
      have h0i := fin_two_eq_zero_of_ne_one _ (fun hi1 => h1 (hiff.mp hi1))
      rw [h0w, h0i]
  have hnot1 : ¬ S ⊆ T := fun hsub =>
    hST (Finset.eq_of_subset_of_card_le hsub (by rw [hS, hT]))
  have hnot2 : ¬ T ⊆ S := fun hsub =>
    hST (Finset.eq_of_subset_of_card_le hsub (by rw [hS, hT])).symm
  obtain ⟨s0, hs0S, hs0T⟩ := Finset.not_subset.mp hnot1
  obtain ⟨s1, hs1T, hs1S⟩ := Finset.not_subset.mp hnot2
  simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hs0S hs0T hs1T hs1S
  exact ⟨⟨s0, hs0S, fin_two_eq_zero_of_ne_one _ hs0T⟩,
         ⟨s1, fin_two_eq_zero_of_ne_one _ hs1S, hs1T⟩⟩

private lemma prod_symWitness_diag (d : ℕ) (P : Matrix (Fin 2) (Fin 2) F) (i : Fin (d + 1)) :
    (∏ s : Fin d, P (symWitness d i s) (symWitness d i s)) =
      P 0 0 ^ (d - i.val) * P 1 1 ^ i.val := by
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin d))
    (fun s => symWitness d i s = 1)
    (fun s => P (symWitness d i s) (symWitness d i s))).symm
  have h1 : (∏ s ∈ Finset.univ.filter (fun s : Fin d => symWitness d i s = 1),
      P (symWitness d i s) (symWitness d i s)) = P 1 1 ^ i.val := by
    calc
      (∏ s ∈ Finset.univ.filter (fun s : Fin d => symWitness d i s = 1),
          P (symWitness d i s) (symWitness d i s))
        = ∏ _s ∈ Finset.univ.filter (fun s : Fin d => symWitness d i s = 1), P 1 1 := by
          refine Finset.prod_congr rfl fun s hs => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          rw [hs]
      _ = P 1 1 ^ (Finset.univ.filter (fun s : Fin d => symWitness d i s = 1)).card :=
          Finset.prod_const _
      _ = P 1 1 ^ i.val := by
          have hc : (Finset.univ.filter (fun s : Fin d => symWitness d i s = 1)).card = i.val := by
            simpa [onesCount] using onesCount_symWitness d i
          rw [hc]
  have h0 : (∏ s ∈ Finset.univ.filter (fun s : Fin d => ¬ symWitness d i s = 1),
      P (symWitness d i s) (symWitness d i s)) = P 0 0 ^ (d - i.val) := by
    have hcard0 : (Finset.univ.filter (fun s : Fin d => ¬ symWitness d i s = 1)).card = d - i.val := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin d))) (p := fun s => symWitness d i s = 1)
      have hc : (Finset.univ.filter (fun s : Fin d => symWitness d i s = 1)).card = i.val := by
        simpa [onesCount] using onesCount_symWitness d i
      rw [Finset.card_univ, Fintype.card_fin, hc] at hsum
      omega
    calc
      (∏ s ∈ Finset.univ.filter (fun s : Fin d => ¬ symWitness d i s = 1),
          P (symWitness d i s) (symWitness d i s))
        = ∏ _s ∈ Finset.univ.filter (fun s : Fin d => ¬ symWitness d i s = 1), P 0 0 := by
          refine Finset.prod_congr rfl fun s hs => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          rw [fin_two_eq_zero_of_ne_one _ hs]
      _ = P 0 0 ^ (Finset.univ.filter (fun s : Fin d => ¬ symWitness d i s = 1)).card :=
          Finset.prod_const _
      _ = P 0 0 ^ (d - i.val) := by rw [hcard0]
  rw [hsplit, h1, h0, mul_comm]

theorem symPowerMatrix_upper_zero (d : ℕ) (P : Matrix (Fin 2) (Fin 2) F)
    (hP : P 1 0 = 0) {i j : Fin (d + 1)} (hij : j < i) :
    symPowerMatrix d P i j = 0 := by
  rw [symPowerMatrix_eq_symGL]
  simp only [symGL, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_eq_zero fun idx' _ => ?_
  by_cases hones : onesCount idx' = j.val
  · obtain ⟨s0, hw1, hi0⟩ := exists_witness_one_idx_zero hij idx' hones
    have hzero : ∏ s : Fin d, P (symWitness d i s) (idx' s) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s0) (by rw [hw1, hi0, hP])
    simp [hzero]
  · simp [symBasis, hones]

theorem symPowerMatrix_lower_zero (d : ℕ) (P : Matrix (Fin 2) (Fin 2) F)
    (hP : P 0 1 = 0) {i j : Fin (d + 1)} (hij : i < j) :
    symPowerMatrix d P i j = 0 := by
  rw [symPowerMatrix_eq_symGL]
  simp only [symGL, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_eq_zero fun idx' _ => ?_
  by_cases hones : onesCount idx' = j.val
  · obtain ⟨s0, hw0, hi1⟩ := exists_witness_zero_idx_one hij idx' hones
    have hzero : ∏ s : Fin d, P (symWitness d i s) (idx' s) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s0) (by rw [hw0, hi1, hP])
    simp [hzero]
  · simp [symBasis, hones]

theorem symPowerMatrix_diag_of_upper (d : ℕ) (P : Matrix (Fin 2) (Fin 2) F)
    (hP : P 1 0 = 0) (i : Fin (d + 1)) :
    symPowerMatrix d P i i = P 0 0 ^ (d - i.val) * P 1 1 ^ i.val := by
  rw [symPowerMatrix_eq_symGL]
  simp only [symGL, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single (symWitness d i)]
  · have hbas : symBasis (F := F) d i (symWitness d i) = 1 := by
      simpa using symBasis_symWitness (F := F) d i i
    rw [hbas, mul_one]
    exact prod_symWitness_diag d P i
  · intro idx' _ hne
    by_cases hones : onesCount idx' = i.val
    · obtain ⟨⟨s0, hw1, hi0⟩, _⟩ := exists_mismatch_of_ne_witness i idx' hones hne
      have hzero : ∏ s : Fin d, P (symWitness d i s) (idx' s) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s0) (by rw [hw1, hi0, hP])
      simp [hzero]
    · simp [symBasis, hones]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

theorem symPowerMatrix_diag_of_lower (d : ℕ) (P : Matrix (Fin 2) (Fin 2) F)
    (hP : P 0 1 = 0) (i : Fin (d + 1)) :
    symPowerMatrix d P i i = P 0 0 ^ (d - i.val) * P 1 1 ^ i.val := by
  rw [symPowerMatrix_eq_symGL]
  simp only [symGL, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single (symWitness d i)]
  · have hbas : symBasis (F := F) d i (symWitness d i) = 1 := by
      simpa using symBasis_symWitness (F := F) d i i
    rw [hbas, mul_one]
    exact prod_symWitness_diag d P i
  · intro idx' _ hne
    by_cases hones : onesCount idx' = i.val
    · obtain ⟨_, ⟨s1, hw0, hi1⟩⟩ := exists_mismatch_of_ne_witness i idx' hones hne
      have hzero : ∏ s : Fin d, P (symWitness d i s) (idx' s) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s1) (by rw [hw0, hi1, hP])
      simp [hzero]
    · simp [symBasis, hones]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

lemma kronecker_upper_zero_of_lex {m : ℕ} (d : Fin m → ℕ)
    (M : ∀ r : Fin m, Matrix (Fin (d r + 1)) (Fin (d r + 1)) F)
    (hUpper : ∀ r : Fin m, ∀ a b : Fin (d r + 1), b < a → M r a b = 0)
    {i j : ∀ r : Fin m, Fin (d r + 1)} (hlex : toLex j < toLex i) :
    (∏ r : Fin m, M r (i r) (j r)) = 0 := by
  rcases hlex with ⟨r0, _, hjr0⟩
  exact Finset.prod_eq_zero (Finset.mem_univ r0) (hUpper r0 (i r0) (j r0) hjr0)

lemma kronecker_lower_zero_of_lex {m : ℕ} (d : Fin m → ℕ)
    (M : ∀ r : Fin m, Matrix (Fin (d r + 1)) (Fin (d r + 1)) F)
    (hLower : ∀ r : Fin m, ∀ a b : Fin (d r + 1), a < b → M r a b = 0)
    {i j : ∀ r : Fin m, Fin (d r + 1)} (hlex : toLex i < toLex j) :
    (∏ r : Fin m, M r (i r) (j r)) = 0 := by
  rcases hlex with ⟨r0, _, hir0⟩
  exact Finset.prod_eq_zero (Finset.mem_univ r0) (hLower r0 (i r0) (j r0) hir0)

section MultiFactorTriangular

variable [CharZero F]

/-- Corollary (1a): `T_{ψ → A}` is lower triangular in lexicographic multi-index order. -/
theorem corollary_transition_lower_triangular_psi_A {m : ℕ} (d : Fin m → ℕ) (t : Fin m → F)
    (ht : ∀ r : Fin m, t r ≠ 0 ∧ t r ≠ -1)
    {i j : ∀ r : Fin m, Fin (d r + 1)} (hlex : toLex i < toLex j) :
    (familyEigenbasis d t ht .A).repr (familyEigenbasis d t ht .psi j) i = 0 := by
  rw [problem_11_3_kronecker_entries]
  refine kronecker_lower_zero_of_lex d _ (fun r a b hab => ?_) hlex
  exact symPowerMatrix_lower_zero (d r) _ (trans_A_psi_zero_01 (t r)) hab

/-- Corollary (1a) diagonal entries: explicit nonzero diagonal of `T_{ψ → A}`. -/
theorem corollary_transition_diag_psi_A {m : ℕ} (d : Fin m → ℕ) (t : Fin m → F)
    (ht : ∀ r : Fin m, t r ≠ 0 ∧ t r ≠ -1)
    (j : ∀ r : Fin m, Fin (d r + 1)) :
    (familyEigenbasis d t ht .A).repr (familyEigenbasis d t ht .psi j) j =
      ∏ r : Fin m, ((t r + 1) / 2) ^ (d r - (j r).val) * (-1 : F) ^ (j r).val := by
  rw [problem_11_3_kronecker_entries]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [P_fam]
  rw [symPowerMatrix_diag_of_lower (d r) _ (trans_A_psi_zero_01 (t r)) (j r)]
  rw [trans_A_psi_00, trans_A_psi_11]

/-- Corollary (1b): `T_{\tilde{ψ} → B}` is lower triangular in lexicographic multi-index order. -/
theorem corollary_transition_lower_triangular_tpsi_B {m : ℕ} (d : Fin m → ℕ) (t : Fin m → F)
    (ht : ∀ r : Fin m, t r ≠ 0 ∧ t r ≠ -1)
    {i j : ∀ r : Fin m, Fin (d r + 1)} (hlex : toLex i < toLex j) :
    (familyEigenbasis d t ht .B).repr (familyEigenbasis d t ht .tpsi j) i = 0 := by
  rw [problem_11_3_kronecker_entries]
  refine kronecker_lower_zero_of_lex d _ (fun r a b hab => ?_) hlex
  exact symPowerMatrix_lower_zero (d r) _ (trans_B_tpsi_zero_01 (t r) (ht r).1) hab

/-- Corollary (1b) diagonal entries: explicit nonzero diagonal of `T_{\tilde{ψ} → B}`. -/
theorem corollary_transition_diag_tpsi_B {m : ℕ} (d : Fin m → ℕ) (t : Fin m → F)
    (ht : ∀ r : Fin m, t r ≠ 0 ∧ t r ≠ -1)
    (j : ∀ r : Fin m, Fin (d r + 1)) :
    (familyEigenbasis d t ht .B).repr (familyEigenbasis d t ht .tpsi j) j =
      ∏ r : Fin m, ((t r + 1) / (2 * t r)) ^ (d r - (j r).val) * (-1 : F) ^ (j r).val := by
  rw [problem_11_3_kronecker_entries]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [P_fam]
  rw [symPowerMatrix_diag_of_lower (d r) _ (trans_B_tpsi_zero_01 (t r) (ht r).1) (j r)]
  rw [trans_B_tpsi_00 (t r) (ht r).1, trans_B_tpsi_11 (t r) (ht r).1]

/-- Corollary (2a): `T_{\tilde{ψ} → A}` is upper triangular in lexicographic multi-index order. -/
theorem corollary_transition_upper_triangular_tpsi_A {m : ℕ} (d : Fin m → ℕ) (t : Fin m → F)
    (ht : ∀ r : Fin m, t r ≠ 0 ∧ t r ≠ -1)
    {i j : ∀ r : Fin m, Fin (d r + 1)} (hlex : toLex j < toLex i) :
    (familyEigenbasis d t ht .A).repr (familyEigenbasis d t ht .tpsi j) i = 0 := by
  rw [problem_11_3_kronecker_entries]
  refine kronecker_upper_zero_of_lex d _ (fun r a b hab => ?_) hlex
  exact symPowerMatrix_upper_zero (d r) _ (trans_A_tpsi_zero_10 (t r)) hab

/-- Corollary (2a) diagonal entries: explicit nonzero diagonal of `T_{\tilde{ψ} → A}`. -/
theorem corollary_transition_diag_tpsi_A {m : ℕ} (d : Fin m → ℕ) (t : Fin m → F)
    (ht : ∀ r : Fin m, t r ≠ 0 ∧ t r ≠ -1)
    (j : ∀ r : Fin m, Fin (d r + 1)) :
    (familyEigenbasis d t ht .A).repr (familyEigenbasis d t ht .tpsi j) j =
      ∏ r : Fin m, (-(t r + 1) / 2) ^ (j r).val := by
  rw [problem_11_3_kronecker_entries]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [P_fam]
  rw [symPowerMatrix_diag_of_upper (d r) _ (trans_A_tpsi_zero_10 (t r)) (j r)]
  rw [trans_A_tpsi_00, trans_A_tpsi_11, one_pow, one_mul]

/-- Corollary (2b): `T_{ψ → B}` is upper triangular in lexicographic multi-index order. -/
theorem corollary_transition_upper_triangular_psi_B {m : ℕ} (d : Fin m → ℕ) (t : Fin m → F)
    (ht : ∀ r : Fin m, t r ≠ 0 ∧ t r ≠ -1)
    {i j : ∀ r : Fin m, Fin (d r + 1)} (hlex : toLex j < toLex i) :
    (familyEigenbasis d t ht .B).repr (familyEigenbasis d t ht .psi j) i = 0 := by
  rw [problem_11_3_kronecker_entries]
  refine kronecker_upper_zero_of_lex d _ (fun r a b hab => ?_) hlex
  exact symPowerMatrix_upper_zero (d r) _ (trans_B_psi_zero_10 (t r) (ht r).1) hab

/-- Corollary (2b) diagonal entries: explicit nonzero diagonal of `T_{ψ → B}`. -/
theorem corollary_transition_diag_psi_B {m : ℕ} (d : Fin m → ℕ) (t : Fin m → F)
    (ht : ∀ r : Fin m, t r ≠ 0 ∧ t r ≠ -1)
    (j : ∀ r : Fin m, Fin (d r + 1)) :
    (familyEigenbasis d t ht .B).repr (familyEigenbasis d t ht .psi j) j =
      ∏ r : Fin m, (-(t r + 1) / (2 * t r)) ^ (j r).val := by
  rw [problem_11_3_kronecker_entries]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [P_fam]
  rw [symPowerMatrix_diag_of_upper (d r) _ (trans_B_psi_zero_10 (t r) (ht r).1) (j r)]
  rw [trans_B_psi_00 (t r) (ht r).1, trans_B_psi_11 (t r) (ht r).1, one_pow, one_mul]

end MultiFactorTriangular

end Triangularity

end MultiFactor

end OnsagerEigenbases
