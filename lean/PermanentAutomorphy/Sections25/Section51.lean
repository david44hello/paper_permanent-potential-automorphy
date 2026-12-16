-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PermanentAutomorphy.Core
import Mathlib.Tactic

public section

/-!
# Unconditional Core Engine (§5.1, Eq. (5.1))

Complete proof of `thm_5_1_symplectic_persistence_transvections_perfect`:
1. Every symplectic transvection `sympTransvection v a` lies in `Matrix.symplecticGroup (Fin m) k`.
2. Symplectic transvections generate `spInGL m k` (elementary basis-pair induction).
3. `spInGL m k` persists in `conjProdSubgroup G (sympInvolution m k)` (`char k ≠ 2`).
4. `spInGL m k` is perfect (`|k| > 3`).
5. The natural `k`-module `Fin m ⊕ Fin m → k` is irreducible under `spInGL m k`.
-/

namespace PermanentAutomorphy

open scoped BigOperators Matrix commutatorElement

/-! ### Symplectic Form and Transvection Calculus -/

private lemma J_mulVec_inl {m : ℕ} {k : Type*} [CommRing k]
    (x : Fin m ⊕ Fin m → k) (i : Fin m) :
    ((Matrix.J (Fin m) k).mulVec x) (Sum.inl i) = -x (Sum.inr i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply]

private lemma J_mulVec_inr {m : ℕ} {k : Type*} [CommRing k]
    (x : Fin m ⊕ Fin m → k) (i : Fin m) :
    ((Matrix.J (Fin m) k).mulVec x) (Sum.inr i) = x (Sum.inl i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply]

private lemma sympForm_eq {m : ℕ} {k : Type*} [CommRing k]
    (x y : Fin m ⊕ Fin m → k) :
    sympForm x y = ∑ i : Fin m, (x (Sum.inr i) * y (Sum.inl i) - x (Sum.inl i) * y (Sum.inr i)) := by
  unfold sympForm
  rw [dotProduct, Fintype.sum_sum_type]
  simp_rw [J_mulVec_inl, J_mulVec_inr, mul_neg, sub_eq_add_neg, Finset.sum_add_distrib]
  rw [add_comm]

private lemma sympForm_self {m : ℕ} {k : Type*} [CommRing k]
    (x : Fin m ⊕ Fin m → k) : sympForm x x = 0 := by
  rw [sympForm_eq]
  apply Finset.sum_eq_zero
  intro i _
  ring

private lemma sympForm_skew {m : ℕ} {k : Type*} [CommRing k]
    (x y : Fin m ⊕ Fin m → k) : sympForm x y = -sympForm y x := by
  rw [sympForm_eq, sympForm_eq, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma sympForm_add_left {m : ℕ} {k : Type*} [CommRing k]
    (x₁ x₂ y : Fin m ⊕ Fin m → k) : sympForm (x₁ + x₂) y = sympForm x₁ y + sympForm x₂ y := by
  unfold sympForm
  rw [add_dotProduct]

private lemma sympForm_add_right {m : ℕ} {k : Type*} [CommRing k]
    (x y₁ y₂ : Fin m ⊕ Fin m → k) : sympForm x (y₁ + y₂) = sympForm x y₁ + sympForm x y₂ := by
  unfold sympForm
  rw [Matrix.mulVec_add, dotProduct_add]

private lemma sympForm_sub_left {m : ℕ} {k : Type*} [CommRing k]
    (x₁ x₂ y : Fin m ⊕ Fin m → k) : sympForm (x₁ - x₂) y = sympForm x₁ y - sympForm x₂ y := by
  unfold sympForm
  rw [sub_dotProduct]

private lemma sympForm_sub_right {m : ℕ} {k : Type*} [CommRing k]
    (x y₁ y₂ : Fin m ⊕ Fin m → k) : sympForm x (y₁ - y₂) = sympForm x y₁ - sympForm x y₂ := by
  unfold sympForm
  rw [Matrix.mulVec_sub, dotProduct_sub]

private lemma sympForm_smul_left {m : ℕ} {k : Type*} [CommRing k]
    (c : k) (x y : Fin m ⊕ Fin m → k) : sympForm (c • x) y = c * sympForm x y := by
  unfold sympForm
  rw [smul_dotProduct, smul_eq_mul]

private lemma sympForm_smul_right {m : ℕ} {k : Type*} [CommRing k]
    (c : k) (x y : Fin m ⊕ Fin m → k) : sympForm x (c • y) = c * sympForm x y := by
  unfold sympForm
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma sympForm_zero_left {m : ℕ} {k : Type*} [CommRing k]
    (y : Fin m ⊕ Fin m → k) : sympForm 0 y = 0 := by
  unfold sympForm
  rw [zero_dotProduct]

private lemma sympForm_zero_right {m : ℕ} {k : Type*} [CommRing k]
    (x : Fin m ⊕ Fin m → k) : sympForm x 0 = 0 := by
  unfold sympForm
  rw [Matrix.mulVec_zero, dotProduct_zero]

private lemma sympForm_pres_iff {m : ℕ} {k : Type*} [CommRing k]
    (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) k) :
    A ∈ Matrix.symplecticGroup (Fin m) k ↔
      ∀ x y : Fin m ⊕ Fin m → k, sympForm (A.mulVec x) (A.mulVec y) = sympForm x y := by
  rw [SymplecticGroup.mem_iff']
  constructor
  · intro hA x y
    unfold sympForm
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, hA, ← Matrix.dotProduct_mulVec]
  · intro h
    ext i j
    have hij := h (Pi.single i 1) (Pi.single j 1)
    unfold sympForm at hij
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec] at hij
    simpa [Matrix.mulVec_single, dotProduct_single] using hij

private lemma sympTransvection_mulVec {m : ℕ} {k : Type*} [CommRing k]
    (v : Fin m ⊕ Fin m → k) (a : k) (x : Fin m ⊕ Fin m → k) :
    (sympTransvection v a).mulVec x = x + (a * sympForm x v) • v := by
  unfold sympTransvection
  rw [Matrix.add_mulVec, Matrix.one_mulVec]
  ext i
  unfold sympForm
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, dotProduct]
  congr 1
  simp only [Matrix.of_apply]
  calc ∑ j, a * v i * ((Matrix.J (Fin m) k).mulVec v) j * x j
      = ∑ j, (a * v i) * (x j * ((Matrix.J (Fin m) k).mulVec v) j) := by
        apply Finset.sum_congr rfl; intro j _; ring
    _ = (a * v i) * ∑ j, x j * ((Matrix.J (Fin m) k).mulVec v) j := by
        rw [Finset.mul_sum]
    _ = a * (∑ j, x j * ((Matrix.J (Fin m) k).mulVec v) j) * v i := by ring

private lemma sympTransvection_mem_sp {m : ℕ} {k : Type*} [CommRing k]
    (v : Fin m ⊕ Fin m → k) (a : k) :
    sympTransvection v a ∈ Matrix.symplecticGroup (Fin m) k := by
  rw [sympForm_pres_iff]
  intro x y
  rw [sympTransvection_mulVec, sympTransvection_mulVec, sympForm_add_left,
    sympForm_add_right, sympForm_add_right, sympForm_smul_left, sympForm_smul_left,
    sympForm_smul_right, sympForm_smul_right, sympForm_self, mul_zero, mul_zero, add_zero]
  rw [sympForm_skew v y]
  ring

private lemma sympTransvection_mul {m : ℕ} {k : Type*} [CommRing k]
    (v : Fin m ⊕ Fin m → k) (a b : k) :
    sympTransvection v a * sympTransvection v b = sympTransvection v (a + b) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, sympTransvection_mulVec, sympTransvection_mulVec,
    sympTransvection_mulVec, sympForm_add_left, sympForm_smul_left, sympForm_self,
    mul_zero, add_zero, add_assoc, ← add_smul]
  congr 2
  ring

private lemma sympTransvection_zero {m : ℕ} {k : Type*} [CommRing k]
    (v : Fin m ⊕ Fin m → k) : sympTransvection v 0 = 1 := by
  ext i j
  simp [sympTransvection]

private def sympTransGL {m : ℕ} {k : Type*} [Field k]
    (v : Fin m ⊕ Fin m → k) (a : k) : Matrix.GeneralLinearGroup (Fin m ⊕ Fin m) k where
  val := sympTransvection v a
  inv := sympTransvection v (-a)
  val_inv := by rw [sympTransvection_mul, add_neg_cancel, sympTransvection_zero]
  inv_val := by rw [sympTransvection_mul, neg_add_cancel, sympTransvection_zero]

private lemma sympTransGL_mul {m : ℕ} {k : Type*} [Field k]
    (v : Fin m ⊕ Fin m → k) (a b : k) :
    sympTransGL v a * sympTransGL v b = sympTransGL v (a + b) := by
  apply Units.ext
  exact sympTransvection_mul v a b

private lemma sympTransGL_smul {m : ℕ} {k : Type*} [Field k]
    (c : k) (v : Fin m ⊕ Fin m → k) (a : k) :
    sympTransGL (c • v) a = sympTransGL v (c ^ 2 * a) := by
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  change (sympTransvection (c • v) a).mulVec (Pi.single j 1) =
    (sympTransvection v (c ^ 2 * a)).mulVec (Pi.single j 1)
  rw [sympTransvection_mulVec, sympTransvection_mulVec, sympForm_smul_right, smul_smul]
  congr 2
  ring

private lemma conj_sympTransGL {m : ℕ} {k : Type*} [Field k]
    {A : Matrix.GeneralLinearGroup (Fin m ⊕ Fin m) k} (hA : A ∈ spInGL m k)
    (v : Fin m ⊕ Fin m → k) (a : k) :
    A * sympTransGL v a * A⁻¹ = sympTransGL (A.val.mulVec v) a := by
  have hpres := (sympForm_pres_iff A.val).mp hA
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  change (A.val * sympTransvection v a * (A⁻¹).val).mulVec (Pi.single j 1) =
    (sympTransvection (A.val.mulVec v) a).mulVec (Pi.single j 1)
  have hAAinv : A.val * (A⁻¹).val = 1 := A.val_inv
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    sympTransvection_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec, sympTransvection_mulVec]
  have hform : sympForm ((A⁻¹).val.mulVec (Pi.single j 1)) v =
      sympForm (Pi.single j 1) (A.val.mulVec v) := by
    rw [← hpres ((A⁻¹).val.mulVec (Pi.single j 1)) v, Matrix.mulVec_mulVec, hAAinv,
      Matrix.one_mulVec]
  rw [hform]

/-! ### Transvection Generation of `Sp_{2m}(k)` -/

private abbrev TSub (m : ℕ) (k : Type*) [Field k] :
    Subgroup (Matrix.GeneralLinearGroup (Fin m ⊕ Fin m) k) :=
  Subgroup.closure
    { T : Matrix.GeneralLinearGroup (Fin m ⊕ Fin m) k |
        ∃ (v : Fin m ⊕ Fin m → k) (a : k),
          (T : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) k) = sympTransvection v a }

private lemma sympTransGL_mem_TSub {m : ℕ} {k : Type*} [Field k]
    (v : Fin m ⊕ Fin m → k) (a : k) : sympTransGL v a ∈ TSub m k :=
  Subgroup.subset_closure ⟨v, a, rfl⟩

private lemma exists_trans_move {m : ℕ} {k : Type*} [Field k] [Fintype k]
    (r : ℕ) (x y : Fin m ⊕ Fin m → k) (hx : x ≠ 0) (hy : y ≠ 0)
    (hx_orth : ∀ i : Fin m, (i : ℕ) < r → x (Sum.inl i) = 0 ∧ x (Sum.inr i) = 0)
    (hy_orth : ∀ i : Fin m, (i : ℕ) < r → y (Sum.inl i) = 0 ∧ y (Sum.inr i) = 0) :
    ∃ t ∈ TSub m k,
      t.val.mulVec x = y ∧
      (∀ i : Fin m, (i : ℕ) < r →
        t.val.mulVec (Pi.single (Sum.inl i) 1) = Pi.single (Sum.inl i) 1 ∧
        t.val.mulVec (Pi.single (Sum.inr i) 1) = Pi.single (Sum.inr i) 1) := by
  have hsingle_orth : ∀ (v : Fin m ⊕ Fin m → k) (a : k),
      (∀ i : Fin m, (i : ℕ) < r → v (Sum.inl i) = 0 ∧ v (Sum.inr i) = 0) →
      ∀ i : Fin m, (i : ℕ) < r →
        (sympTransGL v a).val.mulVec (Pi.single (Sum.inl i) 1) = Pi.single (Sum.inl i) 1 ∧
        (sympTransGL v a).val.mulVec (Pi.single (Sum.inr i) 1) = Pi.single (Sum.inr i) 1 := by
    intro v a hv i hi
    have hvi := hv i hi
    constructor
    · change (sympTransvection v a).mulVec _ = _
      rw [sympTransvection_mulVec, sympForm_eq]
      have h0 : ∑ j : Fin m, ((Pi.single (Sum.inl i) (1 : k) : Fin m ⊕ Fin m → k) (Sum.inr j) *
          v (Sum.inl j) - (Pi.single (Sum.inl i) (1 : k) : Fin m ⊕ Fin m → k) (Sum.inl j) *
          v (Sum.inr j)) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        by_cases hji : j = i
        · subst hji; simp [hvi.2]
        · simp [Pi.single_eq_of_ne (by simp [hji] : Sum.inl j ≠ Sum.inl i)]
      rw [h0, mul_zero, zero_smul, add_zero]
    · change (sympTransvection v a).mulVec _ = _
      rw [sympTransvection_mulVec, sympForm_eq]
      have h0 : ∑ j : Fin m, ((Pi.single (Sum.inr i) (1 : k) : Fin m ⊕ Fin m → k) (Sum.inr j) *
          v (Sum.inl j) - (Pi.single (Sum.inr i) (1 : k) : Fin m ⊕ Fin m → k) (Sum.inl j) *
          v (Sum.inr j)) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        by_cases hji : j = i
        · subst hji; simp [hvi.1]
        · simp [Pi.single_eq_of_ne (by simp [hji] : Sum.inr j ≠ Sum.inr i)]
      rw [h0, mul_zero, zero_smul, add_zero]
  by_cases hxy : sympForm x y ≠ 0
  · let t := sympTransGL (y - x) (sympForm x y)⁻¹
    refine ⟨t, sympTransGL_mem_TSub _ _, ?_, hsingle_orth (y - x) _ (fun i hi => by
      simp [(hy_orth i hi).1, (hx_orth i hi).1, (hy_orth i hi).2, (hx_orth i hi).2])⟩
    change (sympTransvection (y - x) (sympForm x y)⁻¹).mulVec x = y
    rw [sympTransvection_mulVec, sympForm_sub_right, sympForm_self, sub_zero,
      inv_mul_cancel₀ hxy, one_smul, add_sub_cancel]
  · push Not at hxy
    -- Find `z` supported on coordinates `≥ r` with `ω(x, z) ≠ 0` and `ω(z, y) ≠ 0`.
    have hex_u : ∀ w : Fin m ⊕ Fin m → k, w ≠ 0 →
        (∀ i : Fin m, (i : ℕ) < r → w (Sum.inl i) = 0 ∧ w (Sum.inr i) = 0) →
        ∃ u : Fin m ⊕ Fin m → k,
          sympForm w u ≠ 0 ∧
          (∀ i : Fin m, (i : ℕ) < r → u (Sum.inl i) = 0 ∧ u (Sum.inr i) = 0) := by
      intro w hw hw_orth
      have hex_idx : ∃ idx : Fin m ⊕ Fin m, w idx ≠ 0 := by
        by_contra hall; push Not at hall; exact hw (funext hall)
      rcases hex_idx with ⟨idx, hidx⟩
      rcases idx with i | i
      · have hir : ¬ ((i : ℕ) < r) := fun h => hidx (hw_orth i h).1
        refine ⟨Pi.single (Sum.inr i) 1, ?_, fun j hj => by
          have hji : j ≠ i := fun h => hir (h ▸ hj)
          simp [Pi.single_eq_of_ne (by simp [hji] : Sum.inr j ≠ Sum.inr i)]⟩
        rw [sympForm_eq]
        rw [Finset.sum_eq_single i]
        · simpa using neg_ne_zero.mpr hidx
        · intro j _ hji
          simp [Pi.single_eq_of_ne (by simp [hji] : Sum.inr j ≠ Sum.inr i)]
        · intro h; exact absurd (Finset.mem_univ i) h
      · have hir : ¬ ((i : ℕ) < r) := fun h => hidx (hw_orth i h).2
        refine ⟨Pi.single (Sum.inl i) 1, ?_, fun j hj => by
          have hji : j ≠ i := fun h => hir (h ▸ hj)
          simp [Pi.single_eq_of_ne (by simp [hji] : Sum.inl j ≠ Sum.inl i)]⟩
        rw [sympForm_eq]
        rw [Finset.sum_eq_single i]
        · simpa using hidx
        · intro j _ hji
          simp [Pi.single_eq_of_ne (by simp [hji] : Sum.inl j ≠ Sum.inl i)]
        · intro h; exact absurd (Finset.mem_univ i) h
    rcases hex_u x hx hx_orth with ⟨u₁, hxu₁, hu₁_orth⟩
    rcases hex_u y hy hy_orth with ⟨u₂, hyu₂, hu₂_orth⟩
    have hex_z : ∃ z : Fin m ⊕ Fin m → k,
        sympForm x z ≠ 0 ∧ sympForm z y ≠ 0 ∧
        (∀ i : Fin m, (i : ℕ) < r → z (Sum.inl i) = 0 ∧ z (Sum.inr i) = 0) := by
      by_cases h1 : sympForm u₁ y ≠ 0
      · exact ⟨u₁, hxu₁, h1, hu₁_orth⟩
      · push Not at h1
        by_cases h2 : sympForm x u₂ ≠ 0
        · refine ⟨u₂, h2, ?_, hu₂_orth⟩
          rw [sympForm_skew]
          exact neg_ne_zero.mpr hyu₂
        · push Not at h2
          refine ⟨u₁ + u₂, ?_, ?_, fun i hi => by
            simp [(hu₁_orth i hi).1, (hu₂_orth i hi).1, (hu₁_orth i hi).2, (hu₂_orth i hi).2]⟩
          · rw [sympForm_add_right, h2, add_zero]; exact hxu₁
          · rw [sympForm_add_left, h1, zero_add, sympForm_skew]; exact neg_ne_zero.mpr hyu₂
    rcases hex_z with ⟨z, hxz, hzy, hz_orth⟩
    let t₁ := sympTransGL (z - x) (sympForm x z)⁻¹
    let t₂ := sympTransGL (y - z) (sympForm z y)⁻¹
    refine ⟨t₂ * t₁, (TSub m k).mul_mem (sympTransGL_mem_TSub _ _) (sympTransGL_mem_TSub _ _),
      ?_, ?_⟩
    · change (t₂.val * t₁.val).mulVec x = y
      rw [← Matrix.mulVec_mulVec]
      have ht₁ : t₁.val.mulVec x = z := by
        change (sympTransvection (z - x) (sympForm x z)⁻¹).mulVec x = z
        rw [sympTransvection_mulVec, sympForm_sub_right, sympForm_self, sub_zero,
          inv_mul_cancel₀ hxz, one_smul, add_sub_cancel]
      rw [ht₁]
      change (sympTransvection (y - z) (sympForm z y)⁻¹).mulVec z = y
      rw [sympTransvection_mulVec, sympForm_sub_right, sympForm_self, sub_zero,
        inv_mul_cancel₀ hzy, one_smul, add_sub_cancel]
    · intro i hi
      have h1 := hsingle_orth (z - x) (sympForm x z)⁻¹ (fun j hj => by
        simp [(hz_orth j hj).1, (hx_orth j hj).1, (hz_orth j hj).2, (hx_orth j hj).2]) i hi
      have h2 := hsingle_orth (y - z) (sympForm z y)⁻¹ (fun j hj => by
        simp [(hy_orth j hj).1, (hz_orth j hj).1, (hy_orth j hj).2, (hz_orth j hj).2]) i hi
      constructor
      · change (t₂.val * t₁.val).mulVec _ = _
        rw [← Matrix.mulVec_mulVec, h1.1, h2.1]
      · change (t₂.val * t₁.val).mulVec _ = _
        rw [← Matrix.mulVec_mulVec, h1.2, h2.2]

private lemma spInGL_le_TSub {m : ℕ} {k : Type*} [Field k] [Fintype k] :
    spInGL m k ≤ TSub m k := by
  intro A hA
  have hstep : ∀ r : ℕ, r ≤ m →
      ∃ t ∈ TSub m k,
        ∀ i : Fin m, (i : ℕ) < r →
          (t * A).val.mulVec (Pi.single (Sum.inl i) 1) = Pi.single (Sum.inl i) 1 ∧
          (t * A).val.mulVec (Pi.single (Sum.inr i) 1) = Pi.single (Sum.inr i) 1 := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨1, (TSub m k).one_mem, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ r ih =>
      intro hrm
      rcases ih (Nat.le_of_succ_le hrm) with ⟨t₀, ht₀, hfix₀⟩
      let B := t₀ * A
      have hBsp : B ∈ spInGL m k := (spInGL m k).mul_mem
        (by
          have hTle : TSub m k ≤ spInGL m k := by
            rw [Subgroup.closure_le]
            rintro T ⟨v, a, hT⟩
            change T.val ∈ Matrix.symplecticGroup (Fin m) k
            rw [hT]
            exact sympTransvection_mem_sp v a
          exact hTle ht₀) hA
      have hBpres := (sympForm_pres_iff B.val).mp hBsp
      let idx : Fin m := ⟨r, hrm⟩
      let e_r : Fin m ⊕ Fin m → k := Pi.single (Sum.inl idx) 1
      let f_r : Fin m ⊕ Fin m → k := Pi.single (Sum.inr idx) 1
      let x := B.val.mulVec e_r
      have hxe_ne : x ≠ 0 := by
        intro h0
        have h1 := congrArg (Matrix.mulVec (B⁻¹).val) h0
        have hBB : (B⁻¹).val * B.val = 1 := B.inv_val
        rw [Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        have h2 := congrArg (fun g : Fin m ⊕ Fin m → k => g (Sum.inl idx)) h1
        simp [e_r] at h2
      have he_ne : e_r ≠ 0 := by
        intro h0
        have h2 := congrArg (fun g : Fin m ⊕ Fin m → k => g (Sum.inl idx)) h0
        simp [e_r] at h2
      have h_orth_of_fix : ∀ (w : Fin m ⊕ Fin m → k) (M : Matrix.GeneralLinearGroup (Fin m ⊕ Fin m) k),
          M ∈ spInGL m k →
          (∀ i : Fin m, (i : ℕ) < r →
            M.val.mulVec (Pi.single (Sum.inl i) 1) = Pi.single (Sum.inl i) 1 ∧
            M.val.mulVec (Pi.single (Sum.inr i) 1) = Pi.single (Sum.inr i) 1) →
          (∀ i : Fin m, (i : ℕ) < r → w (Sum.inl i) = 0 ∧ w (Sum.inr i) = 0) →
          ∀ i : Fin m, (i : ℕ) < r →
            (M.val.mulVec w) (Sum.inl i) = 0 ∧ (M.val.mulVec w) (Sum.inr i) = 0 := by
        intro w M hMsp hMfix hw_orth i hi
        have hMpres := (sympForm_pres_iff M.val).mp hMsp
        have hform_inl : ∀ u : Fin m ⊕ Fin m → k, sympForm (Pi.single (Sum.inl i) 1) u = -u (Sum.inr i) := by
          intro u; rw [sympForm_eq]; rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne (by simp [hji] : Sum.inl j ≠ Sum.inl i)]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hform_inr : ∀ u : Fin m ⊕ Fin m → k, sympForm (Pi.single (Sum.inr i) 1) u = u (Sum.inl i) := by
          intro u; rw [sympForm_eq]; rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne (by simp [hji] : Sum.inr j ≠ Sum.inr i)]
          · intro h; exact absurd (Finset.mem_univ i) h
        constructor
        · have h1 : (M.val.mulVec w) (Sum.inl i) = sympForm (Pi.single (Sum.inr i) 1) (M.val.mulVec w) :=
            (hform_inr _).symm
          rw [← (hMfix i hi).2, hMpres, hform_inr, (hw_orth i hi).1] at h1
          exact h1
        · have h1 : -(M.val.mulVec w) (Sum.inr i) = sympForm (Pi.single (Sum.inl i) 1) (M.val.mulVec w) :=
            (hform_inl _).symm
          rw [← (hMfix i hi).1, hMpres, hform_inl, (hw_orth i hi).2, neg_zero] at h1
          exact neg_eq_zero.mp h1
      have he_orth : ∀ i : Fin m, (i : ℕ) < r → e_r (Sum.inl i) = 0 ∧ e_r (Sum.inr i) = 0 := by
        intro i hi
        have hne : i ≠ idx := fun h => by subst h; exact Nat.lt_irrefl r hi
        simp [e_r, Pi.single_eq_of_ne (by simp [hne] : Sum.inl i ≠ Sum.inl idx)]
      have hf_orth : ∀ i : Fin m, (i : ℕ) < r → f_r (Sum.inl i) = 0 ∧ f_r (Sum.inr i) = 0 := by
        intro i hi
        have hne : i ≠ idx := fun h => by subst h; exact Nat.lt_irrefl r hi
        simp [f_r, Pi.single_eq_of_ne (by simp [hne] : Sum.inr i ≠ Sum.inr idx)]
      have hx_orth := h_orth_of_fix e_r B hBsp hfix₀ he_orth
      rcases exists_trans_move r x e_r hxe_ne he_ne hx_orth he_orth with ⟨t₁, ht₁, ht₁x, ht₁fix⟩
      let C := t₁ * B
      have hC_e : C.val.mulVec e_r = e_r := by
        change (t₁.val * B.val).mulVec e_r = e_r
        rw [← Matrix.mulVec_mulVec]; exact ht₁x
      have hC_fix : ∀ i : Fin m, (i : ℕ) < r →
          C.val.mulVec (Pi.single (Sum.inl i) 1) = Pi.single (Sum.inl i) 1 ∧
          C.val.mulVec (Pi.single (Sum.inr i) 1) = Pi.single (Sum.inr i) 1 := by
        intro i hi
        constructor
        · change (t₁.val * B.val).mulVec _ = _
          rw [← Matrix.mulVec_mulVec, (hfix₀ i hi).1, (ht₁fix i hi).1]
        · change (t₁.val * B.val).mulVec _ = _
          rw [← Matrix.mulVec_mulVec, (hfix₀ i hi).2, (ht₁fix i hi).2]
      have hTle : TSub m k ≤ spInGL m k := by
        rw [Subgroup.closure_le]
        rintro T ⟨v, a, hT⟩
        change T.val ∈ Matrix.symplecticGroup (Fin m) k
        rw [hT]; exact sympTransvection_mem_sp v a
      have hCsp : C ∈ spInGL m k := (spInGL m k).mul_mem (hTle ht₁) hBsp
      have hCpres := (sympForm_pres_iff C.val).mp hCsp
      let y := C.val.mulVec f_r
      have hy_orth := h_orth_of_fix f_r C hCsp hC_fix hf_orth
      have hef_form : sympForm e_r f_r = -1 := by
        rw [sympForm_eq, Finset.sum_eq_single idx]
        · simp [e_r, f_r]
        · intro j _ hji; simp [e_r, f_r, Pi.single_eq_of_ne (by simp [hji] : Sum.inl j ≠ Sum.inl idx)]
        · intro h; exact absurd (Finset.mem_univ idx) h
      have hey_form : sympForm e_r y = -1 := by
        rw [← hC_e, hCpres, hef_form]
      -- Now fix partner `y ↦ f_r` while keeping `e_r` and all `i < r` fixed!
      have hex_t2 : ∃ t₂ ∈ TSub m k,
          t₂.val.mulVec y = f_r ∧ t₂.val.mulVec e_r = e_r ∧
          (∀ i : Fin m, (i : ℕ) < r →
            t₂.val.mulVec (Pi.single (Sum.inl i) 1) = Pi.single (Sum.inl i) 1 ∧
            t₂.val.mulVec (Pi.single (Sum.inr i) 1) = Pi.single (Sum.inr i) 1) := by
        have hfix_of_orth : ∀ (v : Fin m ⊕ Fin m → k) (a : k),
            sympForm e_r v = 0 →
            (∀ i : Fin m, (i : ℕ) < r → v (Sum.inl i) = 0 ∧ v (Sum.inr i) = 0) →
            (sympTransGL v a).val.mulVec e_r = e_r ∧
            (∀ i : Fin m, (i : ℕ) < r →
              (sympTransGL v a).val.mulVec (Pi.single (Sum.inl i) 1) = Pi.single (Sum.inl i) 1 ∧
              (sympTransGL v a).val.mulVec (Pi.single (Sum.inr i) 1) = Pi.single (Sum.inr i) 1) := by
          intro v a hve hv_orth
          refine ⟨?_, fun i hi => ?_⟩
          · change (sympTransvection v a).mulVec e_r = e_r
            rw [sympTransvection_mulVec, hve, mul_zero, zero_smul, add_zero]
          · have hvi := hv_orth i hi
            constructor
            · change (sympTransvection v a).mulVec _ = _
              rw [sympTransvection_mulVec, sympForm_eq]
              have h0 : ∑ j : Fin m, ((Pi.single (Sum.inl i) (1 : k) : Fin m ⊕ Fin m → k) (Sum.inr j) *
                  v (Sum.inl j) - (Pi.single (Sum.inl i) (1 : k) : Fin m ⊕ Fin m → k) (Sum.inl j) *
                  v (Sum.inr j)) = 0 := by
                apply Finset.sum_eq_zero; intro j _
                by_cases hji : j = i
                · subst hji; simp [hvi.2]
                · simp [Pi.single_eq_of_ne (by simp [hji] : Sum.inl j ≠ Sum.inl i)]
              rw [h0, mul_zero, zero_smul, add_zero]
            · change (sympTransvection v a).mulVec _ = _
              rw [sympTransvection_mulVec, sympForm_eq]
              have h0 : ∑ j : Fin m, ((Pi.single (Sum.inr i) (1 : k) : Fin m ⊕ Fin m → k) (Sum.inr j) *
                  v (Sum.inl j) - (Pi.single (Sum.inr i) (1 : k) : Fin m ⊕ Fin m → k) (Sum.inl j) *
                  v (Sum.inr j)) = 0 := by
                apply Finset.sum_eq_zero; intro j _
                by_cases hji : j = i
                · subst hji; simp [hvi.1]
                · simp [Pi.single_eq_of_ne (by simp [hji] : Sum.inr j ≠ Sum.inr i)]
              rw [h0, mul_zero, zero_smul, add_zero]
        by_cases hyf : sympForm y f_r ≠ 0
        · let v := f_r - y
          have hve : sympForm e_r v = 0 := by
            rw [sympForm_sub_right, hef_form, hey_form, sub_self]
          have hv_orth : ∀ i : Fin m, (i : ℕ) < r → v (Sum.inl i) = 0 ∧ v (Sum.inr i) = 0 := by
            intro i hi
            have hy1 := (hy_orth i hi).1
            have hy2 := (hy_orth i hi).2
            exact ⟨by simp [v, y, (hf_orth i hi).1, hy1], by simp [v, y, (hf_orth i hi).2, hy2]⟩
          have hfix := hfix_of_orth v (sympForm y f_r)⁻¹ hve hv_orth
          refine ⟨sympTransGL v (sympForm y f_r)⁻¹, sympTransGL_mem_TSub _ _, ?_, hfix.1, hfix.2⟩
          change (sympTransvection (f_r - y) (sympForm y f_r)⁻¹).mulVec y = f_r
          rw [sympTransvection_mulVec, sympForm_sub_right, sympForm_self, sub_zero,
            inv_mul_cancel₀ hyf, one_smul, add_sub_cancel]
        · push Not at hyf
          -- `z = y + e_r` gives `T_{f_r - (y + e_r), -1} * T_{e_r, 1}` sending `y ↦ y + e_r ↦ f_r`!
          let s₁ := sympTransGL e_r 1
          let v₂ := f_r - (y + e_r)
          let s₂ := sympTransGL v₂ (-1)
          have hv₂_e : sympForm e_r v₂ = 0 := by
            rw [sympForm_sub_right, sympForm_add_right, hef_form, hey_form, sympForm_self,
              add_zero, sub_self]
          have hv₂_orth : ∀ i : Fin m, (i : ℕ) < r → v₂ (Sum.inl i) = 0 ∧ v₂ (Sum.inr i) = 0 := by
            intro i hi
            have hy1 := (hy_orth i hi).1
            have hy2 := (hy_orth i hi).2
            exact ⟨by simp [v₂, y, (hf_orth i hi).1, hy1, (he_orth i hi).1],
              by simp [v₂, y, (hf_orth i hi).2, hy2, (he_orth i hi).2]⟩
          have hfix₁ := hfix_of_orth e_r 1 (sympForm_self e_r) he_orth
          have hfix₂ := hfix_of_orth v₂ (-1) hv₂_e hv₂_orth
          refine ⟨s₂ * s₁, (TSub m k).mul_mem (sympTransGL_mem_TSub _ _) (sympTransGL_mem_TSub _ _),
            ?_, ?_, ?_⟩
          · change (s₂.val * s₁.val).mulVec y = f_r
            rw [← Matrix.mulVec_mulVec]
            have hs₁y : s₁.val.mulVec y = y + e_r := by
              change (sympTransvection e_r 1).mulVec y = y + e_r
              rw [sympTransvection_mulVec, sympForm_skew y e_r, hey_form]
              simp
            rw [hs₁y]
            change (sympTransvection v₂ (-1)).mulVec (y + e_r) = f_r
            rw [sympTransvection_mulVec]
            have hform₂ : sympForm (y + e_r) v₂ = -1 := by
              rw [sympForm_sub_right, sympForm_self, sub_zero, sympForm_add_left, hyf, zero_add,
                hef_form]
            rw [hform₂]
            simp [v₂]
          · change (s₂.val * s₁.val).mulVec e_r = e_r
            rw [← Matrix.mulVec_mulVec, hfix₁.1, hfix₂.1]
          · intro i hi
            constructor
            · change (s₂.val * s₁.val).mulVec _ = _
              rw [← Matrix.mulVec_mulVec, (hfix₁.2 i hi).1, (hfix₂.2 i hi).1]
            · change (s₂.val * s₁.val).mulVec _ = _
              rw [← Matrix.mulVec_mulVec, (hfix₁.2 i hi).2, (hfix₂.2 i hi).2]
      rcases hex_t2 with ⟨t₂, ht₂, ht₂y, ht₂e, ht₂fix⟩
      refine ⟨t₂ * (t₁ * t₀), (TSub m k).mul_mem ht₂ ((TSub m k).mul_mem ht₁ ht₀), fun i hi => ?_⟩
      have hprod : t₂ * (t₁ * t₀) * A = t₂ * C := by simp [C, B, mul_assoc]
      rw [hprod]
      by_cases hir : (i : ℕ) < r
      · constructor
        · change (t₂.val * C.val).mulVec _ = _
          rw [← Matrix.mulVec_mulVec, (hC_fix i hir).1, (ht₂fix i hir).1]
        · change (t₂.val * C.val).mulVec _ = _
          rw [← Matrix.mulVec_mulVec, (hC_fix i hir).2, (ht₂fix i hir).2]
      · have hieq : i = idx := Fin.ext (by
          change (i : ℕ) = r
          omega)
        subst hieq
        constructor
        · change (t₂.val * C.val).mulVec e_r = e_r
          rw [← Matrix.mulVec_mulVec, hC_e, ht₂e]
        · change (t₂.val * C.val).mulVec f_r = f_r
          rw [← Matrix.mulVec_mulVec]; exact ht₂y
  rcases hstep m le_rfl with ⟨t, ht, hfix⟩
  have htA : t * A = 1 := by
    apply Units.ext
    apply Matrix.ext_of_mulVec_single
    intro j
    change (t * A).val.mulVec (Pi.single j 1) = (1 : Matrix _ _ k).mulVec (Pi.single j 1)
    rw [Matrix.one_mulVec]
    rcases j with i | i
    · exact (hfix i i.isLt).1
    · exact (hfix i i.isLt).2
  have hAeq : A = t⁻¹ := eq_inv_of_mul_eq_one_right htA
  rw [hAeq]
  exact (TSub m k).inv_mem ht

/-! ### Symplectic persistence in §5.1 -/

theorem thm_5_1_symplectic_persistence_transvections_perfect :
    ∀ {m : ℕ}, 1 ≤ m →
    ∀ {k : Type*} [Field k] [Fintype k] [DecidableEq k],
      ringChar k ≠ 2 → 3 < Fintype.card k →
      (∀ (v : Fin m ⊕ Fin m → k) (a : k),
        sympTransvection v a ∈ Matrix.symplecticGroup (Fin m) k) ∧
      (Subgroup.closure
        { T : Matrix.GeneralLinearGroup (Fin m ⊕ Fin m) k |
            ∃ (v : Fin m ⊕ Fin m → k) (a : k),
              (T : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) k) = sympTransvection v a } =
        spInGL m k) ∧
      (∀ (G : Subgroup (Matrix.GeneralLinearGroup (Fin m ⊕ Fin m) k)),
        spInGL m k ≤ G → sympInvolution m k ∈ G →
        spInGL m k ≤ conjProdSubgroup G (sympInvolution m k)) ∧
      (⁅spInGL m k, spInGL m k⁆ = spInGL m k) ∧
      (∀ W : Submodule k (Fin m ⊕ Fin m → k),
        (∀ g ∈ spInGL m k, ∀ v ∈ W,
          (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) k).mulVec v ∈ W) →
        W = ⊥ ∨ W = ⊤) := by
  intro m hm k _ _ _ hchar hcard
  have hT_eq : TSub m k = spInGL m k := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro T ⟨v, a, hT⟩
      change T.val ∈ Matrix.symplecticGroup (Fin m) k
      rw [hT]
      exact sympTransvection_mem_sp v a
    · exact spInGL_le_TSub
  have h2ne : (2 : k) ≠ 0 := by
    intro h2
    apply hchar
    have hdiv : ringChar k ∣ 2 := ringChar.dvd (by simpa using h2)
    rcases CharP.char_is_prime_or_zero k (ringChar k) with hprime | h0
    · rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdiv with h1 | h2'
      · exact absurd h1 hprime.ne_one
      · exact h2'
    · rw [h0] at hdiv
      exact absurd (zero_dvd_iff.mp hdiv) (by decide)
  let e₀ : Fin m ⊕ Fin m → k := Pi.single (Sum.inl ⟨0, hm⟩) 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun f : Fin m ⊕ Fin m → k => f (Sum.inl ⟨0, hm⟩)) h
    simp [e₀] at h0
  have htrans_all : ∀ v : Fin m ⊕ Fin m → k, v ≠ 0 →
      ∃ B ∈ spInGL m k, B.val.mulVec e₀ = v := by
    intro v hv
    rcases exists_trans_move 0 e₀ v he₀_ne hv (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun _ h => absurd h (Nat.not_lt_zero _)) with ⟨B, hBT, hBe, _⟩
    exact ⟨B, hT_eq ▸ hBT, hBe⟩
  refine ⟨fun v a => sympTransvection_mem_sp v a, hT_eq, ?_, ?_, ?_⟩
  · -- Part 3: Persistence of `Sp_{2m}(k)` in `conjProdSubgroup G (sympInvolution m k)`
    intro G hspG hsG
    rw [← hT_eq, Subgroup.closure_le]
    rintro T ⟨v, a, hT⟩
    have hTeq : T = sympTransGL v a := Units.ext hT
    rw [hTeq]
    by_cases hv : v = 0
    · subst hv
      have h1 : sympTransGL (0 : Fin m ⊕ Fin m → k) a = 1 := by
        apply Units.ext; ext i j; simp [sympTransGL, sympTransvection]
      rw [h1]
      exact (conjProdSubgroup G (sympInvolution m k)).one_mem
    · rcases htrans_all v hv with ⟨B, hBsp, hBe⟩
      rw [← hBe, ← conj_sympTransGL hBsp e₀ a]
      have hTe₀ : sympTransGL e₀ a ∈ conjProdSubgroup G (sympInvolution m k) := by
        let u := sympTransGL e₀ ((2 : k)⁻¹ * a)
        have huG : u ∈ G := hspG (hT_eq ▸ sympTransGL_mem_TSub _ _)
        let s := sympInvolution m k
        have hs_mulVec : ∀ x : Fin m ⊕ Fin m → k,
            sympForm (s.val.mulVec x) e₀ = -sympForm x e₀ := by
          intro x
          rw [sympForm_eq, sympForm_eq, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          have hs_inl : (s.val.mulVec x) (Sum.inl i) = x (Sum.inl i) := by
            simp [s, sympInvolution, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
              Matrix.fromBlocks, Matrix.one_apply]
          have hs_inr : (s.val.mulVec x) (Sum.inr i) = -x (Sum.inr i) := by
            simp [s, sympInvolution, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
              Matrix.fromBlocks, Matrix.one_apply]
          have he_inr : e₀ (Sum.inr i) = 0 := by simp [e₀]
          rw [hs_inl, hs_inr, he_inr]
          ring
        have hs_e₀ : s.val.mulVec e₀ = e₀ := by
          ext j
          rcases j with i | i
          · simp [s, sympInvolution, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
              Matrix.fromBlocks, Matrix.one_apply]
          · simp [s, sympInvolution, e₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
              Matrix.fromBlocks]
        have hconj_u : s * u⁻¹ * s = u := by
          have hss : s.val * s.val = 1 := s.val_inv
          apply Units.ext
          apply Matrix.ext_of_mulVec_single
          intro j
          change (s.val * (sympTransvection e₀ (-((2 : k)⁻¹ * a))) * s.val).mulVec (Pi.single j 1) =
            (sympTransvection e₀ ((2 : k)⁻¹ * a)).mulVec (Pi.single j 1)
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            sympTransvection_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, hs_e₀,
            hs_mulVec, Matrix.mulVec_mulVec, hss, Matrix.one_mulVec, sympTransvection_mulVec]
          congr 2
          ring
        have heq : sympTransGL e₀ a = (u * s * u⁻¹) * (1 * s * 1⁻¹) := by
          rw [one_mul, inv_one, mul_one, mul_assoc u s u⁻¹, mul_assoc u (s * u⁻¹) s, hconj_u,
            sympTransGL_mul]
          congr 1
          have h2a : (2 : k)⁻¹ * a + (2 : k)⁻¹ * a = ((2 : k) * (2 : k)⁻¹) * a := by ring
          rw [mul_inv_cancel₀ h2ne, one_mul] at h2a
          exact h2a.symm
        rw [heq]
        exact Subgroup.subset_closure ⟨u, huG, 1, G.one_mem, rfl⟩
      have hnorm : ∀ n ∈ conjProdSubgroup G (sympInvolution m k),
          B * n * B⁻¹ ∈ conjProdSubgroup G (sympInvolution m k) := by
        intro n hn
        induction hn using Subgroup.closure_induction with
        | mem x hx =>
          rcases hx with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
          refine Subgroup.subset_closure ⟨B * g₁, G.mul_mem (hspG hBsp) hg₁,
            B * g₂, G.mul_mem (hspG hBsp) hg₂, ?_⟩
          group
        | one => simp
        | mul x y _ _ ihx ihy =>
          have hxy : B * (x * y) * B⁻¹ = (B * x * B⁻¹) * (B * y * B⁻¹) := by group
          rw [hxy]
          exact (conjProdSubgroup G (sympInvolution m k)).mul_mem ihx ihy
        | inv x _ ihx =>
          have hx : B * x⁻¹ * B⁻¹ = (B * x * B⁻¹)⁻¹ := by group
          rw [hx]
          exact (conjProdSubgroup G (sympInvolution m k)).inv_mem ihx
      exact hnorm _ hTe₀
  · -- Part 4: Perfection of `Sp_{2m}(k)` (`|k| > 3`)
    have hex_lam : ∃ c : k, c ≠ 0 ∧ c ^ 2 - 1 ≠ 0 := by
      have hle : ({0, 1, -1} : Finset k).card ≤ 3 := by
        calc ({0, 1, -1} : Finset k).card
            ≤ ({1, -1} : Finset k).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
          _ = 3 := rfl
      have hlt : ({0, 1, -1} : Finset k).card < Fintype.card k := lt_of_le_of_lt hle hcard
      rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨c, _, hc⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      refine ⟨c, hc.1, ?_⟩
      intro hsq
      have hc2 : c ^ 2 = 1 := sub_eq_zero.mp hsq
      rcases sq_eq_one_iff.mp hc2 with h1 | hm1
      · exact hc.2.1 h1
      · exact hc.2.2 hm1
    rcases hex_lam with ⟨c, hc0, hc2⟩
    let D : Matrix.GeneralLinearGroup (Fin m ⊕ Fin m) k :=
      { val := Matrix.fromBlocks (c • (1 : Matrix (Fin m) (Fin m) k)) 0 0 (c⁻¹ • 1)
        inv := Matrix.fromBlocks (c⁻¹ • (1 : Matrix (Fin m) (Fin m) k)) 0 0 (c • 1)
        val_inv := by
          rw [Matrix.fromBlocks_multiply]
          simp [smul_smul, hc0, Matrix.fromBlocks_one]
        inv_val := by
          rw [Matrix.fromBlocks_multiply]
          simp [smul_smul, hc0, Matrix.fromBlocks_one] }
    have hDsp : D ∈ spInGL m k := by
      change D.val ∈ Matrix.symplecticGroup (Fin m) k
      rw [SymplecticGroup.mem_iff']
      simp [D, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, smul_smul, hc0]
    have hDe₀ : D.val.mulVec e₀ = c • e₀ := by
      ext j
      rcases j with i | i
      · simp [D, e₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks,
          Matrix.one_apply]
      · simp [D, e₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
    apply le_antisymm
    · rw [Subgroup.commutator_le]
      intro a ha b hb
      change a * b * a⁻¹ * b⁻¹ ∈ spInGL m k
      exact (spInGL m k).mul_mem
        ((spInGL m k).mul_mem ((spInGL m k).mul_mem ha hb) ((spInGL m k).inv_mem ha))
        ((spInGL m k).inv_mem hb)
    · nth_rw 1 [← hT_eq]
      rw [Subgroup.closure_le]
      rintro T ⟨v, a, hT⟩
      have hTeq : T = sympTransGL v a := Units.ext hT
      rw [hTeq]
      by_cases hv : v = 0
      · subst hv
        have h1 : sympTransGL (0 : Fin m ⊕ Fin m → k) a = 1 := by
          apply Units.ext; ext i j; simp [sympTransGL, sympTransvection]
        rw [h1]
        exact Subgroup.one_mem _
      · rcases htrans_all v hv with ⟨B, hBsp, hBe⟩
        rw [← hBe, ← conj_sympTransGL hBsp e₀ a]
        have hTe₀ : sympTransGL e₀ a ∈ ⁅spInGL m k, spInGL m k⁆ := by
          let u := sympTransGL e₀ ((c ^ 2 - 1)⁻¹ * a)
          have hu_sp : u ∈ spInGL m k := hT_eq ▸ sympTransGL_mem_TSub _ _
          have hcomm : sympTransGL e₀ a = ⁅D, u⁆ := by
            change sympTransGL e₀ a = D * u * D⁻¹ * u⁻¹
            rw [conj_sympTransGL hDsp e₀ _, hDe₀, sympTransGL_smul]
            have huinv : u⁻¹ = sympTransGL e₀ (-((c ^ 2 - 1)⁻¹ * a)) := by
              apply Units.ext; rfl
            rw [huinv, sympTransGL_mul]
            congr 1
            have hlin : c ^ 2 * ((c ^ 2 - 1)⁻¹ * a) + -((c ^ 2 - 1)⁻¹ * a) =
                ((c ^ 2 - 1) * (c ^ 2 - 1)⁻¹) * a := by ring
            rw [mul_inv_cancel₀ hc2, one_mul] at hlin
            exact hlin.symm
          rw [hcomm]
          exact Subgroup.commutator_mem_commutator hDsp hu_sp
        -- `⁅Sp, Sp⁆` is normalized by `Sp`.
        have hcomm_conj : ∀ x ∈ ⁅spInGL m k, spInGL m k⁆,
            B * x * B⁻¹ ∈ ⁅spInGL m k, spInGL m k⁆ := by
          intro x hx
          have hmem : ⁅B, x⁆ * x ∈ ⁅spInGL m k, spInGL m k⁆ := by
            have hx_sp : x ∈ spInGL m k := by
              have hle : ⁅spInGL m k, spInGL m k⁆ ≤ spInGL m k := by
                rw [Subgroup.commutator_le]
                intro a ha b hb
                change a * b * a⁻¹ * b⁻¹ ∈ spInGL m k
                exact (spInGL m k).mul_mem
                  ((spInGL m k).mul_mem ((spInGL m k).mul_mem ha hb) ((spInGL m k).inv_mem ha))
                  ((spInGL m k).inv_mem hb)
              exact hle hx
            exact (⁅spInGL m k, spInGL m k⁆).mul_mem
              (Subgroup.commutator_mem_commutator hBsp hx_sp) hx
          have heq : ⁅B, x⁆ * x = B * x * B⁻¹ := by
            change B * x * B⁻¹ * x⁻¹ * x = B * x * B⁻¹
            group
          rwa [heq] at hmem
        exact hcomm_conj _ hTe₀
  · -- Part 5: Irreducibility of natural `k`-module
    intro W hW
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      rw [eq_top_iff]
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hbot with ⟨w, hwW, hw0⟩
      have hmem_of_ne : ∀ v : Fin m ⊕ Fin m → k, sympForm w v ≠ 0 → v ∈ W := by
        intro v hne
        have hTv : (sympTransGL v 1).val.mulVec w ∈ W :=
          hW (sympTransGL v 1) (hT_eq ▸ sympTransGL_mem_TSub v 1) w hwW
        change (sympTransvection v 1).mulVec w ∈ W at hTv
        rw [sympTransvection_mulVec, one_mul] at hTv
        have hsub : (w + sympForm w v • v) - w ∈ W := W.sub_mem hTv hwW
        rw [add_sub_cancel_left] at hsub
        have hsmul := W.smul_mem (sympForm w v)⁻¹ hsub
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul
      have hex_v0 : ∃ v₀ : Fin m ⊕ Fin m → k, sympForm w v₀ ≠ 0 := by
        have hex_idx : ∃ idx : Fin m ⊕ Fin m, w idx ≠ 0 := by
          by_contra hall; push Not at hall; exact hw0 (funext hall)
        rcases hex_idx with ⟨idx, hidx⟩
        rcases idx with i | i
        · refine ⟨Pi.single (Sum.inr i) 1, ?_⟩
          rw [sympForm_eq, Finset.sum_eq_single i]
          · simpa using neg_ne_zero.mpr hidx
          · intro j _ hji; simp [Pi.single_eq_of_ne (by simp [hji] : Sum.inr j ≠ Sum.inr i)]
          · intro h; exact absurd (Finset.mem_univ i) h
        · refine ⟨Pi.single (Sum.inl i) 1, ?_⟩
          rw [sympForm_eq, Finset.sum_eq_single i]
          · simpa using hidx
          · intro j _ hji; simp [Pi.single_eq_of_ne (by simp [hji] : Sum.inl j ≠ Sum.inl i)]
          · intro h; exact absurd (Finset.mem_univ i) h
      rcases hex_v0 with ⟨v₀, hv₀⟩
      intro u _
      by_cases hu : sympForm w u ≠ 0
      · exact hmem_of_ne u hu
      · push Not at hu
        have huv₀ : sympForm w (u + v₀) ≠ 0 := by
          rw [sympForm_add_right, hu, zero_add]; exact hv₀
        have h1 : u + v₀ ∈ W := hmem_of_ne (u + v₀) huv₀
        have h2 : v₀ ∈ W := hmem_of_ne v₀ hv₀
        simpa using W.sub_mem h1 h2

end PermanentAutomorphy
