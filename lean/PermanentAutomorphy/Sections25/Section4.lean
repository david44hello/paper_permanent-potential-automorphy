-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PermanentAutomorphy.Core
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

public section

/-!
# Unconditional Core Engine (§4.1, Lemma 4.1)

Complete proof of `lem_4_1_real_conjugation_sl2_persistence`:
1. Conjugation-product inclusion `conjProdSubgroup ⊤ c ≤ W`.
2. Full `K`-line stabilizer dichotomy (Borel / Cartan-normalizer) for
   `N = conjProdSubgroup G s ≤ GL₂(K)` (`char K ≠ 2`).
3. Elementary generation of `SL₂(𝔽_p)` and persistence `SL₂(𝔽_p) ≤ conjProdSubgroup G s`.
4. Perfection `⁅SL₂(𝔽_p), SL₂(𝔽_p)⁆ = SL₂(𝔽_p)` for `p ≥ 5`.
-/

namespace PermanentAutomorphy

open scoped BigOperators Matrix commutatorElement

/-! ### Elementary `SL₂` Matrices and Generation -/

private lemma mat2_mul_eq {K : Type*} [CommRing K] (A B : Matrix (Fin 2) (Fin 2) K) :
    ∀ i j, (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private def gl2Upper {K : Type*} [Field K] (t : K) : Matrix.GeneralLinearGroup (Fin 2) K where
  val := !![1, t; 0, 1]
  inv := !![1, -t; 0, 1]
  val_inv := by ext i j; rw [mat2_mul_eq]; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; rw [mat2_mul_eq]; fin_cases i <;> fin_cases j <;> simp

private def gl2Lower {K : Type*} [Field K] (t : K) : Matrix.GeneralLinearGroup (Fin 2) K where
  val := !![1, 0; t, 1]
  inv := !![1, 0; -t, 1]
  val_inv := by ext i j; rw [mat2_mul_eq]; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; rw [mat2_mul_eq]; fin_cases i <;> fin_cases j <;> simp

private def gl2Diag {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    Matrix.GeneralLinearGroup (Fin 2) K where
  val := !![a, 0; 0, a⁻¹]
  inv := !![a⁻¹, 0; 0, a]
  val_inv := by ext i j; rw [mat2_mul_eq]; fin_cases i <;> fin_cases j <;> simp [ha]
  inv_val := by ext i j; rw [mat2_mul_eq]; fin_cases i <;> fin_cases j <;> simp [ha]

private def gl2SignInv {K : Type*} [Field K] : Matrix.GeneralLinearGroup (Fin 2) K where
  val := !![1, 0; 0, -1]
  inv := !![1, 0; 0, -1]
  val_inv := by ext i j; rw [mat2_mul_eq]; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; rw [mat2_mul_eq]; fin_cases i <;> fin_cases j <;> simp

private lemma gl2Upper_inv {K : Type*} [Field K] (t : K) :
    (gl2Upper t)⁻¹ = gl2Upper (-t) := by
  apply Units.ext; rfl

private lemma gl2Lower_inv {K : Type*} [Field K] (t : K) :
    (gl2Lower t)⁻¹ = gl2Lower (-t) := by
  apply Units.ext; rfl

private lemma gl2Diag_inv {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    (gl2Diag ha)⁻¹ = gl2Diag (inv_ne_zero ha) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gl2Diag]

private lemma gl2Upper_mem_sl2 {K : Type*} [Field K] (t : K) :
    gl2Upper t ∈ sl2InGL2 K := by
  change Matrix.GeneralLinearGroup.det (gl2Upper t) = 1
  apply Units.ext
  change Matrix.det !![(1 : K), t; 0, 1] = 1
  rw [Matrix.det_fin_two_of]
  ring

private lemma gl2Lower_mem_sl2 {K : Type*} [Field K] (t : K) :
    gl2Lower t ∈ sl2InGL2 K := by
  change Matrix.GeneralLinearGroup.det (gl2Lower t) = 1
  apply Units.ext
  change Matrix.det !![(1 : K), 0; t, 1] = 1
  rw [Matrix.det_fin_two_of]
  ring

private lemma gl2Diag_mem_sl2 {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    gl2Diag ha ∈ sl2InGL2 K := by
  change Matrix.GeneralLinearGroup.det (gl2Diag ha) = 1
  apply Units.ext
  change Matrix.det !![a, 0; 0, a⁻¹] = 1
  rw [Matrix.det_fin_two_of]
  simp [ha]

private lemma gl2Diag_eq_elem {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    gl2Diag ha = (gl2Upper a * gl2Lower (-a⁻¹) * gl2Upper a) *
      (gl2Upper (-1) * gl2Lower 1 * gl2Upper (-1)) := by
  apply Units.ext
  change !![a, 0; 0, a⁻¹] =
    (!![1, a; 0, 1] * !![1, 0; -a⁻¹, 1] * !![1, a; 0, 1]) *
      (!![1, -1; 0, 1] * !![1, 0; 1, 1] * !![1, -1; 0, 1])
  ext i j
  simp only [mat2_mul_eq]
  fin_cases i <;> fin_cases j <;> simp [ha]

private lemma sl2_le_of_upper_lower {K : Type*} [Field K]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) K))
    (hu : ∀ t : K, gl2Upper t ∈ H) (hl : ∀ t : K, gl2Lower t ∈ H) :
    sl2InGL2 K ≤ H := by
  have hdiag : ∀ {a : K} (ha : a ≠ 0), gl2Diag ha ∈ H := by
    intro a ha
    rw [gl2Diag_eq_elem ha]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _))
      (H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _))
  have hcase_nz : ∀ A : Matrix.GeneralLinearGroup (Fin 2) K,
      A ∈ sl2InGL2 K → (A : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 → A ∈ H := by
    intro A hA ha
    have hdet : (A : Matrix (Fin 2) (Fin 2) K) 0 0 * (A : Matrix (Fin 2) (Fin 2) K) 1 1 -
        (A : Matrix (Fin 2) (Fin 2) K) 0 1 * (A : Matrix (Fin 2) (Fin 2) K) 1 0 = 1 := by
      have hd : Matrix.det (A : Matrix (Fin 2) (Fin 2) K) = 1 := by
        simpa [sl2InGL2] using congrArg Units.val hA
      rwa [Matrix.det_fin_two] at hd
    let a := (A : Matrix (Fin 2) (Fin 2) K) 0 0
    let b := (A : Matrix (Fin 2) (Fin 2) K) 0 1
    let c := (A : Matrix (Fin 2) (Fin 2) K) 1 0
    let d := (A : Matrix (Fin 2) (Fin 2) K) 1 1
    have hfac : A = gl2Lower (c * a⁻¹) * gl2Diag ha * gl2Upper (a⁻¹ * b) := by
      apply Units.ext
      change (A : Matrix (Fin 2) (Fin 2) K) =
        !![1, 0; c * a⁻¹, 1] * !![a, 0; 0, a⁻¹] * !![1, a⁻¹ * b; 0, 1]
      ext i j
      simp only [mat2_mul_eq]
      fin_cases i <;> fin_cases j <;> simp [a, b, c]
      · field_simp [ha]
      · field_simp [ha]
      · field_simp [ha]
        linear_combination hdet
    rw [hfac]
    exact H.mul_mem (H.mul_mem (hl _) (hdiag ha)) (hu _)
  intro A hA
  by_cases ha : (A : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0
  · exact hcase_nz A hA ha
  · push Not at ha
    have hc : (A : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0 := by
      have hd : Matrix.det (A : Matrix (Fin 2) (Fin 2) K) = 1 := by
        simpa [sl2InGL2] using congrArg Units.val hA
      rw [Matrix.det_fin_two, ha, zero_mul, zero_sub] at hd
      intro hc0
      rw [hc0, mul_zero, neg_zero] at hd
      exact zero_ne_one hd
    have hprod_mem : gl2Upper (1 : K) * A ∈ sl2InGL2 K :=
      (sl2InGL2 K).mul_mem (gl2Upper_mem_sl2 1) hA
    have hprod_nz : ((gl2Upper (1 : K) * A : Matrix.GeneralLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 := by
      change (!![(1 : K), 1; 0, 1] * (A : Matrix (Fin 2) (Fin 2) K)) 0 0 ≠ 0
      rw [mat2_mul_eq]
      simp [ha, hc]
    have hprodH : gl2Upper (1 : K) * A ∈ H := hcase_nz _ hprod_mem hprod_nz
    have hA' : A = (gl2Upper (1 : K))⁻¹ * (gl2Upper (1 : K) * A) := by group
    rw [hA']
    exact H.mul_mem (H.inv_mem (hu 1)) hprodH

/-! ### Conjugation-Product Helpers and `2×2` Involution Eigenspaces -/

private lemma two_ne_zero_of_ringChar_ne_two {K : Type*} [Field K] (hchar : ringChar K ≠ 2) :
    (2 : K) ≠ 0 := by
  intro h2
  apply hchar
  have hdiv : ringChar K ∣ 2 := ringChar.dvd (by simpa using h2)
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hprime | h0
  · rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdiv with h1 | h2'
    · exact absurd h1 hprime.ne_one
    · exact h2'
  · rw [h0] at hdiv
    exact absurd (zero_dvd_iff.mp hdiv) (by decide)

private lemma conjProd_normal_in {G : Type*} [Group G] (H : Subgroup G) (s : G)
    {g : G} (hg : g ∈ H) {n : G} (hn : n ∈ conjProdSubgroup H s) :
    g * n * g⁻¹ ∈ conjProdSubgroup H s := by
  induction hn using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    refine Subgroup.subset_closure ⟨g * a, H.mul_mem hg ha, g * b, H.mul_mem hg hb, ?_⟩
    group
  | one =>
    simp
  | mul x y _ _ ihx ihy =>
    have heq : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    rw [heq]
    exact (conjProdSubgroup H s).mul_mem ihx ihy
  | inv x _ ihx =>
    have heq : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
    rw [heq]
    exact (conjProdSubgroup H s).inv_mem ihx

private lemma gl2MapLine_mul {K : Type*} [Field K]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin 2) K) (L : Submodule K (Fin 2 → K)) :
    gl2MapLine (g₁ * g₂) L = gl2MapLine g₁ (gl2MapLine g₂ L) := by
  unfold gl2MapLine
  rw [← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro v
  exact (Matrix.mulVec_mulVec v g₁.val g₂.val).symm

private lemma gl2MapLine_one {K : Type*} [Field K] (L : Submodule K (Fin 2 → K)) :
    gl2MapLine (1 : Matrix.GeneralLinearGroup (Fin 2) K) L = L := by
  unfold gl2MapLine
  ext v
  simp

private lemma gl2MapLine_finrank {K : Type*} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin 2) K) (L : Submodule K (Fin 2 → K)) :
    Module.finrank K (gl2MapLine g L) = Module.finrank K L := by
  unfold gl2MapLine
  let e : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
    { toLinearMap := Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) K)
      invFun := (g.inv).mulVec
      left_inv := fun v => by
        change g.inv.mulVec ((g : Matrix _ _ K).mulVec v) = v
        rw [Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec]
      right_inv := fun v => by
        change (g : Matrix _ _ K).mulVec (g.inv.mulVec v) = v
        rw [Matrix.mulVec_mulVec, g.val_inv, Matrix.one_mulVec] }
  exact (e.submoduleMap L).symm.finrank_eq

private lemma gl2MapLine_injective {K : Type*} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin 2) K) :
    Function.Injective (gl2MapLine g) := by
  intro L₁ L₂ h
  have h1 := congrArg (gl2MapLine g⁻¹) h
  rw [← gl2MapLine_mul, ← gl2MapLine_mul, inv_mul_cancel, gl2MapLine_one, gl2MapLine_one] at h1
  exact h1

private lemma finrank_one_exists_span {K : Type*} [Field K] {L : Submodule K (Fin 2 → K)}
    (hL : Module.finrank K L = 1) : ∃ v : Fin 2 → K, v ≠ 0 ∧ L = K ∙ v := by
  have hne : L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hL
    omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨v, hvL, hv0⟩
  refine ⟨v, hv0, ?_⟩
  have hle : K ∙ v ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)
  have hfin : Module.finrank K (K ∙ v) = 1 := finrank_span_singleton hv0
  exact (Submodule.eq_of_le_of_finrank_eq hle (hfin.trans hL.symm)).symm

private lemma gl2MapLine_span_singleton {K : Type*} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin 2) K) (v : Fin 2 → K) :
    gl2MapLine g (K ∙ v) = K ∙ (g : Matrix (Fin 2) (Fin 2) K).mulVec v := by
  unfold gl2MapLine
  rw [Submodule.map_span, Set.image_singleton]
  rfl

private lemma scalar_of_three_inv_lines {K : Type*} [Field K]
    (A : Matrix.GeneralLinearGroup (Fin 2) K)
    {L₀ L₁ L₂ : Submodule K (Fin 2 → K)}
    (h01 : L₀ ≠ L₁) (h02 : L₀ ≠ L₂) (h12 : L₁ ≠ L₂)
    (hr0 : Module.finrank K L₀ = 1) (hr1 : Module.finrank K L₁ = 1) (hr2 : Module.finrank K L₂ = 1)
    (hi0 : gl2MapLine A L₀ = L₀) (hi1 : gl2MapLine A L₁ = L₁) (hi2 : gl2MapLine A L₂ = L₂) :
    ∃ c : K, (A : Matrix (Fin 2) (Fin 2) K) = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  rcases finrank_one_exists_span hr0 with ⟨v₀, hv₀, rfl⟩
  rcases finrank_one_exists_span hr1 with ⟨v₁, hv₁, rfl⟩
  rcases finrank_one_exists_span hr2 with ⟨v₂, hv₂, rfl⟩
  have hlin : LinearIndependent K ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hcomb : f 0 • v₀ + f 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hf
    by_cases hf0 : f 0 = 0
    · simp only [hf0, zero_smul, zero_add] at hcomb
      have hf1 : f 1 = 0 := (smul_eq_zero.mp hcomb).resolve_right hv₁
      intro i; fin_cases i <;> assumption
    · exfalso
      have hv0_eq : v₀ = (-(f 0)⁻¹ * f 1) • v₁ := by
        have h1 : f 0 • v₀ = -(f 1 • v₁) := eq_neg_of_add_eq_zero_left hcomb
        calc v₀ = (f 0)⁻¹ • (f 0 • v₀) := by rw [smul_smul, inv_mul_cancel₀ hf0, one_smul]
          _ = (f 0)⁻¹ • (-(f 1 • v₁)) := by rw [h1]
          _ = (-(f 0)⁻¹ * f 1) • v₁ := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
      apply h01
      have hle : K ∙ v₀ ≤ K ∙ v₁ := by
        rw [Submodule.span_le, Set.singleton_subset_iff, hv0_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hr0, hr1])
  have hspan_top : Submodule.span K (Set.range ![v₀, v₁]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hlin, Fintype.card_fin, Module.finrank_fin_fun]
  let hbasis : Module.Basis (Fin 2) K (Fin 2 → K) :=
    Module.Basis.mk hlin (le_of_eq hspan_top.symm)
  let a := hbasis.repr v₂ 0
  let b := hbasis.repr v₂ 1
  have hbasis0 : hbasis 0 = v₀ := by simp [hbasis]
  have hbasis1 : hbasis 1 = v₁ := by simp [hbasis]
  have hv2_eq : v₂ = a • v₀ + b • v₁ := by
    have hsum := hbasis.sum_repr v₂
    rw [Fin.sum_univ_two, hbasis0, hbasis1] at hsum
    exact hsum.symm
  have ha0 : a ≠ 0 := by
    intro h0
    apply h12
    have hle : K ∙ v₂ ≤ K ∙ v₁ := by
      rw [Submodule.span_le, Set.singleton_subset_iff, hv2_eq, h0, zero_smul, zero_add]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hr2, hr1])).symm
  have hb0 : b ≠ 0 := by
    intro h0
    apply h02
    have hle : K ∙ v₂ ≤ K ∙ v₀ := by
      rw [Submodule.span_le, Set.singleton_subset_iff, hv2_eq, h0, zero_smul, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hr2, hr0])).symm
  have get_eig : ∀ v : Fin 2 → K, gl2MapLine A (K ∙ v) = K ∙ v →
      ∃ c : K, (A : Matrix (Fin 2) (Fin 2) K).mulVec v = c • v := by
    intro v hv
    have hmem : (A : Matrix (Fin 2) (Fin 2) K).mulVec v ∈ K ∙ v := by
      rw [← hv, gl2MapLine_span_singleton]
      exact Submodule.subset_span rfl
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  rcases get_eig v₀ hi0 with ⟨l₀, hl₀⟩
  rcases get_eig v₁ hi1 with ⟨l₁, hl₁⟩
  rcases get_eig v₂ hi2 with ⟨l₂, hl₂⟩
  have heq : (a * l₀ - l₂ * a) • v₀ + (b * l₁ - l₂ * b) • v₁ = 0 := by
    have hA2 : (A : Matrix (Fin 2) (Fin 2) K).mulVec v₂ = (a * l₀) • v₀ + (b * l₁) • v₁ := by
      rw [hv2_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hl₀, hl₁,
        smul_smul, smul_smul]
    have hsub : ((a * l₀) • v₀ + (b * l₁) • v₁) - (l₂ • (a • v₀ + b • v₁)) = 0 := by
      rw [← hA2, ← hv2_eq, hl₂, sub_self]
    calc (a * l₀ - l₂ * a) • v₀ + (b * l₁ - l₂ * b) • v₁
        = ((a * l₀) • v₀ + (b * l₁) • v₁) - (l₂ • (a • v₀ + b • v₁)) := by
          simp only [sub_smul, smul_add, smul_smul]; abel
      _ = 0 := hsub
  have hzero := (Fintype.linearIndependent_iff.mp hlin)
    ![a * l₀ - l₂ * a, b * l₁ - l₂ * b] (by simpa [Fin.sum_univ_two] using heq)
  have h0_eq : a * l₀ - l₂ * a = 0 := hzero 0
  have h1_eq : b * l₁ - l₂ * b = 0 := hzero 1
  have hl02 : l₀ = l₂ := mul_left_cancel₀ ha0 (by linear_combination h0_eq)
  have hl12 : l₁ = l₂ := mul_left_cancel₀ hb0 (by linear_combination h1_eq)
  refine ⟨l₂, ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro j
  have hv_all : ∀ w : Fin 2 → K, (A : Matrix (Fin 2) (Fin 2) K).mulVec w = l₂ • w := by
    intro w
    have hw := (hbasis.sum_repr w).symm
    rw [Fin.sum_univ_two, hbasis0, hbasis1] at hw
    conv_lhs => rw [hw]
    conv_rhs => rw [hw]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hl₀, hl₁, hl02, hl12,
      smul_add, smul_smul, smul_smul, mul_comm _ l₂, mul_comm _ l₂, ← smul_smul, ← smul_smul]
  rw [hv_all, Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma inv_det_neg_one_eigenbasis {K : Type*} [Field K] (hchar : ringChar K ≠ 2)
    (s : Matrix.GeneralLinearGroup (Fin 2) K)
    (hsq : s ^ 2 = 1) (hdet : Matrix.det (s : Matrix (Fin 2) (Fin 2) K) = -1) :
    ∃ (e₁ e₂ : Fin 2 → K),
      e₁ ≠ 0 ∧ e₂ ≠ 0 ∧
      (s : Matrix (Fin 2) (Fin 2) K).mulVec e₁ = e₁ ∧
      (s : Matrix (Fin 2) (Fin 2) K).mulVec e₂ = -e₂ ∧
      (Matrix.of fun i j => ![e₁, e₂] j i).det = 1 := by
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let S : Matrix (Fin 2) (Fin 2) K := s
  have hS2 : S * S = 1 := by
    have h := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) K => (g : Matrix (Fin 2) (Fin 2) K)) hsq
    simpa [sq, S] using h
  have hSne1 : S ≠ 1 := by
    intro h1
    have hdet' : S.det = -1 := hdet
    rw [h1, Matrix.det_one] at hdet'
    exact h2ne (by linear_combination hdet')
  have hSneneg1 : S ≠ -1 := by
    intro hm1
    have hd : Matrix.det (-1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
      simp [Matrix.det_neg]
    have hdet' : S.det = -1 := hdet
    rw [hm1, hd] at hdet'
    exact h2ne (by linear_combination hdet')
  have hex1 : ∃ v₁ : Fin 2 → K, v₁ ≠ 0 ∧ S.mulVec v₁ = v₁ := by
    have hex : ∃ w : Fin 2 → K, (S + 1).mulVec w ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hSneneg1
      apply eq_neg_of_add_eq_zero_left
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [Matrix.zero_mulVec]
      exact hall (Pi.single j 1)
    rcases hex with ⟨w, hw⟩
    refine ⟨(S + 1).mulVec w, hw, ?_⟩
    rw [Matrix.mulVec_mulVec, mul_add, hS2, mul_one, add_comm]
  have hex2 : ∃ v₂ : Fin 2 → K, v₂ ≠ 0 ∧ S.mulVec v₂ = -v₂ := by
    have hex : ∃ w : Fin 2 → K, (S - 1).mulVec w ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hSne1
      apply sub_eq_zero.mp
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [Matrix.zero_mulVec]
      exact hall (Pi.single j 1)
    rcases hex with ⟨w, hw⟩
    refine ⟨(S - 1).mulVec w, hw, ?_⟩
    rw [Matrix.mulVec_mulVec, mul_sub, hS2, mul_one, ← neg_sub, Matrix.neg_mulVec]
  rcases hex1 with ⟨v₁, hv₁, hSv₁⟩
  rcases hex2 with ⟨v₂, hv₂, hSv₂⟩
  have hlin : LinearIndependent K ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hcomb : f 0 • v₁ + f 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hf
    have hact : f 0 • v₁ - f 1 • v₂ = 0 := by
      have hS := congrArg S.mulVec hcomb
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hSv₁, hSv₂,
        smul_neg, Matrix.mulVec_zero, ← sub_eq_add_neg] at hS
      exact hS
    have h20 : (2 * f 0) • v₁ = 0 := by
      have hadd := congrArg₂ (· + ·) hcomb hact
      simp only [add_zero] at hadd
      calc (2 * f 0) • v₁ = (f 0 • v₁ + f 1 • v₂) + (f 0 • v₁ - f 1 • v₂) := by
            rw [two_mul, add_smul]; abel
        _ = 0 := hadd
    have hf0 : f 0 = 0 :=
      (mul_eq_zero.mp ((smul_eq_zero.mp h20).resolve_right hv₁)).resolve_left h2ne
    simp only [hf0, zero_smul, zero_add] at hcomb
    have hf1 : f 1 = 0 := (smul_eq_zero.mp hcomb).resolve_right hv₂
    intro i; fin_cases i <;> assumption
  let P : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j => ![v₁, v₂] j i
  have hPdet : P.det ≠ 0 := by
    intro h0
    have hrow : ¬ LinearIndependent K (Matrix.transpose P) := by
      intro hli
      have hunit : IsUnit (Matrix.transpose P).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hli)
      rw [Matrix.det_transpose] at hunit
      exact hunit.ne_zero h0
    apply hrow
    have hPt : Matrix.transpose P = ![v₁, v₂] := by
      ext i j
      fin_cases i <;> rfl
    rwa [hPt]
  let d := P.det
  refine ⟨d⁻¹ • v₁, v₂, smul_ne_zero (inv_ne_zero hPdet) hv₁, hv₂, ?_, hSv₂, ?_⟩
  · rw [Matrix.mulVec_smul, hSv₁]
  · rw [Matrix.det_fin_two]
    have hd_eq : d = v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 := by
      change P.det = _
      rw [Matrix.det_fin_two]
      rfl
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
      smul_eq_mul]
    calc d⁻¹ * v₁ 0 * v₂ 1 - v₂ 0 * (d⁻¹ * v₁ 1)
        = d⁻¹ * (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1) := by ring
      _ = d⁻¹ * d := by rw [← hd_eq]
      _ = 1 := inv_mul_cancel₀ hPdet

/-! ### Main Proof of Lemma 4.1 -/

theorem lem_4_1_real_conjugation_sl2_persistence :
    (∀ {G : Type*} [Group G] (W : Subgroup G) (c : G),
      (∀ g : G, g * c * g⁻¹ ∈ W) → conjProdSubgroup ⊤ c ≤ W) ∧
    (∀ {K : Type*} [Field K], ringChar K ≠ 2 →
      ∀ (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) K))
        (s : Matrix.GeneralLinearGroup (Fin 2) K),
        s ∈ G → s ^ 2 = 1 → Matrix.det (s : Matrix (Fin 2) (Fin 2) K) = -1 →
        (∃ L, IsInvLine (conjProdSubgroup G s) L) →
        (∃ L, IsInvLine G L) ∨
        (∃ L₁ L₂ : Submodule K (Fin 2 → K),
          L₁ ≠ L₂ ∧ Module.finrank K L₁ = 1 ∧ Module.finrank K L₂ = 1 ∧
          ∀ g ∈ G, (gl2MapLine g L₁ = L₁ ∧ gl2MapLine g L₂ = L₂) ∨
                   (gl2MapLine g L₁ = L₂ ∧ gl2MapLine g L₂ = L₁))) ∧
    (∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 2 →
      ∀ (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)))
        (s : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
        sl2InGL2 (ZMod p) ≤ G → s ∈ G → s ^ 2 = 1 →
        Matrix.det (s : Matrix (Fin 2) (Fin 2) (ZMod p)) = -1 →
        sl2InGL2 (ZMod p) ≤ conjProdSubgroup G s) ∧
    (∀ (p : ℕ) [Fact (Nat.Prime p)], 5 ≤ p →
      ⁅sl2InGL2 (ZMod p), sl2InGL2 (ZMod p)⁆ = sl2InGL2 (ZMod p)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Eq. (4.1) conjugation-product inclusion
    intro G _ W c hc
    rw [conjProdSubgroup, Subgroup.closure_le]
    rintro x ⟨g, _, h, _, rfl⟩
    exact W.mul_mem (hc g) (hc h)
  · -- Part 2: Lemma 4.1(1) K-line stabilizer dichotomy
    intro K _ hchar G s hsG hsq hdet ⟨L₀, hL₀⟩
    have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
    let N := conjProdSubgroup G s
    have hmap_inv : ∀ g ∈ G, ∀ L, IsInvLine N L → IsInvLine N (gl2MapLine g L) := by
      intro g hg L ⟨hfin, hstab⟩
      refine ⟨by rw [gl2MapLine_finrank, hfin], fun n hn => ?_⟩
      have hconj : g⁻¹ * n * g ∈ N := by
        have h := conjProd_normal_in G s (G.inv_mem hg) hn
        simpa [inv_inv] using h
      calc gl2MapLine n (gl2MapLine g L)
          = gl2MapLine (g * (g⁻¹ * n * g)) L := by
            rw [← gl2MapLine_mul]; congr 1; group
        _ = gl2MapLine g (gl2MapLine (g⁻¹ * n * g) L) := gl2MapLine_mul _ _ _
        _ = gl2MapLine g L := by rw [hstab _ hconj]
    by_cases huniq1 : ∀ L, IsInvLine N L → L = L₀
    · left
      refine ⟨L₀, hL₀.1, fun g hg => huniq1 _ (hmap_inv g hg L₀ hL₀)⟩
    · push Not at huniq1
      rcases huniq1 with ⟨L₁, hL₁, h10⟩
      by_cases huniq2 : ∀ L, IsInvLine N L → L = L₀ ∨ L = L₁
      · right
        refine ⟨L₀, L₁, Ne.symm h10, hL₀.1, hL₁.1, fun g hg => ?_⟩
        have hg0 := huniq2 _ (hmap_inv g hg L₀ hL₀)
        have hg1 := huniq2 _ (hmap_inv g hg L₁ hL₁)
        have hne : gl2MapLine g L₀ ≠ gl2MapLine g L₁ :=
          fun heq => h10 (gl2MapLine_injective g heq).symm
        rcases hg0 with h0 | h0 <;> rcases hg1 with h1 | h1
        · exact absurd (h0.trans h1.symm) hne
        · exact Or.inl ⟨h0, h1⟩
        · exact Or.inr ⟨h0, h1⟩
        · exact absurd (h0.trans h1.symm) hne
      · push Not at huniq2
        rcases huniq2 with ⟨L₂, hL₂, h20, h21⟩
        have hN_scalar : ∀ n ∈ N, ∃ c : K, (n : Matrix (Fin 2) (Fin 2) K) = c • 1 := fun n hn =>
          scalar_of_three_inv_lines n (Ne.symm h10) (Ne.symm h20) (Ne.symm h21)
            hL₀.1 hL₁.1 hL₂.1 (hL₀.2 n hn) (hL₁.2 n hn) (hL₂.2 n hn)
        rcases inv_det_neg_one_eigenbasis hchar s hsq hdet with
          ⟨e₁, e₂, he₁, he₂, hse₁, hse₂, hPdet⟩
        have hne12 : (K ∙ e₁) ≠ (K ∙ e₂) := by
          intro h
          have hmem : e₁ ∈ K ∙ e₂ := by rw [← h]; exact Submodule.subset_span rfl
          rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
          have hdet0 : (Matrix.of fun i j => ![e₁, e₂] j i).det = 0 := by
            rw [Matrix.det_fin_two, ← hc]
            simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Pi.smul_apply, smul_eq_mul]
            ring
          rw [hPdet] at hdet0
          exact one_ne_zero hdet0
        right
        refine ⟨K ∙ e₁, K ∙ e₂, hne12, finrank_span_singleton he₁, finrank_span_singleton he₂,
          fun g hg => ?_⟩
        have hmemN : (g * s * g⁻¹) * (1 * s * 1⁻¹) ∈ N :=
          Subgroup.subset_closure ⟨g, hg, 1, G.one_mem, rfl⟩
        rcases hN_scalar _ hmemN with ⟨c, hc⟩
        have hgsg : ((g * s * g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K) :
            Matrix (Fin 2) (Fin 2) K) = c • (s : Matrix (Fin 2) (Fin 2) K) := by
          have h1 : ((g * s * g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K) :
              Matrix (Fin 2) (Fin 2) K) * (s : Matrix (Fin 2) (Fin 2) K) = c • 1 := by
            simpa using hc
          have hs2M : (s : Matrix (Fin 2) (Fin 2) K) * (s : Matrix (Fin 2) (Fin 2) K) = 1 := by
            have h := congrArg (fun x : Matrix.GeneralLinearGroup (Fin 2) K =>
              (x : Matrix (Fin 2) (Fin 2) K)) hsq
            simpa [sq] using h
          calc ((g * s * g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
              = ((g * s * g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K) : Matrix _ _ K) *
                  ((s : Matrix _ _ K) * (s : Matrix _ _ K)) := by rw [hs2M, Matrix.mul_one]
            _ = (((g * s * g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K) : Matrix _ _ K) *
                  (s : Matrix _ _ K)) * (s : Matrix _ _ K) := (Matrix.mul_assoc _ _ _).symm
            _ = (c • 1) * (s : Matrix _ _ K) := by rw [h1]
            _ = c • (s : Matrix _ _ K) := by rw [Matrix.smul_mul, Matrix.one_mul]
        have hc2 : c ^ 2 = 1 := by
          have hd := congrArg Matrix.det hgsg
          have hdet_conj : Matrix.det (g * s * g⁻¹).val = -1 := by
            have hgg : Matrix.det g.val * Matrix.det (g⁻¹).val = 1 := by
              rw [← Matrix.det_mul]
              have h1 : g.val * (g⁻¹).val = 1 := g.val_inv
              rw [h1, Matrix.det_one]
            change Matrix.det (g.val * s.val * (g⁻¹).val) = -1
            rw [Matrix.det_mul, Matrix.det_mul, hdet]
            linear_combination -hgg
          change Matrix.det (g * s * g⁻¹).val = Matrix.det (c • s.val) at hd
          rw [hdet_conj, Matrix.det_smul, Fintype.card_fin, hdet] at hd
          linear_combination hd
        have hpm : c = 1 ∨ c = -1 := sq_eq_one_iff.mp hc2
        have hge : ∀ (v : Fin 2 → K) (ε : K),
            s.val.mulVec v = ε • v →
            s.val.mulVec (g.val.mulVec v) = (c * ε) • (g.val.mulVec v) := by
          intro v ε hv
          have hmul : g.val.mulVec (s.val.mulVec v) =
              (g * s * g⁻¹).val.mulVec (g.val.mulVec v) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            congr 1
            change g.val * s.val = (g * s * g⁻¹ * g).val
            rw [inv_mul_cancel_right]
            rfl
          have hmul2 : (c • s.val).mulVec (g.val.mulVec v) = ε • (g.val.mulVec v) := by
            rw [← hgsg, ← hmul, hv, Matrix.mulVec_smul]
          rw [Matrix.smul_mulVec] at hmul2
          have hc_inv : c * c = 1 := by simpa [sq] using hc2
          calc s.val.mulVec (g.val.mulVec v)
              = (c * c) • s.val.mulVec (g.val.mulVec v) := by rw [hc_inv, one_smul]
            _ = c • (c • s.val.mulVec (g.val.mulVec v)) := by rw [smul_smul]
            _ = c • (ε • g.val.mulVec v) := by rw [hmul2]
            _ = (c * ε) • g.val.mulVec v := by rw [smul_smul]
        have hmem_eig : ∀ (w : Fin 2 → K),
            (s.val.mulVec w = w → w ∈ K ∙ e₁) ∧
            (s.val.mulVec w = -w → w ∈ K ∙ e₂) := by
          intro w
          have hlin : LinearIndependent K ![e₁, e₂] := by
            rw [Fintype.linearIndependent_iff]
            intro f hf
            have hcomb : f 0 • e₁ + f 1 • e₂ = 0 := by simpa [Fin.sum_univ_two] using hf
            have hact : f 0 • e₁ - f 1 • e₂ = 0 := by
              have hS := congrArg (Matrix.mulVec s.val) hcomb
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hse₁, hse₂,
                smul_neg, Matrix.mulVec_zero, ← sub_eq_add_neg] at hS
              exact hS
            have h20 : (2 * f 0) • e₁ = 0 := by
              have hadd := congrArg₂ (· + ·) hcomb hact
              simp only [add_zero] at hadd
              calc (2 * f 0) • e₁ = (f 0 • e₁ + f 1 • e₂) + (f 0 • e₁ - f 1 • e₂) := by
                    rw [two_mul, add_smul]; abel
                _ = 0 := hadd
            have hf0 : f 0 = 0 :=
              (mul_eq_zero.mp ((smul_eq_zero.mp h20).resolve_right he₁)).resolve_left h2ne
            simp only [hf0, zero_smul, zero_add] at hcomb
            have hf1 : f 1 = 0 := (smul_eq_zero.mp hcomb).resolve_right he₂
            intro i; fin_cases i <;> assumption
          have hspan_top : Submodule.span K (Set.range ![e₁, e₂]) = ⊤ := by
            apply Submodule.eq_top_of_finrank_eq
            rw [finrank_span_eq_card hlin, Fintype.card_fin, Module.finrank_fin_fun]
          let b := Module.Basis.mk hlin (le_of_eq hspan_top.symm)
          have hb0 : b 0 = e₁ := by simp [b]
          have hb1 : b 1 = e₂ := by simp [b]
          let α := b.repr w 0
          let β := b.repr w 1
          have hw_eq : w = α • e₁ + β • e₂ := by
            have hsum := (b.sum_repr w).symm
            rw [Fin.sum_univ_two, hb0, hb1] at hsum
            exact hsum
          constructor
          · intro hsw
            have hsub : (2 * β) • e₂ = 0 := by
              have h1 : α • e₁ - β • e₂ = α • e₁ + β • e₂ := by
                calc α • e₁ - β • e₂ = (s : Matrix _ _ K).mulVec w := by
                      rw [hw_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
                        hse₁, hse₂, smul_neg, ← sub_eq_add_neg]
                  _ = w := hsw
                  _ = α • e₁ + β • e₂ := hw_eq
              calc (2 * β) • e₂ = (α • e₁ + β • e₂) - (α • e₁ - β • e₂) := by
                    rw [two_mul, add_smul]; abel
                _ = 0 := sub_eq_zero.mpr h1.symm
            have hβ0 : β = 0 :=
              (mul_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right he₂)).resolve_left h2ne
            rw [hw_eq, hβ0, zero_smul, add_zero]
            exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          · intro hsw
            have hadd : (2 * α) • e₁ = 0 := by
              have h1 : α • e₁ - β • e₂ = -(α • e₁ + β • e₂) := by
                calc α • e₁ - β • e₂ = (s : Matrix _ _ K).mulVec w := by
                      rw [hw_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
                        hse₁, hse₂, smul_neg, ← sub_eq_add_neg]
                  _ = -w := hsw
                  _ = -(α • e₁ + β • e₂) := by rw [hw_eq]
              calc (2 * α) • e₁ = (α • e₁ - β • e₂) + (α • e₁ + β • e₂) := by
                    rw [two_mul, add_smul]; abel
                _ = 0 := by rw [h1, neg_add_cancel]
            have hα0 : α = 0 :=
              (mul_eq_zero.mp ((smul_eq_zero.mp hadd).resolve_right he₁)).resolve_left h2ne
            rw [hw_eq, hα0, zero_smul, zero_add]
            exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        rcases hpm with rfl | rfl
        · left
          constructor
          · have h1 := hge e₁ 1 (by simp [hse₁])
            simp only [mul_one, one_smul] at h1
            have hle : gl2MapLine g (K ∙ e₁) ≤ K ∙ e₁ := by
              rw [gl2MapLine_span_singleton, Submodule.span_le, Set.singleton_subset_iff]
              exact (hmem_eig _).1 h1
            exact Submodule.eq_of_le_of_finrank_eq hle (by rw [gl2MapLine_finrank])
          · have h2 := hge e₂ (-1) (by simp [hse₂])
            simp only [one_mul, neg_smul, one_smul] at h2
            have hle : gl2MapLine g (K ∙ e₂) ≤ K ∙ e₂ := by
              rw [gl2MapLine_span_singleton, Submodule.span_le, Set.singleton_subset_iff]
              exact (hmem_eig _).2 h2
            exact Submodule.eq_of_le_of_finrank_eq hle (by rw [gl2MapLine_finrank])
        · right
          constructor
          · have h1 := hge e₁ 1 (by simp [hse₁])
            simp only [mul_one, neg_smul, one_smul] at h1
            have hle : gl2MapLine g (K ∙ e₁) ≤ K ∙ e₂ := by
              rw [gl2MapLine_span_singleton, Submodule.span_le, Set.singleton_subset_iff]
              exact (hmem_eig _).2 h1
            exact Submodule.eq_of_le_of_finrank_eq hle
              (by rw [gl2MapLine_finrank, finrank_span_singleton he₁, finrank_span_singleton he₂])
          · have h2 := hge e₂ (-1) (by simp [hse₂])
            simp only [mul_neg_one, neg_neg, one_smul] at h2
            have hle : gl2MapLine g (K ∙ e₂) ≤ K ∙ e₁ := by
              rw [gl2MapLine_span_singleton, Submodule.span_le, Set.singleton_subset_iff]
              exact (hmem_eig _).1 h2
            exact Submodule.eq_of_le_of_finrank_eq hle
              (by rw [gl2MapLine_finrank, finrank_span_singleton he₁, finrank_span_singleton he₂])
  · -- Part 3: Lemma 4.1(2) SL₂(𝔽_p) ≤ conjProdSubgroup G s
    intro p _ hp2 G s hsl2 hsG hsq hdet
    have hchar : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]; exact hp2
    have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
    rcases inv_det_neg_one_eigenbasis hchar s hsq hdet with ⟨e₁, e₂, _, _, hse₁, hse₂, hPdet⟩
    let Pmat : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.of fun i j => ![e₁, e₂] j i
    let P : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat (by rw [hPdet]; exact one_ne_zero)
    have hP_sl2 : P ∈ sl2InGL2 (ZMod p) := by
      change Matrix.GeneralLinearGroup.det P = 1
      apply Units.ext
      exact hPdet
    have hP_G : P ∈ G := hsl2 hP_sl2
    have hconj_s : P⁻¹ * s * P = gl2SignInv := by
      rw [mul_assoc, inv_mul_eq_iff_eq_mul]
      apply Units.ext
      apply Matrix.ext_of_mulVec_single
      intro j
      change (s.val * Pmat).mulVec (Pi.single j 1) =
        (Pmat * (gl2SignInv : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)).val).mulVec (Pi.single j 1)
      fin_cases j
      · have hP0 : Pmat.mulVec (Pi.single (0 : Fin 2) 1) = e₁ := by
          ext i; simp [Pmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have hg0 : (gl2SignInv (K := ZMod p)).val.mulVec (Pi.single (0 : Fin 2) 1) =
            Pi.single (0 : Fin 2) 1 := by
          ext i; fin_cases i <;> simp [gl2SignInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        change s.val.mulVec (Pmat.mulVec (Pi.single (0 : Fin 2) 1)) =
          Pmat.mulVec ((gl2SignInv (K := ZMod p)).val.mulVec (Pi.single (0 : Fin 2) 1))
        rw [hP0, hse₁, hg0, hP0]
      · have hP1 : Pmat.mulVec (Pi.single (1 : Fin 2) 1) = e₂ := by
          ext i; simp [Pmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have hg1 : (gl2SignInv (K := ZMod p)).val.mulVec (Pi.single (1 : Fin 2) 1) =
            -(Pi.single (1 : Fin 2) 1) := by
          ext i; fin_cases i <;> simp [gl2SignInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        change s.val.mulVec (Pmat.mulVec (Pi.single (1 : Fin 2) 1)) =
          Pmat.mulVec ((gl2SignInv (K := ZMod p)).val.mulVec (Pi.single (1 : Fin 2) 1))
        rw [hP1, hse₂, hg1, Matrix.mulVec_neg, hP1]
    have hN_eq : conjProdSubgroup G gl2SignInv ≤ conjProdSubgroup G s := by
      rw [conjProdSubgroup, Subgroup.closure_le]
      rintro x ⟨a, ha, b, hb, rfl⟩
      rw [← hconj_s]
      refine Subgroup.subset_closure ⟨a * P⁻¹, G.mul_mem ha (G.inv_mem hP_G),
        b * P⁻¹, G.mul_mem hb (G.inv_mem hP_G), ?_⟩
      group
    refine le_trans ?_ hN_eq
    apply sl2_le_of_upper_lower
    · intro t
      let u := gl2Upper ((2 : ZMod p)⁻¹ * t)
      have huG : u ∈ G := hsl2 (gl2Upper_mem_sl2 _)
      have heq : gl2Upper t = (u * gl2SignInv * u⁻¹) * (1 * gl2SignInv * 1⁻¹) := by
        rw [one_mul, inv_one, mul_one, gl2Upper_inv]
        apply Units.ext
        change !![1, t; 0, 1] =
          !![1, (2 : ZMod p)⁻¹ * t; 0, 1] * !![1, 0; 0, -1] *
            !![1, -((2 : ZMod p)⁻¹ * t); 0, 1] * !![1, 0; 0, -1]
        ext i j
        simp only [mat2_mul_eq]
        fin_cases i <;> fin_cases j <;> simp
        · have h2t : (2 : ZMod p)⁻¹ * t + (2 : ZMod p)⁻¹ * t = (2 * (2 : ZMod p)⁻¹) * t := by ring
          rw [mul_inv_cancel₀ h2ne, one_mul] at h2t
          linear_combination -h2t
      rw [heq]
      exact Subgroup.subset_closure ⟨u, huG, 1, G.one_mem, rfl⟩
    · intro t
      let l := gl2Lower ((2 : ZMod p)⁻¹ * t)
      have hlG : l ∈ G := hsl2 (gl2Lower_mem_sl2 _)
      have heq : gl2Lower t = (l * gl2SignInv * l⁻¹) * (1 * gl2SignInv * 1⁻¹) := by
        rw [one_mul, inv_one, mul_one, gl2Lower_inv]
        apply Units.ext
        change !![1, 0; t, 1] =
          !![1, 0; (2 : ZMod p)⁻¹ * t, 1] * !![1, 0; 0, -1] *
            !![1, 0; -((2 : ZMod p)⁻¹ * t), 1] * !![1, 0; 0, -1]
        ext i j
        simp only [mat2_mul_eq]
        fin_cases i <;> fin_cases j <;> simp
        · have h2t : (2 : ZMod p)⁻¹ * t + (2 : ZMod p)⁻¹ * t = (2 * (2 : ZMod p)⁻¹) * t := by ring
          rw [mul_inv_cancel₀ h2ne, one_mul] at h2t
          linear_combination -h2t
      rw [heq]
      exact Subgroup.subset_closure ⟨l, hlG, 1, G.one_mem, rfl⟩
  · -- Part 4: Perfection of SL₂(𝔽_p) for p ≥ 5
    intro p _ hp5
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h2
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    have h3ne : (3 : ZMod p) ≠ 0 := by
      intro h3
      have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    apply le_antisymm
    · rw [Subgroup.commutator_le]
      intro a ha b hb
      change a * b * a⁻¹ * b⁻¹ ∈ sl2InGL2 (ZMod p)
      exact (sl2InGL2 (ZMod p)).mul_mem
        ((sl2InGL2 (ZMod p)).mul_mem ((sl2InGL2 (ZMod p)).mul_mem ha hb)
          ((sl2InGL2 (ZMod p)).inv_mem ha))
        ((sl2InGL2 (ZMod p)).inv_mem hb)
    · apply sl2_le_of_upper_lower
      · intro t
        let d := gl2Diag h2ne
        let u := gl2Upper ((3 : ZMod p)⁻¹ * t)
        have hcomm : gl2Upper t = ⁅d, u⁆ := by
          change gl2Upper t = d * u * d⁻¹ * u⁻¹
          rw [gl2Diag_inv, gl2Upper_inv]
          apply Units.ext
          simp only [Units.val_mul, d, u, gl2Diag, gl2Upper, inv_inv]
          ext i j
          simp only [mat2_mul_eq]
          fin_cases i <;> fin_cases j <;> simp [h2ne]
          · have h4 : (2 : ZMod p) * ((3 : ZMod p)⁻¹ * t) * 2 - (3 : ZMod p)⁻¹ * t =
                ((3 : ZMod p) * (3 : ZMod p)⁻¹) * t := by ring
            rw [mul_inv_cancel₀ h3ne, one_mul] at h4
            linear_combination -h4
        rw [hcomm]
        exact Subgroup.commutator_mem_commutator (gl2Diag_mem_sl2 h2ne) (gl2Upper_mem_sl2 _)
      · intro t
        let d := gl2Diag (inv_ne_zero h2ne)
        let l := gl2Lower ((3 : ZMod p)⁻¹ * t)
        have hcomm : gl2Lower t = ⁅d, l⁆ := by
          change gl2Lower t = d * l * d⁻¹ * l⁻¹
          rw [gl2Diag_inv, gl2Lower_inv]
          apply Units.ext
          simp only [Units.val_mul, d, l, gl2Diag, gl2Lower, inv_inv]
          ext i j
          simp only [mat2_mul_eq]
          fin_cases i <;> fin_cases j <;> simp [h2ne]
          · have h4 : (2 : ZMod p) * ((3 : ZMod p)⁻¹ * t) * 2 - (3 : ZMod p)⁻¹ * t =
                ((3 : ZMod p) * (3 : ZMod p)⁻¹) * t := by ring
            rw [mul_inv_cancel₀ h3ne, one_mul] at h4
            linear_combination -h4
        rw [hcomm]
        exact Subgroup.commutator_mem_commutator (gl2Diag_mem_sl2 (inv_ne_zero h2ne))
          (gl2Lower_mem_sl2 _)

end PermanentAutomorphy
