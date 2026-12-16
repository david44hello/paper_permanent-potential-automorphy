-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PermanentAutomorphy.Core
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

public section

/-!
# Unconditional Core Engine (§5.2, Lemma 5.1)

Complete proof of `lem_5_1_sym_power_irreducible_and_alternating`:
1. `symPowMat d` is a multiplicative matrix representation of `SL₂(𝔽_q)` on `K^{d+1}`.
2. For `d = 2k + 1` and prime `q > 2(d + 2)`, `Sym^d(K²)` is irreducible under `SL₂(𝔽_q)`
   (via Vandermonde extraction of root-group coefficients `U_r` and `L_r`).
3. The canonical bilinear pairing `symPowPairing d` is alternating, nondegenerate, and
   `SL₂(𝔽_q)`-invariant.
-/

namespace PermanentAutomorphy

open scoped BigOperators Matrix

/-! ### Part 1: Multiplicativity of `symPowMat` -/

private lemma symPowAlgHom_one {q : ℕ} {K : Type*} [Field K] [Algebra (ZMod q) K] :
    symPowAlgHom (K := K) (1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) =
      AlgHom.id K (MvPolynomial (Fin 2) K) := by
  apply MvPolynomial.algHom_ext
  intro r
  unfold symPowAlgHom
  rw [MvPolynomial.aeval_X, AlgHom.id_apply]
  fin_cases r <;> simp [Fin.sum_univ_two]

private lemma symPowAlgHom_mul {q : ℕ} {K : Type*} [Field K] [Algebra (ZMod q) K]
    (g h : Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) :
    symPowAlgHom (K := K) (g * h) =
      (symPowAlgHom (K := K) g).comp (symPowAlgHom (K := K) h) := by
  apply MvPolynomial.algHom_ext
  intro r
  simp only [symPowAlgHom, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_smul]
  have hmul : ((g * h).1 : Matrix (Fin 2) (Fin 2) (ZMod q)) = g.1 * h.1 := rfl
  rw [hmul, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, smul_add, smul_smul,
    add_smul]
  ring_nf

private noncomputable def symPowBasisPoly {K : Type*} [CommRing K] (d : ℕ) (j : Fin (d + 1)) :
    MvPolynomial (Fin 2) K :=
  (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (d - (j : ℕ)) *
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ (j : ℕ)

private lemma symPowBasisPoly_eq_monomial {K : Type*} [CommRing K] (d : ℕ) (j : Fin (d + 1)) :
    symPowBasisPoly (K := K) d j = MvPolynomial.monomial (symPowMonom d j) 1 := by
  unfold symPowBasisPoly symPowMonom
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]
  congr 1
  congr 1
  apply Finsupp.ext
  intro r
  fin_cases r <;> simp

private lemma symPowMonom_inj (d : ℕ) : Function.Injective (symPowMonom d) := by
  intro i j hij
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hij
  simp only [symPowMonom, Finsupp.equivFunOnFinite_symm_apply_apply,
    Matrix.cons_val_one] at h1
  exact Fin.ext h1

private lemma symPowBasisPoly_coeff {K : Type*} [CommRing K] (d : ℕ) (i j : Fin (d + 1)) :
    (symPowBasisPoly (K := K) d j).coeff (symPowMonom d i) = if i = j then 1 else 0 := by
  rw [symPowBasisPoly_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : symPowMonom d j ≠ symPowMonom d i := fun h => hij (symPowMonom_inj d h).symm
    simp [hij, hne]

private lemma symPowAlgHom_basis_expand {q : ℕ} {K : Type*} [Field K] [Algebra (ZMod q) K]
    (d : ℕ) (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) (j : Fin (d + 1)) :
    symPowAlgHom (K := K) g (symPowBasisPoly d j) =
      ∑ i : Fin (d + 1), (symPowMat (K := K) d g i j) • symPowBasisPoly d i := by
  have hhom : MvPolynomial.IsHomogeneous (symPowAlgHom (K := K) g (symPowBasisPoly d j)) d := by
    unfold symPowBasisPoly
    rw [map_mul, map_pow, map_pow]
    have hX : ∀ r : Fin 2,
        MvPolynomial.IsHomogeneous (symPowAlgHom (K := K) g (MvPolynomial.X r)) 1 := by
      intro r
      unfold symPowAlgHom
      rw [MvPolynomial.aeval_X, Fin.sum_univ_two, MvPolynomial.smul_eq_C_mul,
        MvPolynomial.smul_eq_C_mul]
      have h0 : MvPolynomial.IsHomogeneous
          (MvPolynomial.C (algebraMap (ZMod q) K (g.1 0 r)) *
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)) 1 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 2) _).mul
          (MvPolynomial.isHomogeneous_X K (0 : Fin 2))
      have h1 : MvPolynomial.IsHomogeneous
          (MvPolynomial.C (algebraMap (ZMod q) K (g.1 1 r)) *
            (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)) 1 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 2) _).mul
          (MvPolynomial.isHomogeneous_X K (1 : Fin 2))
      exact h0.add h1
    have h1 := ((hX 0).pow (d - (j : ℕ))).mul ((hX 1).pow (j : ℕ))
    simp only [one_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.isLt)] at h1
    exact h1
  ext m
  rw [MvPolynomial.coeff_sum]
  have hrhs_eq : ∀ i : Fin (d + 1),
      (symPowMat (K := K) d g i j • symPowBasisPoly d i).coeff m =
        if symPowMonom d i = m then symPowMat (K := K) d g i j else 0 := by
    intro i
    rw [MvPolynomial.coeff_smul, symPowBasisPoly_eq_monomial, MvPolynomial.coeff_monomial,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp_rw [hrhs_eq]
  by_cases hm : m 0 + m 1 = d
  · have hm1 : m 1 < d + 1 := by omega
    let i₀ : Fin (d + 1) := ⟨m 1, hm1⟩
    have hmeq : m = symPowMonom d i₀ := by
      apply Finsupp.ext
      intro r
      fin_cases r
      · simp [symPowMonom, i₀]; omega
      · simp [symPowMonom, i₀]
    rw [hmeq]
    rw [Finset.sum_eq_single i₀]
    · simp [symPowMat, symPowBasisPoly]
    · intro i _ hi
      have hne : symPowMonom d i ≠ symPowMonom d i₀ := fun h => hi (symPowMonom_inj d h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · have hzero_lhs : (symPowAlgHom (K := K) g (symPowBasisPoly d j)).coeff m = 0 := by
      by_contra hne
      have hd : m.sum (fun _ e => e) = d := by
        simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using hhom hne
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hd
      exact hm hd
    rw [hzero_lhs]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hne : symPowMonom d i ≠ m := by
      intro heq
      apply hm
      rw [← heq]
      simp only [symPowMonom, Finsupp.equivFunOnFinite_symm_apply_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    simp [hne]

private lemma symPowMat_one {q : ℕ} {K : Type*} [Field K] [Algebra (ZMod q) K] (d : ℕ) :
    symPowMat (K := K) d (1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) = 1 := by
  ext i j
  change (symPowAlgHom (K := K) 1 (symPowBasisPoly d j)).coeff (symPowMonom d i) =
    (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) i j
  rw [symPowAlgHom_one, AlgHom.id_apply, symPowBasisPoly_coeff, Matrix.one_apply]

private lemma symPowMat_mul {q : ℕ} {K : Type*} [Field K] [Algebra (ZMod q) K] (d : ℕ)
    (g h : Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) :
    symPowMat (K := K) d (g * h) = symPowMat (K := K) d g * symPowMat (K := K) d h := by
  ext i j
  change (symPowAlgHom (K := K) (g * h) (symPowBasisPoly d j)).coeff (symPowMonom d i) =
    (symPowMat (K := K) d g * symPowMat (K := K) d h) i j
  rw [symPowAlgHom_mul, AlgHom.comp_apply, symPowAlgHom_basis_expand d h j, map_sum,
    MvPolynomial.coeff_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
  rfl

/-! ### Explicit `SL₂(𝔽_q)` Generators `u(t)`, `l(t)`, `w` and Their Action on `Sym^d` -/

private def sl2U {q : ℕ} (t : ZMod q) : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) :=
  ⟨!![1, t; 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩

private def sl2L {q : ℕ} (t : ZMod q) : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) :=
  ⟨!![1, 0; t, 1], by rw [Matrix.det_fin_two_of]; ring⟩

private def sl2W (q : ℕ) : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) :=
  ⟨!![0, 1; -1, 0], by rw [Matrix.det_fin_two_of]; ring⟩

private lemma sl2Diag_elem {q : ℕ} [Fact (Nat.Prime q)] {a : ZMod q} (ha : a ≠ 0) :
    (⟨!![a, 0; 0, a⁻¹], by rw [Matrix.det_fin_two_of]; simp [ha]⟩ :
      Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) =
    (sl2U a * sl2L (-a⁻¹) * sl2U a) * (sl2U (-1) * sl2L 1 * sl2U (-1)) := by
  apply Subtype.ext
  change !![a, 0; 0, a⁻¹] =
    (!![1, a; 0, 1] * !![1, 0; -a⁻¹, 1] * !![1, a; 0, 1]) *
      (!![1, -1; 0, 1] * !![1, 0; 1, 1] * !![1, -1; 0, 1])
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [ha]

private lemma sl2L_eq_conj_sl2U {q : ℕ} (t : ZMod q) :
    sl2L t = sl2W q * sl2U (-t) * (sl2W q)⁻¹ := by
  have hWinv : (sl2W q)⁻¹ = ⟨!![0, -1; 1, 0], by rw [Matrix.det_fin_two_of]; ring⟩ := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change !![(0 : ZMod q), 1; -1, 0] * !![0, -1; 1, 0] = 1
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  rw [hWinv]
  apply Subtype.ext
  change !![(1 : ZMod q), 0; t, 1] = !![0, 1; -1, 0] * !![1, -t; 0, 1] * !![0, -1; 1, 0]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

private lemma sl2_gen_by_U_W {q : ℕ} [Fact (Nat.Prime q)]
    (P : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) → Prop)
    (_h1 : P 1)
    (hmul : ∀ g h, P g → P h → P (g * h))
    (hU : ∀ t : ZMod q, P (sl2U t))
    (hW : P (sl2W q)) :
    ∀ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod q), P g := by
  have hW_inv : (sl2W q)⁻¹ = sl2W q * sl2W q * sl2W q := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change !![(0 : ZMod q), 1; -1, 0] *
        (!![0, 1; -1, 0] * !![0, 1; -1, 0] * !![0, 1; -1, 0]) = 1
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  have hWinvP : P (sl2W q)⁻¹ := by
    rw [hW_inv]; exact hmul _ _ (hmul _ _ hW hW) hW
  have hL : ∀ t : ZMod q, P (sl2L t) := by
    intro t
    rw [sl2L_eq_conj_sl2U]
    exact hmul _ _ (hmul _ _ hW (hU (-t))) hWinvP
  have hD : ∀ {a : ZMod q} (ha : a ≠ 0),
      P ⟨!![a, 0; 0, a⁻¹], by rw [Matrix.det_fin_two_of]; simp [ha]⟩ := by
    intro a ha
    rw [sl2Diag_elem ha]
    exact hmul _ _ (hmul _ _ (hmul _ _ (hU _) (hL _)) (hU _))
      (hmul _ _ (hmul _ _ (hU _) (hL _)) (hU _))
  have hcase_nz : ∀ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod q), g.1 0 0 ≠ 0 → P g := by
    intro g ha
    have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      have hd := g.2
      rwa [Matrix.det_fin_two] at hd
    let a := g.1 0 0
    let b := g.1 0 1
    let c := g.1 1 0
    have hfac : g = sl2L (c * a⁻¹) *
        ⟨!![a, 0; 0, a⁻¹], by rw [Matrix.det_fin_two_of]; simp [a, ha]⟩ * sl2U (a⁻¹ * b) := by
      apply Subtype.ext
      change g.1 = !![1, 0; c * a⁻¹, 1] * !![a, 0; 0, a⁻¹] * !![1, a⁻¹ * b; 0, 1]
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [a, b, c]
      · field_simp [ha]
      · field_simp [ha]
      · field_simp [ha]
        linear_combination hdet
    rw [hfac]
    exact hmul _ _ (hmul _ _ (hL _) (hD ha)) (hU _)
  intro g
  by_cases ha : g.1 0 0 ≠ 0
  · exact hcase_nz g ha
  · push Not at ha
    have hc : g.1 1 0 ≠ 0 := by
      have hd := g.2
      rw [Matrix.det_fin_two, ha, zero_mul, zero_sub] at hd
      intro hc0
      rw [hc0, mul_zero, neg_zero] at hd
      exact zero_ne_one hd
    have hnz : (sl2U (1 : ZMod q) * g).1 0 0 ≠ 0 := by
      change (!![(1 : ZMod q), 1; 0, 1] * g.1) 0 0 ≠ 0
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp [ha, hc]
    have hUinv : (sl2U (1 : ZMod q))⁻¹ = sl2U (-1) := by
      apply inv_eq_of_mul_eq_one_right
      apply Subtype.ext
      change !![(1 : ZMod q), 1; 0, 1] * !![1, -1; 0, 1] = 1
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp
    have hg : g = sl2U (-1) * (sl2U 1 * g) := by
      rw [← hUinv, inv_mul_cancel_left]
    rw [hg]
    exact hmul _ _ (hU (-1)) (hcase_nz _ hnz)

private lemma symPowMat_sl2U {q : ℕ} {K : Type*} [Field K] [Algebra (ZMod q) K]
    (d : ℕ) (t : ZMod q) (i j : Fin (d + 1)) :
    symPowMat (K := K) d (sl2U t) i j =
      if (i : ℕ) ≤ (j : ℕ) then
        (Nat.choose (j : ℕ) (i : ℕ) : K) * (algebraMap (ZMod q) K t) ^ ((j : ℕ) - (i : ℕ))
      else 0 := by
  let tK : K := algebraMap (ZMod q) K t
  have hpoly : symPowAlgHom (K := K) (sl2U t) (symPowBasisPoly d j) =
      ∑ r ∈ Finset.range ((j : ℕ) + 1),
        ((Nat.choose (j : ℕ) r : K) * tK ^ ((j : ℕ) - r)) •
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![d - r, r]) (1 : K) := by
    unfold symPowBasisPoly symPowAlgHom
    rw [map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [sl2U, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      map_one, map_zero, one_smul, zero_smul, add_zero]
    rw [add_comm (tK • MvPolynomial.X 0), add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hrj : r ≤ (j : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hjd : (j : ℕ) ≤ d := Nat.lt_succ_iff.mp j.isLt
    rw [smul_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial]
    have hnat : ((Nat.choose (j : ℕ) r : ℕ) : MvPolynomial (Fin 2) K) =
        MvPolynomial.C (Nat.choose (j : ℕ) r : K) := by simp
    rw [hnat]
    simp only [MvPolynomial.smul_eq_C_mul]
    calc MvPolynomial.monomial (Finsupp.single 0 (d - (j : ℕ))) 1 *
          (MvPolynomial.monomial (Finsupp.single 1 r) 1 *
            (MvPolynomial.C (tK ^ ((j : ℕ) - r)) *
              MvPolynomial.monomial (Finsupp.single 0 ((j : ℕ) - r)) 1) *
            MvPolynomial.C (Nat.choose (j : ℕ) r : K))
        = MvPolynomial.C ((Nat.choose (j : ℕ) r : K) * tK ^ ((j : ℕ) - r)) *
          (MvPolynomial.monomial (Finsupp.single 0 (d - (j : ℕ))) 1 *
            MvPolynomial.monomial (Finsupp.single 1 r) 1 *
            MvPolynomial.monomial (Finsupp.single 0 ((j : ℕ) - r)) 1) := by
          rw [map_mul]; ring
      _ = MvPolynomial.C ((Nat.choose (j : ℕ) r : K) * tK ^ ((j : ℕ) - r)) *
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![d - r, r]) 1 := by
          rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
          congr 3
          apply Finsupp.ext
          intro s
          fin_cases s
          · simp; omega
          · simp
  change (symPowAlgHom (K := K) (sl2U t) (symPowBasisPoly d j)).coeff (symPowMonom d i) = _
  rw [hpoly, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · simp only [hij, ↓reduceIte]
    rw [Finset.sum_eq_single (i : ℕ)]
    · simp [symPowMonom, tK]
    · intro r hr hri
      have hne : (Finsupp.equivFunOnFinite.symm ![d - r, r] : Fin 2 →₀ ℕ) ≠ symPowMonom d i := by
        intro heq
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp [symPowMonom] at h1
        exact hri h1
      simp [hne]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hij)) h
  · simp only [hij, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro r hr
    have hrj : r ≤ (j : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hne : (Finsupp.equivFunOnFinite.symm ![d - r, r] : Fin 2 →₀ ℕ) ≠ symPowMonom d i := by
      intro heq
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
      simp [symPowMonom] at h1
      omega
    simp [hne]

private lemma symPowMat_sl2L {q : ℕ} {K : Type*} [Field K] [Algebra (ZMod q) K]
    (d : ℕ) (t : ZMod q) (i j : Fin (d + 1)) :
    symPowMat (K := K) d (sl2L t) i j =
      if (j : ℕ) ≤ (i : ℕ) then
        (Nat.choose (d - (j : ℕ)) ((i : ℕ) - (j : ℕ)) : K) *
          (algebraMap (ZMod q) K t) ^ ((i : ℕ) - (j : ℕ))
      else 0 := by
  let tK : K := algebraMap (ZMod q) K t
  have hpoly : symPowAlgHom (K := K) (sl2L t) (symPowBasisPoly d j) =
      ∑ r ∈ Finset.range (d - (j : ℕ) + 1),
        ((Nat.choose (d - (j : ℕ)) r : K) * tK ^ r) •
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm ![d - (j : ℕ) - r, (j : ℕ) + r]) (1 : K) := by
    unfold symPowBasisPoly symPowAlgHom
    rw [map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [sl2L, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      map_one, map_zero, one_smul, zero_smul, zero_add]
    rw [add_comm (MvPolynomial.X 0), add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r hr
    have hrj : r ≤ d - (j : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [smul_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial]
    have hnat : ((Nat.choose (d - (j : ℕ)) r : ℕ) : MvPolynomial (Fin 2) K) =
        MvPolynomial.C (Nat.choose (d - (j : ℕ)) r : K) := by simp
    rw [hnat]
    simp only [MvPolynomial.smul_eq_C_mul]
    calc MvPolynomial.C (tK ^ r) * MvPolynomial.monomial (Finsupp.single 1 r) 1 *
          MvPolynomial.monomial (Finsupp.single 0 (d - (j : ℕ) - r)) 1 *
          MvPolynomial.C (Nat.choose (d - (j : ℕ)) r : K) *
          MvPolynomial.monomial (Finsupp.single 1 (j : ℕ)) 1
        = MvPolynomial.C ((Nat.choose (d - (j : ℕ)) r : K) * tK ^ r) *
          (MvPolynomial.monomial (Finsupp.single 1 r) 1 *
            MvPolynomial.monomial (Finsupp.single 0 (d - (j : ℕ) - r)) 1 *
            MvPolynomial.monomial (Finsupp.single 1 (j : ℕ)) 1) := by
          rw [map_mul]; ring
      _ = MvPolynomial.C ((Nat.choose (d - (j : ℕ)) r : K) * tK ^ r) *
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![d - (j : ℕ) - r, (j : ℕ) + r]) 1 := by
          rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
          congr 3
          apply Finsupp.ext
          intro s
          fin_cases s
          · simp
          · simp; omega
  change (symPowAlgHom (K := K) (sl2L t) (symPowBasisPoly d j)).coeff (symPowMonom d i) = _
  rw [hpoly, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  by_cases hji : (j : ℕ) ≤ (i : ℕ)
  · simp only [hji, ↓reduceIte]
    have hlt : (i : ℕ) - (j : ℕ) < d - (j : ℕ) + 1 := by omega
    rw [Finset.sum_eq_single ((i : ℕ) - (j : ℕ))]
    · have hmon : (Finsupp.equivFunOnFinite.symm
          ![d - (j : ℕ) - ((i : ℕ) - (j : ℕ)), (j : ℕ) + ((i : ℕ) - (j : ℕ))] : Fin 2 →₀ ℕ) =
          symPowMonom d i := by
        ext s; fin_cases s <;> simp [symPowMonom] <;> omega
      simp [hmon, tK]
    · intro r _ hri
      have hne : (Finsupp.equivFunOnFinite.symm ![d - (j : ℕ) - r, (j : ℕ) + r] : Fin 2 →₀ ℕ) ≠
          symPowMonom d i := by
        intro heq
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp [symPowMonom] at h1
        omega
      simp [hne]
    · intro h; exact absurd (Finset.mem_range.mpr hlt) h
  · simp only [hji, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro r _
    have hne : (Finsupp.equivFunOnFinite.symm ![d - (j : ℕ) - r, (j : ℕ) + r] : Fin 2 →₀ ℕ) ≠
        symPowMonom d i := by
      intro heq
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
      simp [symPowMonom] at h1
      omega
    simp [hne]

private lemma symPowMat_sl2W {q : ℕ} {K : Type*} [Field K] [Algebra (ZMod q) K]
    (d : ℕ) (i j : Fin (d + 1)) :
    symPowMat (K := K) d (sl2W q) i j =
      if (i : ℕ) + (j : ℕ) = d then (-1 : K) ^ (d - (j : ℕ)) else 0 := by
  have hpoly : symPowAlgHom (K := K) (sl2W q) (symPowBasisPoly d j) =
      (-1 : K) ^ (d - (j : ℕ)) •
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm ![(j : ℕ), d - (j : ℕ)]) (1 : K) := by
    have hW00 : (sl2W q).1 0 0 = 0 := rfl
    have hW10 : (sl2W q).1 1 0 = -1 := rfl
    have hW01 : (sl2W q).1 0 1 = 1 := rfl
    have hW11 : (sl2W q).1 1 1 = 0 := rfl
    unfold symPowBasisPoly symPowAlgHom
    rw [map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      Fin.sum_univ_two, Fin.sum_univ_two, hW00, hW10, hW01, hW11]
    simp only [map_zero, map_one, map_neg, zero_smul, one_smul, zero_add, add_zero,
      smul_pow, smul_mul_assoc, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
    congr 3
    apply Finsupp.ext
    intro s
    fin_cases s <;> simp
  change (symPowAlgHom (K := K) (sl2W q) (symPowBasisPoly d j)).coeff (symPowMonom d i) = _
  rw [hpoly, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  by_cases hij : (i : ℕ) + (j : ℕ) = d
  · simp only [hij, ↓reduceIte]
    have hmon : (Finsupp.equivFunOnFinite.symm ![(j : ℕ), d - (j : ℕ)] : Fin 2 →₀ ℕ) =
        symPowMonom d i := by
      ext s; fin_cases s <;> simp [symPowMonom] <;> omega
    simp [hmon]
  · simp only [hij, ↓reduceIte]
    have hne : (Finsupp.equivFunOnFinite.symm ![(j : ℕ), d - (j : ℕ)] : Fin 2 →₀ ℕ) ≠
        symPowMonom d i := by
      intro heq
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
      simp [symPowMonom] at h0
      omega
    simp [hne]

/-! ### Part 2: Vandermonde Extraction and Irreducibility -/

private lemma cast_ne_zero_of_lt_prime {q : ℕ} [Fact (Nat.Prime q)]
    {K : Type*} [Field K] [Algebra (ZMod q) K] {n : ℕ} (hn0 : 0 < n) (hnq : n < q) :
    (n : K) ≠ 0 := by
  have hZ : (n : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ n := (ZMod.natCast_eq_zero_iff n q).mp h0
    have hle := Nat.le_of_dvd hn0 hdvd
    omega
  intro hK
  apply hZ
  have h1 : algebraMap (ZMod q) K (n : ZMod q) = 0 := by simpa using hK
  exact (RingHom.injective (algebraMap (ZMod q) K)) (by rwa [map_zero])

private lemma choose_ne_zero_of_lt_prime {q : ℕ} [Fact (Nat.Prime q)]
    {K : Type*} [Field K] [Algebra (ZMod q) K] {d r : ℕ} (hr : r ≤ d) (hdq : d < q) :
    (Nat.choose d r : K) ≠ 0 := by
  have hndvd : ¬ (q ∣ Nat.choose d r) := by
    intro hdvd
    have hfac : Nat.choose d r * (Nat.factorial r * Nat.factorial (d - r)) = Nat.factorial d := by
      have h := Nat.choose_mul_factorial_mul_factorial hr
      linarith
    have hqfac : q ∣ Nat.factorial d := by
      rw [← hfac]; exact dvd_mul_of_dvd_left hdvd _
    have hle := (Nat.Prime.dvd_factorial (Fact.out : Nat.Prime q)).mp hqfac
    omega
  have hZ : (Nat.choose d r : ZMod q) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff _ q).mp h0)
  intro hK
  apply hZ
  have h1 : algebraMap (ZMod q) K (Nat.choose d r : ZMod q) = 0 := by simpa using hK
  exact (RingHom.injective (algebraMap (ZMod q) K)) (by rwa [map_zero])

private lemma vandermonde_extract {q : ℕ} [Fact (Nat.Prime q)]
    {K : Type*} [Field K] [Algebra (ZMod q) K] {d : ℕ} (hdq : d < q)
    (W : Submodule K (Fin (d + 1) → K))
    (c : Fin (d + 1) → (Fin (d + 1) → K))
    (hmem : ∀ t : Fin (d + 1), (∑ r : Fin (d + 1), ((t : ℕ) : K) ^ (r : ℕ) • c r) ∈ W) :
    ∀ r : Fin (d + 1), c r ∈ W := by
  let x : Fin (d + 1) → K := fun t => ((t : ℕ) : K)
  let V : Matrix (Fin (d + 1)) (Fin (d + 1)) K := Matrix.vandermonde x
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [Finset.mem_Ioi] at hj
    have hsub : x j - x i = (((j : ℕ) - (i : ℕ) : ℕ) : K) := by
      simp only [x]
      rw [Nat.cast_sub (le_of_lt hj)]
    rw [hsub]
    exact cast_ne_zero_of_lt_prime (q := q) (Nat.sub_pos_of_lt hj) (by omega)
  let _ : Invertible V := Matrix.invertibleOfIsUnitDet V (isUnit_iff_ne_zero.mpr hdet)
  intro r
  have hcomb : c r = ∑ t : Fin (d + 1), (⅟V r t) •
      (∑ s : Fin (d + 1), ((t : ℕ) : K) ^ (s : ℕ) • c s) := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single r]
    · have h1 : (⅟V * V) r r = 1 := by rw [invOf_mul_self]; simp
      rw [Matrix.mul_apply] at h1
      calc c r i = 1 * c r i := (one_mul _).symm
        _ = (∑ t : Fin (d + 1), ⅟V r t * V t r) * c r i := by rw [h1]
        _ = ∑ t : Fin (d + 1), ⅟V r t * (V t r * c r i) := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; ring
    · intro s _ hsr
      have h0 : (⅟V * V) r s = 0 := by rw [invOf_mul_self]; simp [hsr.symm]
      rw [Matrix.mul_apply] at h0
      calc ∑ t : Fin (d + 1), ⅟V r t * (((t : ℕ) : K) ^ (s : ℕ) * c s i)
          = (∑ t : Fin (d + 1), ⅟V r t * V t s) * c s i := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; simp [V, Matrix.vandermonde]; ring
        _ = 0 * c s i := by rw [h0]
        _ = 0 := zero_mul _
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [hcomb]
  exact W.sum_mem (fun t _ => W.smul_mem _ (hmem t))

/-! ### Part 3: Pairing Identities and `SL₂`-Invariance -/

private lemma symPowPairing_alt {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (k : ℕ)
    (x : Fin (2 * k + 1 + 1) → K) :
    symPowPairing (2 * k + 1) x x = 0 := by
  let d := 2 * k + 1
  have hrev : symPowPairing d x x = -symPowPairing d x x := by
    unfold symPowPairing
    rw [← Finset.sum_neg_distrib]
    refine Equiv.sum_comp (Fin.revPerm (n := d + 1))
      (fun i : Fin (d + 1) => (-1 : K) ^ (i : ℕ) * ((Nat.choose d (i : ℕ) : K)⁻¹) *
        x i * x ⟨d - (i : ℕ), Nat.lt_succ_of_le (Nat.sub_le d i)⟩) |>.symm.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    have hri : (Fin.revPerm i : ℕ) = d - (i : ℕ) := by simp [Fin.revPerm, Fin.val_rev]
    have hrr : d - (Fin.revPerm i : ℕ) = (i : ℕ) := by omega
    have hch : Nat.choose d (d - (i : ℕ)) = Nat.choose d (i : ℕ) :=
      Nat.choose_symm (Nat.lt_succ_iff.mp i.isLt)
    have hsign : (-1 : K) ^ (d - (i : ℕ)) = -((-1 : K) ^ (i : ℕ)) := by
      have hodd : Odd d := ⟨k, rfl⟩
      have h1 : (-1 : K) ^ (d - (i : ℕ)) * (-1 : K) ^ (i : ℕ) = -1 := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp i.isLt)]
        exact hodd.neg_one_pow
      have h2' : (-1 : K) ^ (i : ℕ) * (-1 : K) ^ (i : ℕ) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : K) ^ (d - (i : ℕ))
          = (-1 : K) ^ (d - (i : ℕ)) * ((-1 : K) ^ (i : ℕ) * (-1 : K) ^ (i : ℕ)) := by
            rw [h2', mul_one]
        _ = ((-1 : K) ^ (d - (i : ℕ)) * (-1 : K) ^ (i : ℕ)) * (-1 : K) ^ (i : ℕ) := by ring
        _ = (-1) * (-1 : K) ^ (i : ℕ) := by rw [h1]
        _ = -((-1 : K) ^ (i : ℕ)) := by ring
    have hfin1 : (⟨d - (Fin.revPerm i : ℕ), Nat.lt_succ_of_le (Nat.sub_le d _)⟩ : Fin (d + 1)) = i :=
      Fin.ext hrr
    have hfin2 : Fin.revPerm i = ⟨d - (i : ℕ), Nat.lt_succ_of_le (Nat.sub_le d i)⟩ :=
      Fin.ext hri
    rw [hfin1, hri, hch, hsign, ← hfin2]
    ring
  have h2x : (2 : K) * symPowPairing d x x = 0 := by
    calc (2 : K) * symPowPairing d x x = symPowPairing d x x + symPowPairing d x x := two_mul _
      _ = symPowPairing d x x + (-symPowPairing d x x) := by nth_rw 2 [hrev]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2x).resolve_left h2

private lemma symPowPairing_bilin {K : Type*} [Field K] (d : ℕ)
    (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hbasis : ∀ a b : Fin (d + 1),
      symPowPairing d (g.mulVec (Pi.single a 1)) (g.mulVec (Pi.single b 1)) =
        symPowPairing d (Pi.single a 1) (Pi.single b 1)) :
    ∀ x y : Fin (d + 1) → K, symPowPairing d (g.mulVec x) (g.mulVec y) = symPowPairing d x y := by
  have haddL : ∀ (u₁ u₂ v : Fin (d + 1) → K),
      symPowPairing d (u₁ + u₂) v = symPowPairing d u₁ v + symPowPairing d u₂ v := by
    intro u₁ u₂ v; unfold symPowPairing; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; simp only [Pi.add_apply]; ring
  have haddR : ∀ (u v₁ v₂ : Fin (d + 1) → K),
      symPowPairing d u (v₁ + v₂) = symPowPairing d u v₁ + symPowPairing d u v₂ := by
    intro u v₁ v₂; unfold symPowPairing; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; simp only [Pi.add_apply]; ring
  have hsmulL : ∀ (c : K) (u v : Fin (d + 1) → K),
      symPowPairing d (c • u) v = c * symPowPairing d u v := by
    intro c u v; unfold symPowPairing; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hsmulR : ∀ (c : K) (u v : Fin (d + 1) → K),
      symPowPairing d u (c • v) = c * symPowPairing d u v := by
    intro c u v; unfold symPowPairing; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hsumL : ∀ (s : Finset (Fin (d + 1))) (f : Fin (d + 1) → Fin (d + 1) → K) (v : Fin (d + 1) → K),
      symPowPairing d (∑ a ∈ s, f a) v = ∑ a ∈ s, symPowPairing d (f a) v := by
    intro s f v
    induction s using Finset.cons_induction with
    | empty => simp [symPowPairing]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, haddL, ih]
  have hsumR : ∀ (s : Finset (Fin (d + 1))) (u : Fin (d + 1) → K) (f : Fin (d + 1) → Fin (d + 1) → K),
      symPowPairing d u (∑ b ∈ s, f b) = ∑ b ∈ s, symPowPairing d u (f b) := by
    intro s u f
    induction s using Finset.cons_induction with
    | empty => simp [symPowPairing]
    | cons b s hb ih => rw [Finset.sum_cons, Finset.sum_cons, haddR, ih]
  have hexpand : ∀ v : Fin (d + 1) → K, v = ∑ a : Fin (d + 1), v a • Pi.single a (1 : K) := by
    intro v; ext i; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  intro x y
  conv_lhs => rw [hexpand x, hexpand y]
  conv_rhs => rw [hexpand x, hexpand y]
  simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul, hsumL, hsumR, hsmulL, hsmulR, hbasis]

private lemma symPowPairing_single {K : Type*} [Field K] (d : ℕ) (a b : Fin (d + 1)) :
    symPowPairing d (Pi.single a (1 : K)) (Pi.single b (1 : K)) =
      if (a : ℕ) + (b : ℕ) = d then (-1 : K) ^ (a : ℕ) * (Nat.choose d (a : ℕ) : K)⁻¹ else 0 := by
  unfold symPowPairing
  rw [Finset.sum_eq_single a]
  · simp only [Pi.single_eq_same, mul_one, Pi.single_apply]
    by_cases hab : (a : ℕ) + (b : ℕ) = d
    · have hfeq : (⟨d - (a : ℕ), Nat.lt_succ_of_le (Nat.sub_le d a)⟩ : Fin (d + 1)) = b :=
        Fin.ext (by change d - (a : ℕ) = (b : ℕ); omega)
      simp [hab, hfeq]
    · have hfne : (⟨d - (a : ℕ), Nat.lt_succ_of_le (Nat.sub_le d a)⟩ : Fin (d + 1)) ≠ b := by
        intro h; apply hab
        have hv : d - (a : ℕ) = (b : ℕ) := congrArg Fin.val h
        omega
      simp [hab, hfne]
  · intro i _ hia
    simp [Pi.single_eq_of_ne hia]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma choose_ratio_identity {q : ℕ} [Fact (Nat.Prime q)]
    {K : Type*} [Field K] [Algebra (ZMod q) K] {d a b i : ℕ}
    (hdq : d < q) (had : a ≤ d) (hbd : b ≤ d) (hia : i ≤ a) (hib : d - i ≤ b) (hid : i ≤ d) :
    ((Nat.choose a i : K) * (Nat.choose b (d - i) : K)) * (Nat.choose d i : K)⁻¹ =
      ((Nat.factorial a : K) * (Nat.factorial b : K) *
        ((Nat.factorial d : K) * (Nat.factorial (a + b - d) : K))⁻¹) *
        (Nat.choose (a + b - d) (a - i) : K) := by
  have hfac_ne : ∀ n ≤ d, (Nat.factorial n : K) ≠ 0 := by
    intro n hnd
    have hndvd : ¬ (q ∣ Nat.factorial n) := by
      intro h
      have := (Nat.Prime.dvd_factorial (Fact.out : Nat.Prime q)).mp h
      omega
    intro hK
    apply hndvd
    have hZ : (Nat.factorial n : ZMod q) = 0 :=
      (RingHom.injective (algebraMap (ZMod q) K)) (by simpa using hK)
    exact (ZMod.natCast_eq_zero_iff _ q).mp hZ
  have habd_le : a + b - d ≤ d := by omega
  have h_choose_eq : ∀ n r : ℕ, r ≤ n → n ≤ d →
      (Nat.choose n r : K) =
        (Nat.factorial n : K) * ((Nat.factorial r : K) * (Nat.factorial (n - r) : K))⁻¹ := by
    intro n r hrn hnd
    have hmul : (Nat.choose n r : K) * ((Nat.factorial r : K) * (Nat.factorial (n - r) : K)) =
        (Nat.factorial n : K) := by
      have hnat : Nat.choose n r * (Nat.factorial r * Nat.factorial (n - r)) = Nat.factorial n := by
        linarith [Nat.choose_mul_factorial_mul_factorial hrn]
      rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
    have hden : (Nat.factorial r : K) * (Nat.factorial (n - r) : K) ≠ 0 :=
      mul_ne_zero (hfac_ne r (le_trans hrn hnd)) (hfac_ne (n - r) (by omega))
    exact (eq_mul_inv_iff_mul_eq₀ hden).mpr hmul
  rw [h_choose_eq a i hia had, h_choose_eq b (d - i) hib hbd, h_choose_eq d i hid le_rfl,
    h_choose_eq (a + b - d) (a - i) (by omega) habd_le]
  have hsub_eq : a + b - d - (a - i) = b - (d - i) := by omega
  rw [hsub_eq]
  have hfa : (Nat.factorial a : K) ≠ 0 := hfac_ne a had
  have hfb : (Nat.factorial b : K) ≠ 0 := hfac_ne b hbd
  have hfd : (Nat.factorial d : K) ≠ 0 := hfac_ne d le_rfl
  have hfi : (Nat.factorial i : K) ≠ 0 := hfac_ne i hid
  have hfdi : (Nat.factorial (d - i) : K) ≠ 0 := hfac_ne (d - i) (by omega)
  have hfai : (Nat.factorial (a - i) : K) ≠ 0 := hfac_ne (a - i) (by omega)
  have hfbdi : (Nat.factorial (b - (d - i)) : K) ≠ 0 := hfac_ne (b - (d - i)) (by omega)
  have hfabd : (Nat.factorial (a + b - d) : K) ≠ 0 := hfac_ne (a + b - d) habd_le
  field_simp [hfa, hfb, hfd, hfi, hfdi, hfai, hfbdi, hfabd]

private lemma symPowPairing_inv_sl2U {q : ℕ} [Fact (Nat.Prime q)]
    {K : Type*} [Field K] [Algebra (ZMod q) K] {d : ℕ} (hdq : d < q) (t : ZMod q)
    (a b : Fin (d + 1)) :
    symPowPairing d
      ((symPowMat (K := K) d (sl2U t)).mulVec (Pi.single a 1))
      ((symPowMat (K := K) d (sl2U t)).mulVec (Pi.single b 1)) =
    symPowPairing d (Pi.single a 1) (Pi.single b 1) := by
  let tK : K := algebraMap (ZMod q) K t
  have hmulU : ∀ (c i : Fin (d + 1)),
      ((symPowMat (K := K) d (sl2U t)).mulVec (Pi.single c 1)) i =
        if (i : ℕ) ≤ (c : ℕ) then (Nat.choose (c : ℕ) (i : ℕ) : K) * tK ^ ((c : ℕ) - (i : ℕ))
        else 0 := by
    intro c i
    have h1 : ((symPowMat (K := K) d (sl2U t)).mulVec (Pi.single c 1)) i =
        symPowMat (K := K) d (sl2U t) i c := by
      simp [Matrix.mulVec_single]
    rw [h1]
    exact symPowMat_sl2U d t i c
  unfold symPowPairing
  simp_rw [hmulU]
  rw [← symPowPairing, symPowPairing_single]
  by_cases hlt : (a : ℕ) + (b : ℕ) < d
  · have hne : (a : ℕ) + (b : ℕ) ≠ d := ne_of_lt hlt
    simp only [hne, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hia : (i : ℕ) ≤ (a : ℕ)
    · have hnot : ¬ (d - (i : ℕ) ≤ (b : ℕ)) := by omega
      simp [hia, hnot]
    · simp [hia]
  · push Not at hlt
    let m := (a : ℕ) + (b : ℕ) - d
    have hcoeff : ∀ i : Fin (d + 1),
        (-1 : K) ^ (i : ℕ) * (Nat.choose d (i : ℕ) : K)⁻¹ *
          (if (i : ℕ) ≤ (a : ℕ) then (Nat.choose (a : ℕ) (i : ℕ) : K) * tK ^ ((a : ℕ) - (i : ℕ))
           else 0) *
          (if d - (i : ℕ) ≤ (b : ℕ) then
             (Nat.choose (b : ℕ) (d - (i : ℕ)) : K) * tK ^ ((b : ℕ) - (d - (i : ℕ)))
           else 0) =
        if (i : ℕ) ≤ (a : ℕ) ∧ d - (i : ℕ) ≤ (b : ℕ) then
          ((-1 : K) ^ (a : ℕ) * tK ^ m *
            ((Nat.factorial (a : ℕ) : K) * (Nat.factorial (b : ℕ) : K) *
              ((Nat.factorial d : K) * (Nat.factorial m : K))⁻¹)) *
            ((-1 : K) ^ ((a : ℕ) - (i : ℕ)) * (Nat.choose m ((a : ℕ) - (i : ℕ)) : K))
        else 0 := by
      intro i
      by_cases hcond : (i : ℕ) ≤ (a : ℕ) ∧ d - (i : ℕ) ≤ (b : ℕ)
      · rcases hcond with ⟨hia, hib⟩
        simp only [hia, hib, and_self, ↓reduceIte]
        have hpow : tK ^ ((a : ℕ) - (i : ℕ)) * tK ^ ((b : ℕ) - (d - (i : ℕ))) = tK ^ m := by
          rw [← pow_add]; congr 1; omega
        have hsign : (-1 : K) ^ (i : ℕ) = (-1 : K) ^ (a : ℕ) * (-1 : K) ^ ((a : ℕ) - (i : ℕ)) := by
          have h1 : (-1 : K) ^ ((a : ℕ) - (i : ℕ)) * (-1 : K) ^ ((a : ℕ) - (i : ℕ)) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc (-1 : K) ^ (i : ℕ)
              = (-1 : K) ^ (i : ℕ) * ((-1 : K) ^ ((a : ℕ) - (i : ℕ)) * (-1 : K) ^ ((a : ℕ) - (i : ℕ))) := by
                rw [h1, mul_one]
            _ = ((-1 : K) ^ (i : ℕ) * (-1 : K) ^ ((a : ℕ) - (i : ℕ))) * (-1 : K) ^ ((a : ℕ) - (i : ℕ)) := by ring
            _ = (-1 : K) ^ (a : ℕ) * (-1 : K) ^ ((a : ℕ) - (i : ℕ)) := by
                rw [← pow_add, Nat.add_sub_of_le hia]
        have hcr := choose_ratio_identity (q := q) (K := K) hdq (Nat.lt_succ_iff.mp a.isLt)
          (Nat.lt_succ_iff.mp b.isLt) hia hib (Nat.lt_succ_iff.mp i.isLt)
        calc (-1 : K) ^ (i : ℕ) * (Nat.choose d (i : ℕ) : K)⁻¹ *
              ((Nat.choose (a : ℕ) (i : ℕ) : K) * tK ^ ((a : ℕ) - (i : ℕ))) *
              ((Nat.choose (b : ℕ) (d - (i : ℕ)) : K) * tK ^ ((b : ℕ) - (d - (i : ℕ))))
            = (-1 : K) ^ (i : ℕ) * (tK ^ ((a : ℕ) - (i : ℕ)) * tK ^ ((b : ℕ) - (d - (i : ℕ)))) *
              (((Nat.choose (a : ℕ) (i : ℕ) : K) * (Nat.choose (b : ℕ) (d - (i : ℕ)) : K)) *
                (Nat.choose d (i : ℕ) : K)⁻¹) := by ring
          _ = ((-1 : K) ^ (a : ℕ) * (-1 : K) ^ ((a : ℕ) - (i : ℕ))) * tK ^ m *
              (((Nat.factorial (a : ℕ) : K) * (Nat.factorial (b : ℕ) : K) *
                ((Nat.factorial d : K) * (Nat.factorial m : K))⁻¹) *
                (Nat.choose m ((a : ℕ) - (i : ℕ)) : K)) := by rw [hsign, hpow, hcr]
          _ = _ := by ring
      · simp only [hcond, ↓reduceIte]
        by_cases hia : (i : ℕ) ≤ (a : ℕ)
        · have hib : ¬ (d - (i : ℕ) ≤ (b : ℕ)) := fun h => hcond ⟨hia, h⟩
          simp [hia, hib]
        · simp [hia]
    simp_rw [hcoeff]
    by_cases hm0 : m = 0
    · have hab : (a : ℕ) + (b : ℕ) = d := by omega
      simp only [hab, ↓reduceIte]
      rw [Finset.sum_eq_single a]
      · have hib : d - (a : ℕ) ≤ (b : ℕ) := by omega
        simp only [le_refl, hib, and_self, ↓reduceIte, hm0, pow_zero, Nat.sub_self,
          Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one, mul_one]
        have hch := choose_ratio_identity (q := q) (K := K) hdq (Nat.lt_succ_iff.mp a.isLt)
          (Nat.lt_succ_iff.mp b.isLt) le_rfl hib (Nat.lt_succ_iff.mp a.isLt)
        have hda : d - (a : ℕ) = (b : ℕ) := by omega
        have hm0' : (a : ℕ) + (b : ℕ) - d = 0 := hm0
        simp only [Nat.choose_self, hda, Nat.cast_one, one_mul, hm0', Nat.sub_self,
          Nat.factorial_zero, mul_one] at hch
        rw [hch]
      · intro i _ hia
        have hnot : ¬ ((i : ℕ) ≤ (a : ℕ) ∧ d - (i : ℕ) ≤ (b : ℕ)) := by
          intro ⟨h1, h2⟩; apply hia; exact Fin.ext (by omega)
        simp only [hnot, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ a) h
    · have hab : (a : ℕ) + (b : ℕ) ≠ d := by omega
      simp only [hab, ↓reduceIte]
      let C := (-1 : K) ^ (a : ℕ) * tK ^ m *
        ((Nat.factorial (a : ℕ) : K) * (Nat.factorial (b : ℕ) : K) *
          ((Nat.factorial d : K) * (Nat.factorial m : K))⁻¹)
      rw [← Finset.sum_filter]
      have hsum_filt : ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => (i : ℕ) ≤ (a : ℕ) ∧ d - (i : ℕ) ≤ (b : ℕ)),
          C * ((-1 : K) ^ ((a : ℕ) - (i : ℕ)) * (Nat.choose m ((a : ℕ) - (i : ℕ)) : K)) =
          C * ∑ r ∈ Finset.range (m + 1), (-1 : K) ^ r * (Nat.choose m r : K) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij'
          (fun i : Fin (d + 1) => (a : ℕ) - (i : ℕ))
          (fun r : ℕ => ⟨(a : ℕ) - r, by omega⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_range]; omega
        · intro r hr
          rw [Finset.mem_range] at hr
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> dsimp <;> omega
        · intro i hi
          rw [Finset.mem_filter] at hi
          exact Fin.ext (by dsimp; omega)
        · intro r hr
          rw [Finset.mem_range] at hr
          dsimp; omega
        · intro _ _; rfl
      rw [hsum_filt]
      have hbinom : ∑ r ∈ Finset.range (m + 1), (-1 : K) ^ r * (Nat.choose m r : K) = 0 := by
        have h := add_pow (-1 : K) (1 : K) m
        simp only [neg_add_cancel, zero_pow hm0, one_pow, mul_one] at h
        exact h.symm
      rw [hbinom, mul_zero]

private lemma symPowPairing_inv_sl2W {q : ℕ} {K : Type*} [Field K] [Algebra (ZMod q) K] (k : ℕ)
    (a b : Fin (2 * k + 1 + 1)) :
    let d := 2 * k + 1
    symPowPairing d
      ((symPowMat (K := K) d (sl2W q)).mulVec (Pi.single a 1))
      ((symPowMat (K := K) d (sl2W q)).mulVec (Pi.single b 1)) =
    symPowPairing d (Pi.single a 1) (Pi.single b 1) := by
  intro d
  have hmulW : ∀ c : Fin (d + 1),
      (symPowMat (K := K) d (sl2W q)).mulVec (Pi.single c 1) =
        (-1 : K) ^ (d - (c : ℕ)) • Pi.single ⟨d - (c : ℕ), Nat.lt_succ_of_le (Nat.sub_le d c)⟩ (1 : K) := by
    intro c
    ext i
    have h1 : ((symPowMat (K := K) d (sl2W q)).mulVec (Pi.single c 1)) i =
        symPowMat (K := K) d (sl2W q) i c := by
      simp [Matrix.mulVec_single]
    rw [h1, symPowMat_sl2W, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hic : (i : ℕ) + (c : ℕ) = d
    · have hfeq : i = ⟨d - (c : ℕ), Nat.lt_succ_of_le (Nat.sub_le d c)⟩ :=
        Fin.ext (by change (i : ℕ) = d - (c : ℕ); omega)
      simp only [hic, ↓reduceIte]
      rw [hfeq]
      simp
    · have hfne : i ≠ ⟨d - (c : ℕ), Nat.lt_succ_of_le (Nat.sub_le d c)⟩ := by
        intro h; apply hic
        have hv : (i : ℕ) = d - (c : ℕ) := congrArg Fin.val h
        omega
      simp only [hic, hfne, ↓reduceIte, mul_zero]
  rw [hmulW a, hmulW b]
  have hsmulL : ∀ (c : K) u v, symPowPairing d (c • u) v = c * symPowPairing d u v := by
    intro c u v; unfold symPowPairing; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hsmulR : ∀ (c : K) u v, symPowPairing d u (c • v) = c * symPowPairing d u v := by
    intro c u v; unfold symPowPairing; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsmulL, hsmulR, symPowPairing_single, symPowPairing_single]
  by_cases hab : (a : ℕ) + (b : ℕ) = d
  · have hab' : (d - (a : ℕ)) + (d - (b : ℕ)) = d := by omega
    simp only [hab, hab', ↓reduceIte]
    have hch : Nat.choose d (d - (a : ℕ)) = Nat.choose d (a : ℕ) :=
      Nat.choose_symm (Nat.lt_succ_iff.mp a.isLt)
    rw [hch]
    have hpow : (-1 : K) ^ (d - (a : ℕ)) * ((-1 : K) ^ (d - (b : ℕ)) * (-1 : K) ^ (d - (a : ℕ))) =
        (-1 : K) ^ (a : ℕ) := by
      have h1 : (-1 : K) ^ (d - (a : ℕ)) * (-1 : K) ^ (d - (a : ℕ)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hdb : d - (b : ℕ) = (a : ℕ) := by omega
      rw [hdb]
      calc (-1 : K) ^ (d - (a : ℕ)) * ((-1 : K) ^ (a : ℕ) * (-1 : K) ^ (d - (a : ℕ)))
          = ((-1 : K) ^ (d - (a : ℕ)) * (-1 : K) ^ (d - (a : ℕ))) * (-1 : K) ^ (a : ℕ) := by ring
        _ = 1 * (-1 : K) ^ (a : ℕ) := by rw [h1]
        _ = (-1 : K) ^ (a : ℕ) := one_mul _
    calc (-1 : K) ^ (d - (a : ℕ)) * ((-1 : K) ^ (d - (b : ℕ)) *
          ((-1 : K) ^ (d - (a : ℕ)) * (Nat.choose d (a : ℕ) : K)⁻¹))
        = ((-1 : K) ^ (d - (a : ℕ)) * ((-1 : K) ^ (d - (b : ℕ)) * (-1 : K) ^ (d - (a : ℕ)))) *
          (Nat.choose d (a : ℕ) : K)⁻¹ := by ring
      _ = (-1 : K) ^ (a : ℕ) * (Nat.choose d (a : ℕ) : K)⁻¹ := by rw [hpow]
  · have hab' : (d - (a : ℕ)) + (d - (b : ℕ)) ≠ d := by omega
    simp [hab, hab']

/-! ### Main Proof of Lemma 5.1 -/

theorem lem_5_1_sym_power_irreducible_and_alternating :
    ∀ {k q : ℕ} [Fact (Nat.Prime q)],
      2 * (2 * (k + 1) + 1) < q →
      ∀ {K : Type*} [Field K] [Algebra (ZMod q) K],
      (symPowMat (K := K) (2 * k + 1) (1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) = 1 ∧
        ∀ g h : Matrix.SpecialLinearGroup (Fin 2) (ZMod q),
          symPowMat (K := K) (2 * k + 1) (g * h) =
            symPowMat (K := K) (2 * k + 1) g * symPowMat (K := K) (2 * k + 1) h) ∧
      (∀ W : Submodule K (Fin (2 * k + 1 + 1) → K),
        (∀ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod q), ∀ v ∈ W,
          (symPowMat (K := K) (2 * k + 1) g).mulVec v ∈ W) →
        W = ⊥ ∨ W = ⊤) ∧
      ((∀ x : Fin (2 * k + 1 + 1) → K, symPowPairing (2 * k + 1) x x = 0) ∧
        (∀ x : Fin (2 * k + 1 + 1) → K,
          (∀ y : Fin (2 * k + 1 + 1) → K, symPowPairing (2 * k + 1) x y = 0) → x = 0) ∧
        (∀ (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) (x y : Fin (2 * k + 1 + 1) → K),
          symPowPairing (2 * k + 1)
            ((symPowMat (K := K) (2 * k + 1) g).mulVec x)
            ((symPowMat (K := K) (2 * k + 1) g).mulVec y) =
          symPowPairing (2 * k + 1) x y)) := by
  intro k q _ hq K _ _
  let d := 2 * k + 1
  have hdq : d < q := by omega
  have h2ne : (2 : K) ≠ 0 := cast_ne_zero_of_lt_prime (q := q) (n := 2) (by decide) (by omega)
  refine ⟨⟨symPowMat_one d, symPowMat_mul d⟩, ?_, ?_, ?_, ?_⟩
  · -- Part 2: Irreducibility of `Sym^d(K²)` under `SL₂(𝔽_q)`
    classical
    intro W hW
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      rw [eq_top_iff]
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hbot with ⟨v, hvW, hv0⟩
      -- Extract `e₀ = Pi.single 0 1 ∈ W` via Vandermonde on `u(t)` at largest nonzero index `jmax`.
      have hsupp_ne : (Finset.univ.filter (fun j : Fin (d + 1) => v j ≠ 0)).Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        apply hv0
        ext j
        by_contra hj
        have hmem : j ∈ Finset.univ.filter (fun j : Fin (d + 1) => v j ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        rw [hne] at hmem
        exact Finset.notMem_empty j hmem
      let jmax := (Finset.univ.filter (fun j : Fin (d + 1) => v j ≠ 0)).max' hsupp_ne
      have hjmax_ne : v jmax ≠ 0 :=
        (Finset.mem_filter.mp (Finset.max'_mem _ hsupp_ne)).2
      have hjmax_max : ∀ j : Fin (d + 1), v j ≠ 0 → j ≤ jmax := fun j hj =>
        Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      let cU : Fin (d + 1) → (Fin (d + 1) → K) := fun r i =>
        if h : (i : ℕ) + (r : ℕ) < d + 1 then
          (Nat.choose ((i : ℕ) + (r : ℕ)) (i : ℕ) : K) * v ⟨(i : ℕ) + (r : ℕ), h⟩
        else 0
      have hcU_mem : ∀ t : Fin (d + 1),
          (∑ r : Fin (d + 1), ((t : ℕ) : K) ^ (r : ℕ) • cU r) ∈ W := by
        intro t
        have heq : ∑ r : Fin (d + 1), ((t : ℕ) : K) ^ (r : ℕ) • cU r =
            (symPowMat (K := K) d (sl2U (t : ZMod q))).mulVec v := by
          ext i
          rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
          simp only [Pi.smul_apply, smul_eq_mul, symPowMat_sl2U, map_natCast]
          have hrhs : ∑ j : Fin (d + 1),
              (if (i : ℕ) ≤ (j : ℕ) then
                (Nat.choose (j : ℕ) (i : ℕ) : K) * ((t : ℕ) : K) ^ ((j : ℕ) - (i : ℕ))
               else 0) * v j =
              ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => (i : ℕ) ≤ (j : ℕ)),
                ((Nat.choose (j : ℕ) (i : ℕ) : K) * ((t : ℕ) : K) ^ ((j : ℕ) - (i : ℕ))) * v j := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
          have hlhs' : ∑ r : Fin (d + 1), ((t : ℕ) : K) ^ (r : ℕ) * cU r i =
              ∑ r ∈ Finset.univ.filter (fun r : Fin (d + 1) => (i : ℕ) + (r : ℕ) < d + 1),
                ((t : ℕ) : K) ^ (r : ℕ) * cU r i := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro r _
            dsimp only [cU]; split_ifs <;> simp
          rw [hlhs', hrhs]
          refine Finset.sum_nbij'
            (fun r : Fin (d + 1) => ⟨min ((i : ℕ) + (r : ℕ)) d, by omega⟩)
            (fun j : Fin (d + 1) => ⟨(j : ℕ) - (i : ℕ), by omega⟩)
            ?_ ?_ ?_ ?_ ?_
          · intro r hr; rw [Finset.mem_filter] at hr ⊢
            refine ⟨Finset.mem_univ _, ?_⟩; dsimp; omega
          · intro j hj; rw [Finset.mem_filter] at hj ⊢
            refine ⟨Finset.mem_univ _, ?_⟩; dsimp; omega
          · intro r hr; rw [Finset.mem_filter] at hr
            exact Fin.ext (by dsimp; omega)
          · intro j hj; rw [Finset.mem_filter] at hj
            exact Fin.ext (by dsimp; omega)
          · intro r hr; rw [Finset.mem_filter] at hr
            have hlt : (i : ℕ) + (r : ℕ) < d + 1 := hr.2
            have hmin : min ((i : ℕ) + (r : ℕ)) d = (i : ℕ) + (r : ℕ) := by omega
            have hfin : (⟨min ((i : ℕ) + (r : ℕ)) d, by omega⟩ : Fin (d + 1)) =
                ⟨(i : ℕ) + (r : ℕ), hlt⟩ := Fin.ext hmin
            simp only [cU, hlt, ↓reduceDIte, hmin, Nat.add_sub_cancel_left]
            ring
        rw [heq]
        exact hW (sl2U (t : ZMod q)) v hvW
      have hcU_jmax : cU jmax ∈ W := vandermonde_extract hdq W cU hcU_mem jmax
      have he0_eq : cU jmax = v jmax • Pi.single (0 : Fin (d + 1)) (1 : K) := by
        ext i
        dsimp only [cU]
        rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        by_cases hi0 : i = 0
        · subst hi0
          simp [jmax.isLt]
        · simp only [hi0, ↓reduceIte, mul_zero]
          split_ifs with hlt
          · have hgt : jmax < ⟨(i : ℕ) + (jmax : ℕ), hlt⟩ := by
              rw [Fin.lt_def]; dsimp
              have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
              omega
            have hvz : v ⟨(i : ℕ) + (jmax : ℕ), hlt⟩ = 0 := by
              by_contra hnz
              exact not_le_of_gt hgt (hjmax_max _ hnz)
            rw [hvz, mul_zero]
          · rfl
      have he0_mem : Pi.single (0 : Fin (d + 1)) (1 : K) ∈ W := by
        rw [he0_eq] at hcU_jmax
        have h := W.smul_mem (v jmax)⁻¹ hcU_jmax
        rwa [smul_smul, inv_mul_cancel₀ hjmax_ne, one_smul] at h
      -- Extract all `e_r = Pi.single r 1 ∈ W` via Vandermonde on `l(t) · e₀`!
      let cL : Fin (d + 1) → (Fin (d + 1) → K) := fun r =>
        (Nat.choose d (r : ℕ) : K) • Pi.single r (1 : K)
      have hcL_mem : ∀ t : Fin (d + 1),
          (∑ r : Fin (d + 1), ((t : ℕ) : K) ^ (r : ℕ) • cL r) ∈ W := by
        intro t
        have heq : ∑ r : Fin (d + 1), ((t : ℕ) : K) ^ (r : ℕ) • cL r =
            (symPowMat (K := K) d (sl2L (t : ZMod q))).mulVec (Pi.single 0 1) := by
          ext i
          rw [Finset.sum_apply]
          have h1 : ((symPowMat (K := K) d (sl2L (t : ZMod q))).mulVec (Pi.single 0 1)) i =
              symPowMat (K := K) d (sl2L (t : ZMod q)) i 0 := by
            simp [Matrix.mulVec_single]
          rw [h1, symPowMat_sl2L]
          rw [Finset.sum_eq_single i]
          · simp [cL, map_natCast, mul_comm]
          · intro r _ hri
            simp [cL, Pi.single_eq_of_ne (Ne.symm hri)]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [heq]
        exact hW (sl2L (t : ZMod q)) _ he0_mem
      have hbasis_mem : ∀ r : Fin (d + 1), Pi.single r (1 : K) ∈ W := by
        intro r
        have hrW := vandermonde_extract hdq W cL hcL_mem r
        have hch_ne : (Nat.choose d (r : ℕ) : K) ≠ 0 :=
          choose_ne_zero_of_lt_prime (Nat.lt_succ_iff.mp r.isLt) hdq
        have h := W.smul_mem (Nat.choose d (r : ℕ) : K)⁻¹ hrW
        rwa [smul_smul, inv_mul_cancel₀ hch_ne, one_smul] at h
      intro u _
      have hu_eq : u = ∑ r : Fin (d + 1), u r • Pi.single r (1 : K) := by
        ext i; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      rw [hu_eq]
      exact W.sum_mem (fun r _ => W.smul_mem (u r) (hbasis_mem r))
  · -- Part 3a: Alternating pairing
    exact symPowPairing_alt h2ne k
  · -- Part 3b: Nondegeneracy
    intro x hx
    ext i
    let rev_i : Fin (d + 1) := ⟨d - (i : ℕ), Nat.lt_succ_of_le (Nat.sub_le d i)⟩
    have h0 := hx (Pi.single rev_i 1)
    unfold symPowPairing at h0
    rw [Finset.sum_eq_single i] at h0
    · have hself : (⟨d - (i : ℕ), Nat.lt_succ_of_le (Nat.sub_le d i)⟩ : Fin (d + 1)) = rev_i := rfl
      rw [hself, Pi.single_eq_same, mul_one] at h0
      have hsign : (-1 : K) ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hch : (Nat.choose d (i : ℕ) : K)⁻¹ ≠ 0 :=
        inv_ne_zero (choose_ne_zero_of_lt_prime (Nat.lt_succ_iff.mp i.isLt) hdq)
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hsign hch)
    · intro j _ hji
      have hne : (⟨d - (j : ℕ), Nat.lt_succ_of_le (Nat.sub_le d j)⟩ : Fin (d + 1)) ≠ rev_i := by
        intro h; apply hji
        have hv : d - (j : ℕ) = d - (i : ℕ) := congrArg Fin.val h
        exact Fin.ext (by omega)
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  · -- Part 3c: `SL₂(𝔽_q)`-invariance
    intro g
    refine sl2_gen_by_U_W
      (fun M => ∀ x y : Fin (d + 1) → K,
        symPowPairing d ((symPowMat (K := K) d M).mulVec x)
          ((symPowMat (K := K) d M).mulVec y) = symPowPairing d x y)
      ?_ ?_ ?_ ?_ g
    · intro x y
      rw [symPowMat_one, Matrix.one_mulVec, Matrix.one_mulVec]
    · intro g₁ g₂ ih₁ ih₂ x y
      rw [symPowMat_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih₁, ih₂]
    · intro t
      exact symPowPairing_bilin d _ (symPowPairing_inv_sl2U hdq t)
    · exact symPowPairing_bilin d _ (symPowPairing_inv_sl2W (q := q) k)

end PermanentAutomorphy
