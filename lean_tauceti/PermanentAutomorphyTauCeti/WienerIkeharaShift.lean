-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.NumberTheory.LSeries.WienerIkehara.Variants

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Tactic

public section

/-!
# Complex Shift-and-Subtract Wiener–Ikehara and Partial Summation for Corollary H (P2 §4.3)

This module proves the analytic Tauberian chain of P2 §4.3 in the joint Sato–Tate paper
directly from the theorem
`TauCeti.LSeries.wienerIkehara_of_eventually_nonneg` (with natural-number specialization derived
directly from the real Tauberian limit):

1. **Conjugate Reflection (`lSeriesHasSum_conj_reflect`, `lSeriesHasSum_re`, `lSeriesHasSum_im`):**
   reflecting `F(s) = ∑ b(n) n^{-s}` across the real axis yields convergent Dirichlet series on
   `Re s > 1` for `Re(b)` and `Im(b)`, preserving continuous boundary extensions on `Re s ≥ 1`
   whenever supplied.
2. **Complex Shift-and-Subtract Wiener–Ikehara (`wienerIkehara_complex_cancellation`,
   `thm_H_wiener_ikehara_complex_shift_subtract`):** dominating `‖b(n)‖ ≤ C a₀(n)` by an
   explicitly normalized eventually nonnegative comparison sequence `a₀` with pole-subtracted
   continuous boundary remainder `G₀(s) = F₀(s) - κ₀ / (s - 1)`, shifting `Re(b)` and `Im(b)` by
   `C a₀`, applying `TauCeti.LSeries.wienerIkehara_of_eventually_nonneg`, and subtracting yields
   `N⁻¹ ∑_{1 ≤ n ≤ N} b(n) → 0` (and `x⁻¹ ∑_{1 ≤ n ≤ ⌊x⌋} b(n) → 0`).
3. **Degree-Bounded Higher-Power Euler Tail Continuity (`euler_higher_power_tail_summable_of_deg_bound`,
   `lSeries_continuousOn_halfplane_of_summable_norm`):** with an explicit field-degree multiplicity
   bound `d_K` per prime norm `q ≥ 2` and tempered coefficient bound `D`, the higher-power tail
   `∑_{k ≥ 2} ∑_{q ≥ 2} cPow(q, k) q^{-k s}` converges absolutely and is continuous on `Re s > 1/2`
   (hence across `Re s = 1`).
4. **Discrete Abel Partial Summation (`abel_partial_summation_prime_cancellation`,
   `thm_H_log_weighted_to_prime_sum`):** `N⁻¹ ∑_{1 ≤ n ≤ N} b(n) log n → 0` (with `b 1 = 0`)
   implies `(N / log N)⁻¹ ∑_{1 ≤ n ≤ N} b(n) → 0`.
5. **Upgraded Corollary H Deduction (`cor_H_tauceti_wiener_ikehara`)** plus an explicit
   inhabitation witness (`nv_corH_tauceti_input`).
-/

namespace PermanentAutomorphyTauCeti

open Complex Filter Set
open scoped BigOperators ComplexConjugate Topology

/-! ### Part 1: Conjugate Reflection and Real/Imaginary Decomposition (P2 §4.3) -/

private lemma conj_natCast_cpow (n : ℕ) (s : ℂ) :
    conj ((n : ℂ) ^ (conj s)) = (n : ℂ) ^ s := by
  by_cases hn : n = 0
  · subst hn
    by_cases hs : s = 0
    · subst hs; simp
    · have hsc : conj s ≠ 0 := by simpa using hs
      simp [Complex.zero_cpow hs, Complex.zero_cpow hsc]
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
      Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
    rw [← Complex.exp_conj, map_mul, Complex.conj_conj]
    have hlog : conj (Complex.log (n : ℂ)) = Complex.log (n : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hpos.le, Complex.conj_ofReal]
    rw [hlog]

/-- Reflecting `F(s) = ∑ c(n) n^{-s}` across the real axis gives
`LSeriesHasSum (conj ∘ c) s (conj (F (conj s)))`. -/
theorem lSeriesHasSum_conj_reflect {c : ℕ → ℂ} {F : ℂ → ℂ}
    (hF : ∀ s : ℂ, 1 < s.re → LSeriesHasSum c s (F s)) :
    ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => conj (c n)) s (conj (F (conj s))) := by
  intro s hs
  have hsc : 1 < (conj s).re := by simpa using hs
  have hsum : HasSum (fun n => _root_.LSeries.term c (conj s) n) (F (conj s)) := hF (conj s) hsc
  have hconj := hsum.map Complex.conjCLE.toAddMonoidHom Complex.conjCLE.continuous
  refine hconj.congr_fun fun n => ?_
  change _root_.LSeries.term (fun k => conj (c k)) s n = conj (_root_.LSeries.term c (conj s) n)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [_root_.LSeries.term_zero]
  · simp only [_root_.LSeries.term_of_ne_zero hn, map_div₀, conj_natCast_cpow]

/-- The real-part coefficients `n ↦ ((c n).re : ℂ)` have Dirichlet series
`(F s + conj (F (conj s))) / 2`. -/
theorem lSeriesHasSum_re {c : ℕ → ℂ} {F : ℂ → ℂ}
    (hF : ∀ s : ℂ, 1 < s.re → LSeriesHasSum c s (F s)) :
    ∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (fun n => ((c n).re : ℂ)) s ((F s + conj (F (conj s))) / 2) := by
  intro s hs
  have h1 := hF s hs
  have h2 := lSeriesHasSum_conj_reflect hF s hs
  have hadd := (h1.add h2).div_const (2 : ℂ)
  refine hadd.congr_fun fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [_root_.LSeries.term_zero]
  · simp only [_root_.LSeries.term_of_ne_zero hn]
    have hre : ((c n).re : ℂ) = (c n + conj (c n)) / 2 := by
      rw [Complex.add_conj]
      push_cast
      ring
    rw [hre]
    ring

/-- The imaginary-part coefficients `n ↦ ((c n).im : ℂ)` have Dirichlet series
`(F s - conj (F (conj s))) / (2 I)`. -/
theorem lSeriesHasSum_im {c : ℕ → ℂ} {F : ℂ → ℂ}
    (hF : ∀ s : ℂ, 1 < s.re → LSeriesHasSum c s (F s)) :
    ∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (fun n => ((c n).im : ℂ)) s ((F s - conj (F (conj s))) / (2 * Complex.I)) := by
  intro s hs
  have h1 := hF s hs
  have h2 := lSeriesHasSum_conj_reflect hF s hs
  have hsub := (h1.sub h2).div_const (2 * Complex.I)
  refine hsub.congr_fun fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [_root_.LSeries.term_zero]
  · simp only [_root_.LSeries.term_of_ne_zero hn]
    have him : ((c n).im : ℂ) = (c n - conj (c n)) / (2 * Complex.I) := by
      rw [Complex.sub_conj]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      push_cast
      field_simp [hI]
    rw [him]
    ring

private lemma continuousOn_conj_reflect {G : ℂ → ℂ}
    (hG : ContinuousOn G {s : ℂ | 1 ≤ s.re}) :
    ContinuousOn (fun s => conj (G (conj s))) {s : ℂ | 1 ≤ s.re} := by
  have hmaps : MapsTo (fun s : ℂ => conj s) {s : ℂ | 1 ≤ s.re} {s : ℂ | 1 ≤ s.re} := by
    intro s hs
    simpa using hs
  exact Complex.conjCLE.continuous.comp_continuousOn
    (hG.comp Complex.conjCLE.continuous.continuousOn hmaps)

/-! ### Part 2: Complex Shift-and-Subtract Wiener–Ikehara Cancellation (P2 §4.3) -/

/-- **Complex Shift-and-Subtract Wiener–Ikehara (real cutoffs `x → ∞`, P2 §4.3):**
Given an explicitly normalized eventually nonnegative comparison sequence `a₀` with Dirichlet
series `F₀` and continuous pole-subtracted boundary remainder `G₀(s) = F₀(s) - κ₀ / (s - 1)`,
and a complex sequence `b` dominated eventually by `C * a₀` whose Dirichlet series `F` admits
a continuous extension `G` to `{s | 1 ≤ s.re}`, we obtain `x⁻¹ ∑_{1 ≤ n ≤ ⌊x⌋} b(n) → 0`. -/
theorem wienerIkehara_complex_cancellation
    {a₀ : ℕ → ℝ} {F₀ G₀ : ℂ → ℂ} {κ₀ : ℝ}
    (ha₀ : ∀ᶠ n in atTop, 0 ≤ a₀ n)
    (hF₀ : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => (a₀ n : ℂ)) s (F₀ s))
    (hG₀ : ContinuousOn G₀ {s : ℂ | 1 ≤ s.re})
    (hG₀_eq : ∀ s : ℂ, 1 < s.re → G₀ s = F₀ s - (κ₀ : ℂ) / (s - 1))
    {b : ℕ → ℂ} {F G : ℂ → ℂ} {C : ℝ}
    (hdom : ∀ᶠ n in atTop, ‖b n‖ ≤ C * a₀ n)
    (hF : ∀ s : ℂ, 1 < s.re → LSeriesHasSum b s (F s))
    (hG : ContinuousOn G {s : ℂ | 1 ≤ s.re})
    (hG_eq : ∀ s : ℂ, 1 < s.re → G s = F s) :
    Tendsto (fun x : ℝ => (x : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n) atTop (𝓝 0) := by
  have hlim_a₀ : Tendsto (fun x : ℝ => x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a₀ n) atTop (𝓝 κ₀) :=
    TauCeti.LSeries.wienerIkehara_of_eventually_nonneg ha₀ hF₀ hG₀ hG₀_eq
  have hlim_re : Tendsto (fun x : ℝ => x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (b n).re) atTop (𝓝 0) := by
    let aRe : ℕ → ℝ := fun n => C * a₀ n + (b n).re
    let FRe : ℂ → ℂ := fun s => (C : ℂ) * F₀ s + (F s + conj (F (conj s))) / 2
    let GRe : ℂ → ℂ := fun s => (C : ℂ) * G₀ s + (G s + conj (G (conj s))) / 2
    have haRe : ∀ᶠ n in atTop, 0 ≤ aRe n := by
      filter_upwards [hdom] with n hn
      have hre : |(b n).re| ≤ ‖b n‖ := Complex.abs_re_le_norm (b n)
      have hneg : -(C * a₀ n) ≤ (b n).re := by linarith [(abs_le.mp hre).1]
      dsimp only [aRe]
      linarith
    have hFRe : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => (aRe n : ℂ)) s (FRe s) := by
      intro s hs
      have hCF₀ : LSeriesHasSum (fun n => ((C * a₀ n : ℝ) : ℂ)) s ((C : ℂ) * F₀ s) := by
        refine ((hF₀ s hs).mul_left (C : ℂ)).congr_fun fun n => ?_
        rcases eq_or_ne n 0 with rfl | hn
        · simp [_root_.LSeries.term_zero]
        · simp only [_root_.LSeries.term_of_ne_zero hn, Complex.ofReal_mul]
          ring
      have hRe := lSeriesHasSum_re hF s hs
      refine (hCF₀.add hRe).congr_fun fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [_root_.LSeries.term_zero]
      · simp only [_root_.LSeries.term_of_ne_zero hn, aRe, Complex.ofReal_add, Complex.ofReal_mul]
        ring
    have hGRe : ContinuousOn GRe {s : ℂ | 1 ≤ s.re} :=
      (continuousOn_const.mul hG₀).add
        ((hG.add (continuousOn_conj_reflect hG)).div_const 2)
    have hGRe_eq : ∀ s : ℂ, 1 < s.re → GRe s = FRe s - ((C * κ₀ : ℝ) : ℂ) / (s - 1) := by
      intro s hs
      have hsc : 1 < (conj s).re := by simpa using hs
      simp only [GRe, FRe, hG₀_eq s hs, hG_eq s hs, hG_eq (conj s) hsc, Complex.ofReal_mul]
      ring
    have hlim_shift :=
      TauCeti.LSeries.wienerIkehara_of_eventually_nonneg haRe hFRe hGRe hGRe_eq
    have hsub := hlim_shift.sub (hlim_a₀.const_mul C)
    rw [sub_self] at hsub
    refine hsub.congr fun x => ?_
    simp only [aRe, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hlim_im : Tendsto (fun x : ℝ => x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (b n).im) atTop (𝓝 0) := by
    let aIm : ℕ → ℝ := fun n => C * a₀ n + (b n).im
    let FIm : ℂ → ℂ := fun s => (C : ℂ) * F₀ s + (F s - conj (F (conj s))) / (2 * Complex.I)
    let GIm : ℂ → ℂ := fun s => (C : ℂ) * G₀ s + (G s - conj (G (conj s))) / (2 * Complex.I)
    have haIm : ∀ᶠ n in atTop, 0 ≤ aIm n := by
      filter_upwards [hdom] with n hn
      have him : |(b n).im| ≤ ‖b n‖ := Complex.abs_im_le_norm (b n)
      have hneg : -(C * a₀ n) ≤ (b n).im := by linarith [(abs_le.mp him).1]
      dsimp only [aIm]
      linarith
    have hFIm : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => (aIm n : ℂ)) s (FIm s) := by
      intro s hs
      have hCF₀ : LSeriesHasSum (fun n => ((C * a₀ n : ℝ) : ℂ)) s ((C : ℂ) * F₀ s) := by
        refine ((hF₀ s hs).mul_left (C : ℂ)).congr_fun fun n => ?_
        rcases eq_or_ne n 0 with rfl | hn
        · simp [_root_.LSeries.term_zero]
        · simp only [_root_.LSeries.term_of_ne_zero hn, Complex.ofReal_mul]
          ring
      have hIm := lSeriesHasSum_im hF s hs
      refine (hCF₀.add hIm).congr_fun fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [_root_.LSeries.term_zero]
      · simp only [_root_.LSeries.term_of_ne_zero hn, aIm, Complex.ofReal_add, Complex.ofReal_mul]
        ring
    have hGIm : ContinuousOn GIm {s : ℂ | 1 ≤ s.re} :=
      (continuousOn_const.mul hG₀).add
        ((hG.sub (continuousOn_conj_reflect hG)).div_const (2 * Complex.I))
    have hGIm_eq : ∀ s : ℂ, 1 < s.re → GIm s = FIm s - ((C * κ₀ : ℝ) : ℂ) / (s - 1) := by
      intro s hs
      have hsc : 1 < (conj s).re := by simpa using hs
      simp only [GIm, FIm, hG₀_eq s hs, hG_eq s hs, hG_eq (conj s) hsc, Complex.ofReal_mul]
      ring
    have hlim_shift :=
      TauCeti.LSeries.wienerIkehara_of_eventually_nonneg haIm hFIm hGIm hGIm_eq
    have hsub := hlim_shift.sub (hlim_a₀.const_mul C)
    rw [sub_self] at hsub
    refine hsub.congr fun x => ?_
    simp only [aIm, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hC_re : Tendsto (fun x : ℝ => ((x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (b n).re : ℝ) : ℂ))
      atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp hlim_re
    rw [Complex.ofReal_zero] at h
    exact h
  have hC_im : Tendsto (fun x : ℝ => ((x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (b n).im : ℝ) : ℂ) * Complex.I)
      atTop (𝓝 0) := by
    have h := ((Complex.continuous_ofReal.tendsto 0).comp hlim_im).mul_const Complex.I
    rw [Complex.ofReal_zero, zero_mul] at h
    exact h
  have hcomb := hC_re.add hC_im
  rw [add_zero] at hcomb
  refine hcomb.congr fun x => ?_
  have hsplit : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n =
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (b n).re : ℝ) : ℂ) +
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (b n).im : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => (Complex.re_add_im (b n)).symm
  rw [hsplit, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

/-- **Complex Shift-and-Subtract Wiener–Ikehara at natural cutoffs `N → ∞` (P2 §4.3):**
Under the same comparison series `a₀` (pole residue `κ₀` at `s = 1`) and a complex sequence `b`
with `‖b n‖ ≤ C * a₀ n` eventually whose Dirichlet series `F` is continuous on `{s | 1 ≤ s.re}`,
`N⁻¹ ∑_{1 ≤ n ≤ N} b(n) → 0` as `N → ∞`. -/
theorem thm_H_wiener_ikehara_complex_shift_subtract
    {a₀ : ℕ → ℝ} {F₀ G₀ : ℂ → ℂ} {κ₀ : ℝ}
    (ha₀ : ∀ᶠ n in atTop, 0 ≤ a₀ n)
    (hF₀ : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => (a₀ n : ℂ)) s (F₀ s))
    (hG₀ : ContinuousOn G₀ {s : ℂ | 1 ≤ s.re})
    (hG₀_eq : ∀ s : ℂ, 1 < s.re → G₀ s = F₀ s - (κ₀ : ℂ) / (s - 1))
    {b : ℕ → ℂ} {F : ℂ → ℂ} {C : ℝ}
    (hdom : ∀ᶠ n in atTop, ‖b n‖ ≤ C * a₀ n)
    (hF : ∀ s : ℂ, 1 < s.re → LSeriesHasSum b s (F s))
    (hF_cont : ContinuousOn F {s : ℂ | 1 ≤ s.re}) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, b n) atTop (𝓝 0) := by
  have hreal := wienerIkehara_complex_cancellation ha₀ hF₀ hG₀ hG₀_eq hdom hF hF_cont
    (fun _ _ => rfl)
  refine (hreal.comp tendsto_natCast_atTop_atTop).congr fun N => ?_
  simp

/-! ### Part 3: Degree-Bounded Higher-Power Euler-Logarithm Tail Continuity on `Re s > 1/2` (P2 §4.3) -/

/-- Any Dirichlet series `LSeries h` whose term norms are summable at every real `σ > 1/2`
converges and is continuous on `{s : ℂ | 1/2 < s.re}` (hence across `Re s = 1`). -/
theorem lSeries_continuousOn_halfplane_of_summable_norm {h : ℕ → ℂ}
    (hsumm : ∀ σ : ℝ, (1 : ℝ) / 2 < σ → Summable (fun n : ℕ => ‖_root_.LSeries.term h (σ : ℂ) n‖)) :
    (∀ s : ℂ, (1 : ℝ) / 2 < s.re → LSeriesHasSum h s (_root_.LSeries h s)) ∧
    ContinuousOn (_root_.LSeries h) {s : ℂ | (1 : ℝ) / 2 < s.re} := by
  have hbound : ∀ (σ : ℝ) (s : ℂ), σ ≤ s.re → ∀ n : ℕ,
      ‖_root_.LSeries.term h s n‖ ≤ ‖_root_.LSeries.term h (σ : ℂ) n‖ := by
    intro σ s hs n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [_root_.LSeries.term_zero]
    · simp only [_root_.LSeries.term_of_ne_zero hn, norm_div]
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have h1 : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      have h2 : ‖(n : ℂ) ^ (σ : ℂ)‖ = (n : ℝ) ^ σ := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.ofReal_re]
      rw [h1, h2]
      have hle : (n : ℝ) ^ σ ≤ (n : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hs
      exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos hpos σ) hle
  constructor
  · intro s hs
    have hs_summ : Summable (fun n => _root_.LSeries.term h s n) :=
      Summable.of_norm_bounded (hsumm s.re hs) (fun n => hbound s.re s le_rfl n)
    exact hs_summ.hasSum
  · rw [continuousOn_iff_continuous_domRestrict]
    rw [continuous_iff_continuousAt]
    rintro ⟨s₀, hs₀⟩
    have hs₀' : (1 : ℝ) / 2 < s₀.re := hs₀
    let σ : ℝ := ((1 : ℝ) / 2 + s₀.re) / 2
    have hσ_gt : (1 : ℝ) / 2 < σ := by dsimp [σ]; linarith
    have hσ_lt : σ < s₀.re := by dsimp [σ]; linarith
    let U : Set ℂ := {s : ℂ | σ < s.re}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hcontU : ContinuousOn (_root_.LSeries h) U := by
      have hterm_cont : ∀ n : ℕ, ContinuousOn (fun s : ℂ => _root_.LSeries.term h s n) U := by
        intro n
        rcases eq_or_ne n 0 with rfl | hn
        · simpa only [_root_.LSeries.term_zero] using continuousOn_const
        · have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          have hpos_re : (0 : ℝ) < (n : ℂ).re := by
            rw [Complex.natCast_re]
            exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have hpow : Continuous (fun s : ℂ => (n : ℂ) ^ s) :=
            continuous_const.cpow continuous_id (fun _ => Or.inl hpos_re)
          have hne : ∀ s ∈ U, (n : ℂ) ^ s ≠ 0 := fun s _ => by
            rw [Complex.cpow_def_of_ne_zero hnC]
            exact Complex.exp_ne_zero _
          have hdiv : ContinuousOn (fun s : ℂ => h n / (n : ℂ) ^ s) U :=
            continuousOn_const.div hpow.continuousOn hne
          simpa only [_root_.LSeries.term_of_ne_zero hn] using hdiv
      have hleU : ∀ (n : ℕ) (s : ℂ), s ∈ U →
          ‖_root_.LSeries.term h s n‖ ≤ ‖_root_.LSeries.term h (σ : ℂ) n‖ :=
        fun n s hs => hbound σ s (le_of_lt hs) n
      exact continuousOn_tsum hterm_cont (hsumm σ hσ_gt) hleU
    have hcontAt : ContinuousAt (_root_.LSeries h) s₀ :=
      hcontU.continuousAt (hU_open.mem_nhds hσ_lt)
    exact hcontAt.comp continuous_subtype_val.continuousAt

/-- Grouped higher-power Euler-logarithm derivative coefficient at integer norm `n`:
sums `cPow q k` over all `(q, k)` with `2 ≤ q`, `2 ≤ k`, and `q ^ k = n` (automatically
`q ≤ n` and `k ≤ n`). In `-L'/L`, differentiating `q^{-k s} / k` cancels the `1/k` factor, so
`cPow q k` represents the sum over the at most `d_K` places `w` of norm `q` of `b_{w, k} log q`. -/
def eulerHigherTail (cPow : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 2 n, ∑ q ∈ Finset.Icc 2 n, if q ^ k = n then cPow q k else 0

/-- **Degree-Bounded Sparse Higher-Power Euler Tail Summability & Continuity (P2 §4.3):**
Suppose a number field has degree at most `d_K` (so at most `d_K` places lie at each prime norm
`q ≥ 2`) and the tempered higher-power `-L'/L` coefficients satisfy
`‖cPow q k‖ ≤ (d_K : ℝ) * D * Real.log (q : ℝ)` (for all `q ≥ 2`, `k ≥ 2`, with `0 ≤ D`,
reflecting that differentiation cancels `1/k` in the Euler logarithm). Then by sparsity of
proper powers `q^k` (`k ≥ 2`), `LSeries.term (eulerHigherTail cPow) σ` is absolutely summable
for EVERY `σ > 1/2`, and `LSeries (eulerHigherTail cPow)` is continuous on `{s : ℂ | 1/2 < s.re}`
(in particular across `Re s = 1`). -/
theorem euler_higher_power_tail_summable_of_deg_bound
    {cPow : ℕ → ℕ → ℂ} {d_K : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hcPow : ∀ q k : ℕ, 2 ≤ q → 2 ≤ k →
      ‖cPow q k‖ ≤ (d_K : ℝ) * D * Real.log (q : ℝ)) :
    (∀ σ : ℝ, (1 : ℝ) / 2 < σ →
      Summable (fun n : ℕ => ‖_root_.LSeries.term (eulerHigherTail cPow) (σ : ℂ) n‖)) ∧
    ContinuousOn (_root_.LSeries (eulerHigherTail cPow)) {s : ℂ | (1 : ℝ) / 2 < s.re} := by
  have hsumm : ∀ σ : ℝ, (1 : ℝ) / 2 < σ →
      Summable (fun n : ℕ => ‖_root_.LSeries.term (eulerHigherTail cPow) (σ : ℂ) n‖) := by
    intro σ hσ
    have hσ_pos : 0 < σ := by linarith
    -- Majorant g(q, k) = (d_K * D * log q) * ((q : ℝ) ^ (-σ)) ^ k for q ≥ 2, k ≥ 2
    let g : ℕ × ℕ → ℝ := fun p =>
      if 2 ≤ p.1 ∧ 2 ≤ p.2 then
        (d_K : ℝ) * D * Real.log (p.1 : ℝ) * (((p.1 : ℝ) ^ (-σ)) ^ p.2)
      else 0
    have hg_nn : ∀ p : ℕ × ℕ, 0 ≤ g p := by
      rintro ⟨q, k⟩
      dsimp only [g]
      split_ifs with hqk
      · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
        have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
        positivity
      · exact le_rfl
    -- Inner geometric series sum over k for each fixed q
    have hinner_summ : ∀ q : ℕ, Summable (fun k : ℕ => g (q, k)) := by
      intro q
      by_cases hq : 2 ≤ q
      · have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
        have hr_lt1 : (q : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq_gt1 (by linarith)
        have hr_nn : 0 ≤ (q : ℝ) ^ (-σ) := Real.rpow_nonneg (by linarith) _
        have hgeom : Summable (fun k : ℕ =>
            (d_K : ℝ) * D * Real.log (q : ℝ) * (((q : ℝ) ^ (-σ)) ^ k)) :=
          (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _
        refine Summable.of_nonneg_of_le (fun k => hg_nn (q, k)) (fun k => ?_) hgeom
        dsimp only [g]
        split_ifs with hqk
        · exact le_rfl
        · have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_gt1.le
          positivity
      · have h0 : (fun k : ℕ => g (q, k)) = fun _ => 0 := by
          funext k; simp [g, hq]
        rw [h0]; exact summable_zero
    -- Outer sum bound via geometric tail ≤ (1 - 2^(-σ))⁻¹ * q^(-2σ) and log q ≤ δ⁻¹ * q^δ
    have houter_summ : Summable (fun q : ℕ => ∑' k : ℕ, g (q, k)) := by
      let δ : ℝ := (2 * σ - 1) / 2
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      have h2_lt1 : (2 : ℝ) ^ (-σ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have hden_pos : 0 < 1 - (2 : ℝ) ^ (-σ) := sub_pos.mpr h2_lt1
      let C_out : ℝ := (d_K : ℝ) * D * (1 - (2 : ℝ) ^ (-σ))⁻¹ * δ⁻¹
      have hgt1 : 1 < 1 + δ := by linarith
      have hmaj : Summable (fun q : ℕ => C_out * ((q : ℝ) ^ (1 + δ))⁻¹) :=
        (Real.summable_nat_rpow_inv.mpr hgt1).mul_left C_out
      refine Summable.of_nonneg_of_le (fun q => tsum_nonneg fun k => hg_nn (q, k)) (fun q => ?_) hmaj
      by_cases hq : 2 ≤ q
      · have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
        have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hq_gt1 : (1 : ℝ) < (q : ℝ) := by linarith
        have hr_nn : 0 ≤ (q : ℝ) ^ (-σ) := Real.rpow_nonneg hq_pos.le _
        have hr_le2 : (q : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hq_ge2 (by linarith)
        have hr_lt1 : (q : ℝ) ^ (-σ) < 1 := lt_of_le_of_lt hr_le2 h2_lt1
        -- Shift k ↦ k + 2 to sum the geometric tail explicitly
        have hshift : (∑' k : ℕ, g (q, k)) = ∑' k : ℕ, g (q, k + 2) := by
          have h0 : g (q, 0) = 0 := by simp [g]
          have h1 : g (q, 1) = 0 := by simp [g]
          have hs := (hinner_summ q).tsum_eq_zero_add
          have hs2 := ((summable_nat_add_iff 1).mpr (hinner_summ q)).tsum_eq_zero_add
          rw [hs, h0, zero_add, hs2]
          simp only [zero_add, h1]
        have hgeom_val : (∑' k : ℕ, g (q, k + 2)) =
            (d_K : ℝ) * D * Real.log (q : ℝ) * (((q : ℝ) ^ (-σ)) ^ 2 * (1 - (q : ℝ) ^ (-σ))⁻¹) := by
          have hfun : (fun k : ℕ => g (q, k + 2)) = fun k =>
              ((d_K : ℝ) * D * Real.log (q : ℝ) * ((q : ℝ) ^ (-σ)) ^ 2) * (((q : ℝ) ^ (-σ)) ^ k) := by
            funext k
            have hk : 2 ≤ k + 2 := by omega
            simp only [g, hq, hk, and_self, ↓reduceIte, pow_add, mul_assoc]
            ring
          rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1]
          ring
        rw [hshift, hgeom_val]
        -- Bound (1 - q^(-σ))⁻¹ ≤ (1 - 2^(-σ))⁻¹ and log q ≤ δ⁻¹ * q^δ
        have hinv_le : (1 - (q : ℝ) ^ (-σ))⁻¹ ≤ (1 - (2 : ℝ) ^ (-σ))⁻¹ :=
          inv_anti₀ hden_pos (by linarith)
        have hlog_le : Real.log (q : ℝ) ≤ δ⁻¹ * (q : ℝ) ^ δ := by
          have h1 : Real.log ((q : ℝ) ^ δ) ≤ (q : ℝ) ^ δ := by
            have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq_pos δ)
            linarith
          rw [Real.log_rpow hq_pos] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ_pos.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul] at h2
        have hpow_eq : ((q : ℝ) ^ (-σ)) ^ 2 * (q : ℝ) ^ δ = ((q : ℝ) ^ (1 + δ))⁻¹ := by
          have h1 : ((q : ℝ) ^ (-σ)) ^ 2 = (q : ℝ) ^ (-(2 * σ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
            congr 1; push_cast; ring
          rw [h1, ← Real.rpow_add hq_pos, ← Real.rpow_neg hq_pos.le]
          congr 1
          dsimp [δ]; ring
        have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_gt1.le
        calc (d_K : ℝ) * D * Real.log (q : ℝ) * (((q : ℝ) ^ (-σ)) ^ 2 * (1 - (q : ℝ) ^ (-σ))⁻¹)
            ≤ (d_K : ℝ) * D * (δ⁻¹ * (q : ℝ) ^ δ) *
                (((q : ℝ) ^ (-σ)) ^ 2 * (1 - (2 : ℝ) ^ (-σ))⁻¹) := by
              gcongr
          _ = C_out * (((q : ℝ) ^ (-σ)) ^ 2 * (q : ℝ) ^ δ) := by dsimp [C_out]; ring
          _ = C_out * ((q : ℝ) ^ (1 + δ))⁻¹ := by rw [hpow_eq]
      · have h0 : (fun k : ℕ => g (q, k)) = fun _ => 0 := by funext k; simp [g, hq]
        rw [h0, tsum_zero]
        positivity
    have hg_summ : Summable g := (summable_prod_of_nonneg hg_nn).mpr ⟨hinner_summ, houter_summ⟩
    refine summable_of_sum_le (fun _ => norm_nonneg _) (c := ∑' p : ℕ × ℕ, g p) fun s => ?_
    let N : ℕ := s.sup id
    have hterm_le : ∀ n ∈ s,
        ‖_root_.LSeries.term (eulerHigherTail cPow) (σ : ℂ) n‖ ≤
        ∑ k ∈ Finset.Icc 2 N, ∑ q ∈ Finset.Icc 2 N, if q ^ k = n then g (q, k) else 0 := by
      intro n hn
      have hnN : n ≤ N := Finset.le_sup (f := id) hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [_root_.LSeries.term_zero, norm_zero]
        refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun q _ => ?_
        split_ifs
        · exact hg_nn (q, k)
        · exact le_rfl
      · simp only [_root_.LSeries.term_of_ne_zero hn0, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hnorm_pow : ‖(n : ℂ) ^ (σ : ℂ)‖ = (n : ℝ) ^ σ := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.ofReal_re]
        rw [hnorm_pow]
        have heuler_norm : ‖eulerHigherTail cPow n‖ ≤
            ∑ k ∈ Finset.Icc 2 N, ∑ q ∈ Finset.Icc 2 N,
              if q ^ k = n then ‖cPow q k‖ else 0 := by
          unfold eulerHigherTail
          calc ‖∑ k ∈ Finset.Icc 2 n, ∑ q ∈ Finset.Icc 2 n, if q ^ k = n then cPow q k else 0‖
              ≤ ∑ k ∈ Finset.Icc 2 n, ‖∑ q ∈ Finset.Icc 2 n, if q ^ k = n then cPow q k else 0‖ :=
                norm_sum_le _ _
            _ ≤ ∑ k ∈ Finset.Icc 2 n, ∑ q ∈ Finset.Icc 2 n,
                  ‖if q ^ k = n then cPow q k else 0‖ :=
                Finset.sum_le_sum fun k _ => norm_sum_le _ _
            _ = ∑ k ∈ Finset.Icc 2 n, ∑ q ∈ Finset.Icc 2 n,
                  if q ^ k = n then ‖cPow q k‖ else 0 := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ => ?_
                split_ifs <;> simp
            _ ≤ ∑ k ∈ Finset.Icc 2 N, ∑ q ∈ Finset.Icc 2 N,
                  if q ^ k = n then ‖cPow q k‖ else 0 := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnN)
                  (fun k _ _ => Finset.sum_nonneg fun q _ => by split_ifs <;> positivity) |>
                  le_trans (Finset.sum_le_sum fun k _ =>
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnN)
                      (fun q _ _ => by split_ifs <;> positivity))
        calc ‖eulerHigherTail cPow n‖ / (n : ℝ) ^ σ
            ≤ (∑ k ∈ Finset.Icc 2 N, ∑ q ∈ Finset.Icc 2 N,
                if q ^ k = n then ‖cPow q k‖ else 0) / (n : ℝ) ^ σ :=
              div_le_div_of_nonneg_right heuler_norm (Real.rpow_nonneg hn_pos.le _)
          _ = ∑ k ∈ Finset.Icc 2 N, ∑ q ∈ Finset.Icc 2 N,
                if q ^ k = n then ‖cPow q k‖ / (n : ℝ) ^ σ else 0 := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
          _ ≤ ∑ k ∈ Finset.Icc 2 N, ∑ q ∈ Finset.Icc 2 N,
                if q ^ k = n then g (q, k) else 0 := by
              refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun q hq => ?_
              split_ifs with hqk
              · have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
                have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
                have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
                have hc_le : ‖cPow q k‖ ≤ (d_K : ℝ) * D * Real.log (q : ℝ) := hcPow q k hq2 hk2
                have hpow_eq : ((n : ℝ) ^ σ)⁻¹ = ((q : ℝ) ^ (-σ)) ^ k := by
                  rw [← hqk, Nat.cast_pow, Real.rpow_neg hq_pos.le, inv_pow,
                    ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le,
                    ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, mul_comm]
                simp only [g, hq2, hk2, and_self, ↓reduceIte]
                rw [div_eq_mul_inv, hpow_eq]
                exact mul_le_mul_of_nonneg_right hc_le (by positivity)
              · exact le_rfl
    calc ∑ n ∈ s, ‖_root_.LSeries.term (eulerHigherTail cPow) (σ : ℂ) n‖
        ≤ ∑ n ∈ s, ∑ k ∈ Finset.Icc 2 N, ∑ q ∈ Finset.Icc 2 N,
            if q ^ k = n then g (q, k) else 0 := Finset.sum_le_sum hterm_le
      _ = ∑ k ∈ Finset.Icc 2 N, ∑ q ∈ Finset.Icc 2 N,
            ∑ n ∈ s, if q ^ k = n then g (q, k) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.Icc 2 N, ∑ q ∈ Finset.Icc 2 N, g (q, k) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun q _ => ?_
          by_cases hmem : q ^ k ∈ s
          · rw [Finset.sum_eq_single (q ^ k) (fun n _ hne => by simp [hne.symm]) (fun h => (h hmem).elim)]
            simp
          · rw [Finset.sum_eq_zero fun n hn => by
              have hne : q ^ k ≠ n := fun heq => hmem (heq ▸ hn)
              simp [hne]]
            exact hg_nn (q, k)
      _ = ∑ p ∈ Finset.Icc 2 N ×ˢ Finset.Icc 2 N, g p := by
          rw [Finset.sum_product, Finset.sum_comm]
      _ ≤ ∑' p : ℕ × ℕ, g p := hg_summ.sum_le_tsum _ (fun p _ => hg_nn p)
  exact ⟨hsumm, (lSeries_continuousOn_halfplane_of_summable_norm hsumm).2⟩

/-! ### Part 4: Discrete Abel Partial Summation (`o(N)` weighted by `log n` ⇒ `o(N / log N)`) -/

/-- Auxiliary bound on `∑_{n=2}^N (log n)⁻¹`: splitting at `⌊√N⌋` gives
`∑_{n=2}^N (log n)⁻¹ ≤ √N / log 2 + 2 N / log N` for all `N ≥ 4`. -/
private lemma sum_inv_log_le (N : ℕ) (hN : 4 ≤ N) :
    ∑ n ∈ Finset.Icc 2 N, (Real.log (n : ℝ))⁻¹ ≤
      Real.sqrt (N : ℝ) / Real.log 2 + 2 * (N : ℝ) / Real.log (N : ℝ) := by
  let M : ℕ := Nat.floor (Real.sqrt (N : ℝ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hM_le_sqrt : (M : ℝ) ≤ Real.sqrt (N : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hM_ge2 : 2 ≤ M := by
    rw [Nat.le_floor_iff (Real.sqrt_nonneg _)]
    have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hsq : Real.sqrt 4 ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt h4
    have : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    linarith
  have hM_le_N : M ≤ N := by
    have hsq : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have h2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt h2
        _ = (N : ℝ) := Real.sqrt_sq hN_pos.le
    exact_mod_cast hM_le_sqrt.trans hsq
  have hsplit : Finset.Icc 2 N = Finset.Icc 2 M ∪ Finset.Icc (M + 1) N := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 2 M) (Finset.Icc (M + 1) N) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hlow : ∑ n ∈ Finset.Icc 2 M, (Real.log (n : ℝ))⁻¹ ≤ Real.sqrt (N : ℝ) / Real.log 2 := by
    have hterm : ∀ n ∈ Finset.Icc 2 M, (Real.log (n : ℝ))⁻¹ ≤ (Real.log 2)⁻¹ := by
      intro n hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      exact inv_anti₀ hlog2_pos (Real.log_le_log (by norm_num) hn2)
    calc ∑ n ∈ Finset.Icc 2 M, (Real.log (n : ℝ))⁻¹
        ≤ ∑ _n ∈ Finset.Icc 2 M, (Real.log 2)⁻¹ := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 2 M).card : ℝ) * (Real.log 2)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (Real.log 2)⁻¹ := by
          have hcard : (Finset.Icc 2 M).card ≤ M := by simp
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (inv_nonneg.mpr hlog2_pos.le)
      _ ≤ Real.sqrt (N : ℝ) / Real.log 2 := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hM_le_sqrt (inv_nonneg.mpr hlog2_pos.le)
  have hhigh : ∑ n ∈ Finset.Icc (M + 1) N, (Real.log (n : ℝ))⁻¹ ≤ 2 * (N : ℝ) / Real.log (N : ℝ) := by
    have hterm : ∀ n ∈ Finset.Icc (M + 1) N, (Real.log (n : ℝ))⁻¹ ≤ 2 / Real.log (N : ℝ) := by
      intro n hn
      have hn_gt_sqrt : Real.sqrt (N : ℝ) < (n : ℝ) := by
        have h1 : Real.sqrt (N : ℝ) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        linarith
      have hlog_ge : Real.log (N : ℝ) / 2 ≤ Real.log (n : ℝ) := by
        have hsq : Real.log (Real.sqrt (N : ℝ)) = Real.log (N : ℝ) / 2 := Real.log_sqrt hN_pos.le
        rw [← hsq]
        exact Real.log_le_log (Real.sqrt_pos.mpr hN_pos) hn_gt_sqrt.le
      have hhalf_pos : 0 < Real.log (N : ℝ) / 2 := half_pos hlogN_pos
      calc (Real.log (n : ℝ))⁻¹ ≤ (Real.log (N : ℝ) / 2)⁻¹ := inv_anti₀ hhalf_pos hlog_ge
        _ = 2 / Real.log (N : ℝ) := by rw [inv_div]
    calc ∑ n ∈ Finset.Icc (M + 1) N, (Real.log (n : ℝ))⁻¹
        ≤ ∑ _n ∈ Finset.Icc (M + 1) N, (2 / Real.log (N : ℝ)) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc (M + 1) N).card : ℝ) * (2 / Real.log (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (2 / Real.log (N : ℝ)) := by
          have hcard : (Finset.Icc (M + 1) N).card ≤ N := by simp
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 2 * (N : ℝ) / Real.log (N : ℝ) := by ring
  exact add_le_add hlow hhigh

/-- Discrete summation by parts on `Finset.Icc 2 N`. -/
private lemma abel_sum_Icc_two (a : ℕ → ℂ) :
    ∀ N : ℕ, 2 ≤ N →
      let S : ℕ → ℂ := fun k => ∑ n ∈ Finset.Icc 2 k, a n * (Real.log (n : ℝ) : ℂ)
      ∑ n ∈ Finset.Icc 2 N, a n =
        S N * ((Real.log (N : ℝ))⁻¹ : ℂ) +
        ∑ n ∈ Finset.Icc 2 (N - 1),
          S n * (((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton]
    have hIcc_empty : Finset.Icc 2 1 = ∅ := by decide
    rw [hIcc_empty, Finset.sum_empty, add_zero]
    rw [mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (ne_of_gt (Real.log_pos (by norm_num))), Complex.ofReal_one, mul_one]
  | succ k hk ih =>
    simp only [Nat.add_sub_cancel]
    have hsum_step : ∑ n ∈ Finset.Icc 2 (k + 1), a n = (∑ n ∈ Finset.Icc 2 k, a n) + a (k + 1) := by
      rw [show Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), add_comm]
    have hS_step : (∑ n ∈ Finset.Icc 2 (k + 1), a n * (Real.log (n : ℝ) : ℂ)) =
        (∑ n ∈ Finset.Icc 2 k, a n * (Real.log (n : ℝ) : ℂ)) +
          a (k + 1) * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ) := by
      rw [show Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), add_comm]
    have hIcc_k : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hk_notmem : k ∉ Finset.Icc 2 (k - 1) := by simp; omega
    have hlog_ne : Real.log ((k + 1 : ℕ) : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1)))
    rw [hsum_step, ih, hIcc_k, Finset.sum_insert hk_notmem, hS_step]
    have ha_cancel : a (k + 1) * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ) *
        ((Real.log ((k + 1 : ℕ) : ℝ))⁻¹ : ℂ) = a (k + 1) := by
      rw [mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hlog_ne,
        Complex.ofReal_one, mul_one]
    simp only [Complex.ofReal_sub, Complex.ofReal_inv] at ha_cancel ⊢
    generalize hS_k : (∑ n ∈ Finset.Icc 2 k, a n * (Real.log (n : ℝ) : ℂ)) = Sk
    generalize hTail : (∑ n ∈ Finset.Icc 2 (k - 1),
      (∑ m ∈ Finset.Icc 2 n, a m * (Real.log (m : ℝ) : ℂ)) *
        (((Real.log (n : ℝ)) : ℂ)⁻¹ - ((Real.log ((n + 1 : ℕ) : ℝ)) : ℂ)⁻¹)) = Tail
    rw [add_mul, ha_cancel]
    ring

/-- **Discrete Abel Partial Summation on `[2, N]` (P2 §4.3):** if
`N⁻¹ ∑_{2 ≤ n ≤ N} a(n) log n → 0`, then `(log N / N) ∑_{2 ≤ n ≤ N} a(n) → 0`. -/
theorem abel_partial_summation_prime_cancellation {a : ℕ → ℂ}
    (hlog : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 2 N, a n * (Real.log (n : ℝ) : ℂ))
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ((Real.log (N : ℝ) / (N : ℝ) : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 2 N, a n)
      atTop (𝓝 0) := by
  let S : ℕ → ℂ := fun k => ∑ n ∈ Finset.Icc 2 k, a n * (Real.log (n : ℝ) : ℂ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hS_small : ∀ᶠ n : ℕ in atTop, ‖(n : ℂ)⁻¹ * S n‖ < ε / 6 := by
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hlog) (ε / 6) (by linarith)
    refine eventually_atTop.mpr ⟨M₀, fun n hn => ?_⟩
    have h := hM₀ n hn
    rwa [dist_zero_right] at h
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hS_small
  let M : ℕ := max M₁ 2
  have hM_ge2 : 2 ≤ M := le_max_right M₁ 2
  have hS_bound : ∀ n : ℕ, M ≤ n → ‖S n‖ ≤ (ε / 6) * (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlt := hM₁ n ((le_max_left M₁ 2).trans hn)
    rw [norm_mul, norm_inv, Complex.norm_natCast] at hlt
    have hle := mul_le_mul_of_nonneg_left hlt.le hn_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, mul_comm] at hle
    exact hle
  let C_init : ℝ := ∑ n ∈ Finset.Icc 2 (M - 1),
    ‖S n‖ * ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹)
  have hlog_div_sqrt : Tendsto (fun N : ℕ => Real.log (N : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 2)) atTop (𝓝 0) :=
      isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.tendsto_div_nhds_zero
    refine (h1.comp tendsto_natCast_atTop_atTop).congr fun N => ?_
    simp [Real.sqrt_eq_rpow]
  have hlog_div_N : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 : ℝ)) atTop (𝓝 0) :=
      isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1) |>.tendsto_div_nhds_zero
    refine (h1.comp tendsto_natCast_atTop_atTop).congr fun N => ?_
    simp
  have hterm1_ev : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ) / (N : ℝ)) * C_init < ε / 6 := by
    have h := hlog_div_N.mul_const C_init
    rw [zero_mul] at h
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp h) (ε / 6) (by linarith)
    refine eventually_atTop.mpr ⟨K, fun N hN => ?_⟩
    have := hK N hN
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hterm2_ev : ∀ᶠ N : ℕ in atTop,
      (ε / 6) * (Real.log (N : ℝ) / (N : ℝ)) * (Real.sqrt (N : ℝ) / Real.log 2) < ε / 6 := by
    have h := (hlog_div_sqrt.div_const (Real.log 2)).const_mul (ε / 6)
    simp only [zero_div, mul_zero] at h
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp h) (ε / 6) (by linarith)
    refine eventually_atTop.mpr ⟨max K 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := (le_max_right K 1).trans hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hEq : (ε / 6) * (Real.log (N : ℝ) / (N : ℝ)) * (Real.sqrt (N : ℝ) / Real.log 2) =
        (ε / 6) * (Real.log (N : ℝ) / Real.sqrt (N : ℝ) / Real.log 2) := by
      have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
      field_simp [hNpos.ne', hsq_pos.ne']
      rw [hsq]
    rw [hEq]
    have hlt := hK N ((le_max_left K 1).trans hN)
    rw [Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans_lt hlt
  have hterm3_ev : ∀ᶠ N : ℕ in atTop,
      (ε / 6) * (Real.log (N : ℝ) / (N : ℝ)) * ((M : ℝ) / Real.log (M : ℝ)) < ε / 6 := by
    have h := (hlog_div_N.mul_const ((M : ℝ) / Real.log (M : ℝ))).const_mul (ε / 6)
    simp only [zero_mul, mul_zero] at h
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp h) (ε / 6) (by linarith)
    refine eventually_atTop.mpr ⟨K, fun N hN => ?_⟩
    have hlt := hK N hN
    rw [Real.dist_eq, sub_zero] at hlt
    have heq : (ε / 6) * (Real.log (N : ℝ) / (N : ℝ)) * ((M : ℝ) / Real.log (M : ℝ)) =
        (ε / 6) * ((Real.log (N : ℝ) / (N : ℝ)) * ((M : ℝ) / Real.log (M : ℝ))) := by ring
    rw [heq]
    exact (le_abs_self _).trans_lt hlt
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hterm1_ev
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hterm2_ev
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hterm3_ev
  refine ⟨max (max (max N₁ N₂) N₃) (max (M + 1) 4), fun N hN => ?_⟩
  have hN_ge_N1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hN)
  have hN_ge_N2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hN)
  have hN_ge_N3 : N₃ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN_ge_M1 : M + 1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN_ge_4 : 4 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hscale_pos : 0 < Real.log (N : ℝ) / (N : ℝ) := div_pos hlogN_pos hN_pos
  rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hscale_pos.le]
  rw [abel_sum_Icc_two a N (by omega)]
  have hsplit_Icc : Finset.Icc 2 (N - 1) = Finset.Icc 2 (M - 1) ∪ Finset.Icc M (N - 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_Icc : Disjoint (Finset.Icc 2 (M - 1)) (Finset.Icc M (N - 1)) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hnorm_sum : ‖S N * ((Real.log (N : ℝ))⁻¹ : ℂ) +
      ∑ n ∈ Finset.Icc 2 (N - 1),
        S n * (((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)‖ ≤
      (ε / 6) * (N : ℝ) / Real.log (N : ℝ) + C_init +
      (ε / 6) * ∑ n ∈ Finset.Icc M (N - 1),
        (n : ℝ) * ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹) := by
    have hdiff_nn : ∀ n : ℕ, 2 ≤ n →
        0 ≤ (Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹ := by
      intro n hn
      have hlp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      exact sub_nonneg.mpr (inv_anti₀ hlp (Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
        (by exact_mod_cast Nat.le_succ n)))
    have h1 : ‖S N * ((Real.log (N : ℝ))⁻¹ : ℂ)‖ ≤ (ε / 6) * (N : ℝ) / Real.log (N : ℝ) := by
      rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hlogN_pos.le), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hS_bound N (by omega)) (inv_nonneg.mpr hlogN_pos.le)
    have h2 : ‖∑ n ∈ Finset.Icc 2 (N - 1),
        S n * (((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)‖ ≤
        C_init + (ε / 6) * ∑ n ∈ Finset.Icc M (N - 1),
          (n : ℝ) * ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹) := by
      rw [hsplit_Icc, Finset.sum_union hdisj_Icc]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun n hn => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hdiff_nn n (Finset.mem_Icc.mp hn).1)]
      · refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn => ?_
        have hnM : M ≤ n := (Finset.mem_Icc.mp hn).1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hdiff_nn n (by omega)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hS_bound n hnM) (hdiff_nn n (by omega))
    calc ‖S N * ((Real.log (N : ℝ))⁻¹ : ℂ) +
          ∑ n ∈ Finset.Icc 2 (N - 1),
            S n * (((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)‖
        ≤ ‖S N * ((Real.log (N : ℝ))⁻¹ : ℂ)‖ +
          ‖∑ n ∈ Finset.Icc 2 (N - 1),
            S n * (((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ (ε / 6) * (N : ℝ) / Real.log (N : ℝ) +
          (C_init + (ε / 6) * ∑ n ∈ Finset.Icc M (N - 1),
            (n : ℝ) * ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹)) :=
          add_le_add h1 h2
      _ = _ := by ring
  have hrev_bound : ∑ n ∈ Finset.Icc M (N - 1),
      (n : ℝ) * ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹) ≤
      (M : ℝ) / Real.log (M : ℝ) + ∑ n ∈ Finset.Icc 2 N, (Real.log (n : ℝ))⁻¹ := by
    have htele : ∀ K : ℕ, M ≤ K →
        ∑ n ∈ Finset.Icc M K,
          (n : ℝ) * ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹) =
        (M : ℝ) * (Real.log (M : ℝ))⁻¹ - (K : ℝ) * (Real.log ((K + 1 : ℕ) : ℝ))⁻¹ +
        ∑ n ∈ Finset.Icc (M + 1) K, (Real.log (n : ℝ))⁻¹ := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base =>
        have hempty : Finset.Icc (M + 1) M = ∅ := by
          ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [Finset.Icc_self, Finset.sum_singleton, hempty, Finset.sum_empty, add_zero]
        ring
      | succ k hk ih =>
        have hIcc1 : Finset.Icc M (k + 1) = insert (k + 1) (Finset.Icc M k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc2 : Finset.Icc (M + 1) (k + 1) = insert (k + 1) (Finset.Icc (M + 1) k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc1, Finset.sum_insert (by simp), ih, hIcc2, Finset.sum_insert (by simp)]
        push_cast
        ring
    rw [htele (N - 1) (by omega)]
    have hsub_neg : 0 ≤ ((N - 1 : ℕ) : ℝ) * (Real.log (((N - 1) + 1 : ℕ) : ℝ))⁻¹ := by
      have : (N - 1) + 1 = N := by omega
      rw [this]
      positivity
    have hsub_Icc : Finset.Icc (M + 1) (N - 1) ⊆ Finset.Icc 2 N := by
      intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    have hsum_le : ∑ n ∈ Finset.Icc (M + 1) (N - 1), (Real.log (n : ℝ))⁻¹ ≤
        ∑ n ∈ Finset.Icc 2 N, (Real.log (n : ℝ))⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun n hn _ => by
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        exact inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n))
    rw [div_eq_mul_inv]
    linarith
  have hsum_inv := sum_inv_log_le N hN_ge_4
  have h1 := hN₁ N hN_ge_N1
  have h2 := hN₂ N hN_ge_N2
  have h3 := hN₃ N hN_ge_N3
  have hcancel : (Real.log (N : ℝ) / (N : ℝ)) * ((ε / 6) * (N : ℝ) / Real.log (N : ℝ)) = ε / 6 := by
    field_simp [hN_pos.ne', hlogN_pos.ne']
  have hcancel2 : (Real.log (N : ℝ) / (N : ℝ)) * ((ε / 6) * (2 * (N : ℝ) / Real.log (N : ℝ))) =
      ε / 3 := by
    field_simp [hN_pos.ne', hlogN_pos.ne']
    ring
  have hfinal_le : (Real.log (N : ℝ) / (N : ℝ)) *
      ‖S N * ((Real.log (N : ℝ))⁻¹ : ℂ) +
        ∑ n ∈ Finset.Icc 2 (N - 1),
          S n * (((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)‖ ≤
      (Real.log (N : ℝ) / (N : ℝ)) *
        ((ε / 6) * (N : ℝ) / Real.log (N : ℝ) + C_init +
          (ε / 6) * ((M : ℝ) / Real.log (M : ℝ) +
            (Real.sqrt (N : ℝ) / Real.log 2 + 2 * (N : ℝ) / Real.log (N : ℝ)))) := by
    refine mul_le_mul_of_nonneg_left ?_ hscale_pos.le
    have hstep2 : (ε / 6) * ∑ n ∈ Finset.Icc M (N - 1),
        (n : ℝ) * ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹) ≤
        (ε / 6) * ((M : ℝ) / Real.log (M : ℝ) +
          (Real.sqrt (N : ℝ) / Real.log 2 + 2 * (N : ℝ) / Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (hrev_bound.trans (by linarith [hsum_inv])) (by linarith)
    linarith
  have hexpand : (Real.log (N : ℝ) / (N : ℝ)) *
      ((ε / 6) * (N : ℝ) / Real.log (N : ℝ) + C_init +
        (ε / 6) * ((M : ℝ) / Real.log (M : ℝ) +
          (Real.sqrt (N : ℝ) / Real.log 2 + 2 * (N : ℝ) / Real.log (N : ℝ)))) =
      (Real.log (N : ℝ) / (N : ℝ)) * ((ε / 6) * (N : ℝ) / Real.log (N : ℝ)) +
      (Real.log (N : ℝ) / (N : ℝ)) * C_init +
      (ε / 6) * (Real.log (N : ℝ) / (N : ℝ)) * ((M : ℝ) / Real.log (M : ℝ)) +
      (ε / 6) * (Real.log (N : ℝ) / (N : ℝ)) * (Real.sqrt (N : ℝ) / Real.log 2) +
      (Real.log (N : ℝ) / (N : ℝ)) * ((ε / 6) * (2 * (N : ℝ) / Real.log (N : ℝ))) := by ring
  rw [hexpand, hcancel, hcancel2] at hfinal_le
  linarith

/-- **Log-Weighted to Unweighted Prime Sum Cancellation (`o(N)` ⇒ `o(N / log N)`, P2 §4.3):**
Given `b 1 = 0` and `N⁻¹ ∑_{1 ≤ n ≤ N} b(n) log n → 0`, we obtain
`((N : ℝ) / Real.log N : ℂ)⁻¹ * ∑_{1 ≤ n ≤ N} b(n) → 0` as `N → ∞`. -/
theorem thm_H_log_weighted_to_prime_sum {b : ℕ → ℂ} (hb1 : b 1 = 0)
    (hlog : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, b n * (Real.log (n : ℝ) : ℂ))
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (((N : ℝ) / Real.log (N : ℝ) : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, b n)
      atTop (𝓝 0) := by
  have hlog2 : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 2 N, b n * (Real.log (n : ℝ) : ℂ))
      atTop (𝓝 0) := by
    refine hlog.congr' (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
    congr 1
    have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), hb1, zero_mul, zero_add]
  have habel := abel_partial_summation_prime_cancellation hlog2
  refine habel.congr' (eventually_atTop.mpr ⟨2, fun N hN => ?_⟩)
  dsimp only
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), hb1, zero_add]
  rw [← Complex.ofReal_inv, inv_div]

/-! ### Part 5: End-to-End Upgraded Corollary H Deduction & Concrete Witness (P2 §4.3) -/

/-- Upgraded Corollary H analytic input eliminating the external `wiener_ikehara` assumption
and incorporating an explicit field-degree bound `fieldDeg` on places per prime norm `q ≥ 2`
together with an explicit nonnegative comparison series `baseWeight` and pole-subtracted
boundary remainder `baseRem`. -/
structure CorHTauCetiInput where
  /-- Degree of the base number field, bounding the number of places at each prime norm `q ≥ 2`. -/
  fieldDeg : ℕ
  /-- Explicit nonnegative comparison weight `a₀(n)` (e.g. `∑_{q_w = n} log q_w`). -/
  baseWeight : ℕ → ℝ
  baseSeries : ℂ → ℂ
  baseRem : ℂ → ℂ
  baseResidue : ℝ
  baseWeight_nonneg : ∀ᶠ n in atTop, 0 ≤ baseWeight n
  baseSeries_hasSum : ∀ s : ℂ, 1 < s.re →
    LSeriesHasSum (fun n => (baseWeight n : ℂ)) s (baseSeries s)
  baseRem_cont : ContinuousOn baseRem {s : ℂ | 1 ≤ s.re}
  baseRem_eq : ∀ s : ℂ, 1 < s.re → baseRem s = baseSeries s - (baseResidue : ℂ) / (s - 1)
  /-- Unweighted degree-1 prime coefficients `b(m₁, m₂, n) = ∑_{q_w = n} b_{m₁, m₂, w}` (`b _ _ 1 = 0`). -/
  primeCoeff : ℕ → ℕ → ℕ → ℂ
  primeCoeff_one : ∀ m₁ m₂ : ℕ, primeCoeff m₁ m₂ 1 = 0
  /-- Higher-power Euler-logarithm coefficients `cPow(m₁, m₂, q, k)` (`q ≥ 2`, `k ≥ 2`). -/
  higherPowerCoeff : ℕ → ℕ → ℕ → ℕ → ℂ
  /-- Representation dimension bound `D(m₁, m₂) ≥ 0` from temperedness. -/
  dimBound : ℕ → ℕ → ℝ
  dimBound_nonneg : ∀ m₁ m₂ : ℕ, 0 ≤ dimBound m₁ m₂
  /-- Explicit degree-bounded tempered estimate on the higher-power `-L'/L` terms (`q ≥ 2`, `k ≥ 2`). -/
  higherPower_bound : ∀ m₁ m₂ : ℕ, (m₁, m₂) ≠ (0, 0) →
    ∀ q k : ℕ, 2 ≤ q → 2 ≤ k →
      ‖higherPowerCoeff m₁ m₂ q k‖ ≤
        (fieldDeg : ℝ) * dimBound m₁ m₂ * Real.log (q : ℝ)
  /-- Domination of degree-1 log-weighted coefficients by `dimBound * baseWeight`. -/
  coeff_dom : ∀ m₁ m₂ : ℕ, (m₁, m₂) ≠ (0, 0) →
    ∀ᶠ n in atTop,
      ‖primeCoeff m₁ m₂ n * (Real.log (n : ℝ) : ℂ)‖ ≤ dimBound m₁ m₂ * baseWeight n
  /-- Degree-1 prime Dirichlet series converges on `Re s > 1`. -/
  primeSeries : ℕ → ℕ → ℂ → ℂ
  primeSeries_hasSum : ∀ m₁ m₂ : ℕ, (m₁, m₂) ≠ (0, 0) →
    ∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (fun n => primeCoeff m₁ m₂ n * (Real.log (n : ℝ) : ℂ)) s (primeSeries m₁ m₂ s)
  /-- Theorem G: negative logarithmic derivative `primeSeries + LSeries (eulerHigherTail cPow)`
  extends continuously across `Re s = 1` for every nontrivial mode `(m₁, m₂) ≠ (0, 0)`. -/
  negLogDerivExt : ℕ → ℕ → ℂ → ℂ
  thmG_logDeriv_cont : ∀ m₁ m₂ : ℕ, (m₁, m₂) ≠ (0, 0) →
    ContinuousOn (negLogDerivExt m₁ m₂) {s : ℂ | 1 ≤ s.re}
  thmG_logDeriv_eq : ∀ m₁ m₂ : ℕ, (m₁, m₂) ≠ (0, 0) →
    ∀ s : ℂ, 1 < s.re →
      negLogDerivExt m₁ m₂ s =
        primeSeries m₁ m₂ s + _root_.LSeries (eulerHigherTail (higherPowerCoeff m₁ m₂)) s

/-- **Upgraded Corollary H Analytic Cancellation (`cor_H_tauceti_wiener_ikehara`, P2 §4.3):**
From Theorem G's boundary regularity across `Re s = 1`, the explicit degree-bounded tempered
higher-power Euler tail, and the explicitly normalized comparison series `baseWeight`, proves
both logarithmically weighted `o(N)` cancellation AND unweighted `o(N / log N)` prime-sum
cancellation for EVERY nontrivial mode `(m₁, m₂) ≠ (0, 0)`, directly via
`TauCeti.LSeries.wienerIkehara_of_eventually_nonneg` and discrete Abel summation. -/
theorem cor_H_tauceti_wiener_ikehara (inp : CorHTauCetiInput)
    (m₁ m₂ : ℕ) (hne : (m₁, m₂) ≠ (0, 0)) :
    Tendsto (fun N : ℕ =>
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, inp.primeCoeff m₁ m₂ n * (Real.log (n : ℝ) : ℂ))
      atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ =>
        (((N : ℝ) / Real.log (N : ℝ) : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, inp.primeCoeff m₁ m₂ n)
      atTop (𝓝 0) := by
  have htail := euler_higher_power_tail_summable_of_deg_bound
    (inp.dimBound_nonneg m₁ m₂) (inp.higherPower_bound m₁ m₂ hne)
  have htail_cont1 :
      ContinuousOn (_root_.LSeries (eulerHigherTail (inp.higherPowerCoeff m₁ m₂)))
        {s : ℂ | 1 ≤ s.re} :=
    htail.2.mono (fun s hs => by
      change (1 : ℝ) / 2 < s.re
      have hs' : 1 ≤ s.re := hs
      linarith)
  let G_F : ℂ → ℂ := fun s =>
    inp.negLogDerivExt m₁ m₂ s - _root_.LSeries (eulerHigherTail (inp.higherPowerCoeff m₁ m₂)) s
  have hGF_cont : ContinuousOn G_F {s : ℂ | 1 ≤ s.re} :=
    (inp.thmG_logDeriv_cont m₁ m₂ hne).sub htail_cont1
  have hGF_eq : ∀ s : ℂ, 1 < s.re → G_F s = inp.primeSeries m₁ m₂ s := by
    intro s hs
    simp only [G_F, inp.thmG_logDeriv_eq m₁ m₂ hne s hs, add_sub_cancel_right]
  have hlog_cancel :
      Tendsto (fun N : ℕ =>
          (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, inp.primeCoeff m₁ m₂ n * (Real.log (n : ℝ) : ℂ))
        atTop (𝓝 0) := by
    have hreal := wienerIkehara_complex_cancellation
      inp.baseWeight_nonneg inp.baseSeries_hasSum inp.baseRem_cont inp.baseRem_eq
      (inp.coeff_dom m₁ m₂ hne) (inp.primeSeries_hasSum m₁ m₂ hne) hGF_cont hGF_eq
    refine (hreal.comp tendsto_natCast_atTop_atTop).congr fun N => ?_
    simp
  exact ⟨hlog_cancel, thm_H_log_weighted_to_prime_sum (inp.primeCoeff_one m₁ m₂) hlog_cancel⟩

/-- Concrete inhabitation witness showing `CorHTauCetiInput` is non-vacuously satisfiable. -/
theorem nv_corH_tauceti_input : Nonempty CorHTauCetiInput := by
  refine ⟨{
    fieldDeg := 2
    baseWeight := fun _ => 0
    baseSeries := fun _ => 0
    baseRem := fun _ => 0
    baseResidue := 0
    baseWeight_nonneg := Filter.Eventually.of_forall fun _ => le_rfl
    baseSeries_hasSum := fun s _ => by
      have : (fun n => _root_.LSeries.term (fun _ => (0 : ℂ)) s n) = fun _ => 0 := by
        funext n
        rcases eq_or_ne n 0 with rfl | hn
        · simp [_root_.LSeries.term_zero]
        · simp [_root_.LSeries.term_of_ne_zero hn]
      simp [LSeriesHasSum, this]
    baseRem_cont := continuousOn_const
    baseRem_eq := fun _ _ => by simp
    primeCoeff := fun _ _ _ => 0
    primeCoeff_one := fun _ _ => rfl
    higherPowerCoeff := fun _ _ _ _ => 0
    dimBound := fun _ _ => 1
    dimBound_nonneg := fun _ _ => by norm_num
    higherPower_bound := fun _ _ _ q _ hq _ => by
      simp only [norm_zero]
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
      positivity
    coeff_dom := fun _ _ _ => Filter.Eventually.of_forall fun _ => by simp
    primeSeries := fun _ _ _ => 0
    primeSeries_hasSum := fun _ _ _ s _ => by
      have h0 : (fun n : ℕ => (0 : ℂ) * (Real.log (n : ℝ) : ℂ)) = fun _ => 0 := by
        funext n; simp
      rw [h0]
      have : (fun n : ℕ => _root_.LSeries.term (fun _ => (0 : ℂ)) s n) = fun _ => 0 := by
        funext n
        rcases eq_or_ne n 0 with rfl | hn
        · simp [_root_.LSeries.term_zero]
        · simp [_root_.LSeries.term_of_ne_zero hn]
      simp [LSeriesHasSum, this]
    negLogDerivExt := fun _ _ _ => 0
    thmG_logDeriv_cont := fun _ _ _ => continuousOn_const
    thmG_logDeriv_eq := fun _ _ _ s _ => by
      have ht0 : eulerHigherTail (fun _ _ => (0 : ℂ)) = fun _ => 0 := by
        funext n; simp [eulerHigherTail]
      rw [ht0]
      have h0 : _root_.LSeries (fun _ => (0 : ℂ)) s = 0 := by
        unfold _root_.LSeries
        have : (fun n => _root_.LSeries.term (fun _ => (0 : ℂ)) s n) = fun _ => 0 := by
          funext n
          rcases eq_or_ne n 0 with rfl | hn
          · simp [_root_.LSeries.term_zero]
          · simp [_root_.LSeries.term_of_ne_zero hn]
        rw [this, tsum_zero]
      simp [h0]
  }⟩

end PermanentAutomorphyTauCeti
