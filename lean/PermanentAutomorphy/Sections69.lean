-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PermanentAutomorphy.Core

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

public section

namespace PermanentAutomorphy

open scoped BigOperators Polynomial

/-! ### Shared Helpers for Sylow 2-Subgroups of `S_a` (`a ≥ 5`) -/

private lemma sylow2_odd_index {a : ℕ}
    (H : Sylow 2 (Equiv.Perm (Fin a))) :
    ¬ (2 ∣ H.toSubgroup.index) := by
  have hcard : Nat.card H.toSubgroup =
      2 ^ (Nat.card (Equiv.Perm (Fin a))).factorization 2 := H.card_eq_multiplicity
  have hmul : Nat.card H.toSubgroup * H.toSubgroup.index =
      Nat.card (Equiv.Perm (Fin a)) := Subgroup.card_mul_index H.toSubgroup
  have hne : Nat.card (Equiv.Perm (Fin a)) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_ne_zero
  intro h2
  have hpow : 2 ^ ((Nat.card (Equiv.Perm (Fin a))).factorization 2 + 1) ∣
      Nat.card (Equiv.Perm (Fin a)) := by
    rw [pow_succ, ← hcard, ← hmul]
    exact mul_dvd_mul_left _ h2
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp hpow
  omega

private lemma sylow2_exists_odd_perm {a : ℕ} (ha : 5 ≤ a)
    (H : Sylow 2 (Equiv.Perm (Fin a))) :
    ∃ h ∈ H.toSubgroup, Equiv.Perm.sign h = -1 := by
  have hodd := sylow2_odd_index H
  have hnotle : ¬ (H.toSubgroup ≤ alternatingGroup (Fin a)) := by
    intro hle
    have hdiv : (alternatingGroup (Fin a)).index ∣ H.toSubgroup.index :=
      Subgroup.index_dvd_of_le hle
    have hidx : (alternatingGroup (Fin a)).index = 2 := by
      have : Nontrivial (Fin a) := Fin.nontrivial_iff_two_le.mpr (by omega)
      exact alternatingGroup.index_eq_two
    rw [hidx] at hdiv
    exact hodd hdiv
  obtain ⟨h, hhH, hhA⟩ : ∃ h ∈ H.toSubgroup, h ∉ alternatingGroup (Fin a) :=
    Set.not_subset.mp hnotle
  refine ⟨h, hhH, ?_⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign h) with hs | hs
  · exfalso
    exact hhA (Equiv.Perm.mem_alternatingGroup.mpr hs)
  · exact hs

private lemma sylow2_mul_alt {a : ℕ} (ha : 5 ≤ a)
    (H : Sylow 2 (Equiv.Perm (Fin a))) (g : Equiv.Perm (Fin a)) :
    ∃ u ∈ alternatingGroup (Fin a), ∃ h ∈ H.toSubgroup, u * h = g := by
  obtain ⟨h, hhH, hsign_h⟩ := sylow2_exists_odd_perm ha H
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg
  · exact ⟨g, Equiv.Perm.mem_alternatingGroup.mpr hg, 1, H.toSubgroup.one_mem, mul_one g⟩
  · refine ⟨g * h⁻¹, ?_, h, hhH, by group⟩
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hg, hsign_h]
    simp

private lemma sylow2_ne_top {a : ℕ} (ha : 5 ≤ a)
    (H : Sylow 2 (Equiv.Perm (Fin a))) :
    H.toSubgroup ≠ ⊤ := by
  intro htop
  have h3dvd : 3 ∣ Nat.card (Equiv.Perm (Fin a)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    exact Nat.dvd_factorial (by norm_num) (by omega)
  have hcard : Nat.card H.toSubgroup = Nat.card (Equiv.Perm (Fin a)) := by
    rw [htop]
    exact Subgroup.card_top
  have hpg : IsPGroup 2 H.toSubgroup := H.isPGroup'
  obtain ⟨k, hk⟩ := hpg.exists_card_eq
  rw [hcard] at hk
  rw [hk] at h3dvd
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3dvd
  omega

private lemma alternatingGroup_isSimple {a : ℕ} (ha : 5 ≤ a) :
    IsSimpleGroup (alternatingGroup (Fin a)) := by
  exact alternatingGroup.isSimpleGroup (by simpa using ha)

/-! ### Theorem #10: Brauer Parity, Quadratic Centralizer, Two-Prime Pigeonhole, Lattice Disjointness -/

/-- P1 §§6.1–6.2: Brauer even relative degree parity, quadratic-field exponent
`q² - 1` with surjective norm `𝔽_{q²}ˣ → 𝔽_qˣ`, two-prime pigeonhole (`r + 2` primes leave
`≥ 2` unramified), and Eq. (6.4) unramified disjointness in a complete lattice. -/
theorem lem_6_1_6_3_brauer_parity_and_quad_centralizer :
    (∀ d_F d_L i : ℕ, 0 < i → 2 * d_F ∣ d_L → i ∣ d_F → 2 ∣ (d_L / i)) ∧
    (∀ (q : ℕ) [Fact (Nat.Prime q)] {K : Type*} [Field K] [Fintype K] [Algebra (ZMod q) K],
      Fintype.card K = q ^ 2 →
      (∀ x : Kˣ, x ^ (q ^ 2 - 1) = 1) ∧
      (∀ y : (ZMod q)ˣ, ∃ x : Kˣ,
        (x : K) ^ (q + 1) = algebraMap (ZMod q) K (y : ZMod q))) ∧
    (∀ (P R : Finset ℕ) (r : ℕ), r + 2 ≤ P.card → (P ∩ R).card ≤ r →
      ∃ p ∈ P \ R, ∃ q ∈ P \ R, p ≠ q) ∧
    (∀ {α : Type*} [CompleteLattice α] (Unram : α → Prop) (K L : α),
      Unram (K ⊓ L) → (∀ E ≤ K, Unram E → E = ⊥) → K ⊓ L = ⊥) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d_F d_L i hi h2dL hidF
    rcases hidF with ⟨k, rfl⟩
    rcases h2dL with ⟨m, rfl⟩
    have hEq : 2 * (i * k) * m = i * (2 * k * m) := by ring
    rw [hEq, Nat.mul_div_cancel_left _ hi]
    exact ⟨k * m, by ring⟩
  · intro q hq K _ _ _ hcard
    classical
    have hqp : Nat.Prime q := hq.out
    have hq2 : 2 ≤ q := hqp.two_le
    have hcard_units : Fintype.card Kˣ = q ^ 2 - 1 := by
      rw [Fintype.card_units, hcard]
    have hpow_one : ∀ x : Kˣ, x ^ (q ^ 2 - 1) = 1 := by
      intro x
      rw [← hcard_units]
      exact pow_card_eq_one
    refine ⟨hpow_one, ?_⟩
    let f : Kˣ →* Kˣ := powMonoidHom (q + 1)
    let emb : (ZMod q)ˣ →* Kˣ := Units.map (algebraMap (ZMod q) K).toMonoidHom
    have hemb_inj : Function.Injective emb := by
      intro a b hab
      apply Units.ext
      apply (algebraMap (ZMod q) K).injective
      exact congrArg Units.val hab
    have hker_le : Nat.card f.ker ≤ q + 1 := by
      have hpoly_ne : (Polynomial.X ^ (q + 1) - 1 : K[X]) ≠ 0 := by
        intro h0
        have hcoeff := congrArg (fun p : K[X] => p.coeff (q + 1)) h0
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_one] at hcoeff
      have hcard_roots : (Polynomial.X ^ (q + 1) - 1 : K[X]).roots.card ≤ q + 1 := by
        have hdeg : (Polynomial.X ^ (q + 1) - 1 : K[X]).natDegree ≤ q + 1 := by
          compute_degree!
        exact (Polynomial.card_roots' _).trans hdeg
      let rfin : Finset K := (Polynomial.X ^ (q + 1) - 1 : K[X]).roots.toFinset
      let g : f.ker → rfin := fun x => ⟨(x.1 : K), by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
        have hx : x.1 ^ (q + 1) = 1 := x.2
        have hx' : (x.1 : K) ^ (q + 1) = 1 := by
          rw [← Units.val_pow_eq_pow_val, hx, Units.val_one]
        simp [hx']⟩
      have hg_inj : Function.Injective g := by
        intro a b hab
        apply Subtype.ext
        apply Units.ext
        exact congrArg Subtype.val hab
      calc Nat.card f.ker
          ≤ Nat.card rfin := Nat.card_le_card_of_injective g hg_inj
        _ = rfin.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        _ ≤ (Polynomial.X ^ (q + 1) - 1 : K[X]).roots.card := Multiset.toFinset_card_le _
        _ ≤ q + 1 := hcard_roots
    have hrange_ge : q - 1 ≤ Nat.card f.range := by
      have hmul : Nat.card f.range * Nat.card f.ker = q ^ 2 - 1 := by
        have h1 : Nat.card f.ker * f.ker.index = Nat.card Kˣ := Subgroup.card_mul_index f.ker
        have h2 : Nat.card f.range = f.ker.index := by
          have e := QuotientGroup.quotientKerEquivRange f
          rw [← Nat.card_congr e.toEquiv]
          exact (Subgroup.index_eq_card f.ker).symm
        rw [h2, mul_comm, h1, Nat.card_eq_fintype_card, hcard_units]
      have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
        ring
      have hpos : 0 < Nat.card f.ker := Nat.card_pos
      nlinarith
    have hpoly_q1_ne : (Polynomial.X ^ (q - 1) - 1 : K[X]) ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun p : K[X] => p.coeff (q - 1)) h0
      have hq1_ne : q - 1 ≠ 0 := by omega
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hq1_ne] at hcoeff
    let rootsFinset : Finset K := (Polynomial.X ^ (q - 1) - 1 : K[X]).roots.toFinset
    have hroots_le : rootsFinset.card ≤ q - 1 := by
      have hdeg : (Polynomial.X ^ (q - 1) - 1 : K[X]).natDegree ≤ q - 1 := by
        compute_degree!
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)
    let embFinset : Finset K := Finset.univ.image (fun y : (ZMod q)ˣ => (emb y : K))
    have hemb_sub : embFinset ⊆ rootsFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_q1_ne, Polynomial.IsRoot.def]
      have hy : y ^ (q - 1) = 1 := by
        have hc : Fintype.card (ZMod q)ˣ = q - 1 := by
          rw [Fintype.card_units, ZMod.card q]
        rw [← hc]
        exact pow_card_eq_one
      have hy' : (y : ZMod q) ^ (q - 1) = 1 := by
        rw [← Units.val_pow_eq_pow_val, hy, Units.val_one]
      simp [emb, ← map_pow, hy']
    have hemb_card : embFinset.card = q - 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => hemb_inj (Units.ext h))]
      rw [Finset.card_univ, Fintype.card_units, ZMod.card q]
    have hemb_eq_roots : embFinset = rootsFinset :=
      Finset.eq_of_subset_of_card_le hemb_sub (by omega)
    let fFinset : Finset K := Finset.univ.image (fun x : Kˣ => (f x : K))
    have hf_sub : fFinset ⊆ rootsFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_q1_ne, Polynomial.IsRoot.def]
      have hpow : (f x) ^ (q - 1) = 1 := by
        change (x ^ (q + 1)) ^ (q - 1) = 1
        rw [← pow_mul]
        have hfac : (q + 1) * (q - 1) = q ^ 2 - 1 := by
          zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
          ring
        rw [hfac]
        exact hpow_one x
      have hpow' : (f x : K) ^ (q - 1) = 1 := by
        rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
      simp [hpow']
    have hf_card_ge : q - 1 ≤ fFinset.card := by
      let g2 : f.range → fFinset := fun u => ⟨(u.1 : K), by
        rcases u.2 with ⟨x, hx⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by rw [hx]⟩⟩
      have hg2_inj : Function.Injective g2 := by
        intro a b hab
        apply Subtype.ext
        apply Units.ext
        exact congrArg Subtype.val hab
      have hle : Nat.card f.range ≤ Nat.card fFinset := Nat.card_le_card_of_injective g2 hg2_inj
      have hcard_f : Nat.card fFinset = fFinset.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      rw [hcard_f] at hle
      exact hrange_ge.trans hle
    have hf_eq_roots : fFinset = rootsFinset :=
      Finset.eq_of_subset_of_card_le hf_sub (by omega)
    intro y
    have hmem : (emb y : K) ∈ fFinset := by
      rw [hf_eq_roots, ← hemb_eq_roots]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ y)
    rcases Finset.mem_image.mp hmem with ⟨x, _, hval⟩
    refine ⟨x, ?_⟩
    have hx' : (x : K) ^ (q + 1) = (f x : K) := by
      change (x : K) ^ (q + 1) = ((x ^ (q + 1) : Kˣ) : K)
      rw [Units.val_pow_eq_pow_val]
    rw [hx', hval]
    rfl
  · intro P R r hP hPR
    have hadd : (P \ R).card + (P ∩ R).card = P.card := Finset.card_sdiff_add_card_inter P R
    have hlt : 1 < (P \ R).card := by omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hlt
    exact ⟨p, hp, q, hq, hpq⟩
  · intro α _ Unram K L hU hK
    exact hK (K ⊓ L) inf_le_left hU

/-! ### Theorem #12: Lemma 7.1 Sylow-2 Compositum Disjointness -/

/-- Section 7.1, Lemma 7.1: in a finite product `∏ S_{N_j}` (`N_j ≥ 5`), any normal subgroup `M`
whose quotient excludes every `A_{N_j}` as a section satisfies `M ⊔ ∏ H_j = ⊤` for any choice of
Sylow 2-subgroups `H_j ≤ S_{N_j}` (linear disjointness of `B_1 ⋯ B_r` from `T_d(P)`). -/
theorem lem_7_1_sylow_compositum_disjoint :
    ∀ {ι : Type*} [Fintype ι] (N : ι → ℕ), (∀ j, 5 ≤ N j) →
      ∀ (H : ∀ j, Sylow 2 (Equiv.Perm (Fin (N j))))
        (M : Subgroup (∀ j, Equiv.Perm (Fin (N j)))) [M.Normal],
        (∀ j, NoSection (alternatingGroup (Fin (N j)))
          ((∀ k, Equiv.Perm (Fin (N k))) ⧸ M)) →
        M ⊔ Subgroup.pi Set.univ (fun j => (H j).toSubgroup) = ⊤ := by
  intro ι _ N hN H M hM hNoSec
  classical
  have hsingle : ∀ (j : ι) (u : Equiv.Perm (Fin (N j))),
      u ∈ alternatingGroup (Fin (N j)) → Pi.mulSingle j u ∈ M := by
    intro j u hu
    let inc : alternatingGroup (Fin (N j)) →* (∀ k, Equiv.Perm (Fin (N k))) :=
      (MonoidHom.mulSingle (fun k => Equiv.Perm (Fin (N k))) j).comp
        (alternatingGroup (Fin (N j))).subtype
    let ψ : alternatingGroup (Fin (N j)) →* ((∀ k, Equiv.Perm (Fin (N k))) ⧸ M) :=
      (QuotientGroup.mk' M).comp inc
    have : IsSimpleGroup (alternatingGroup (Fin (N j))) := alternatingGroup_isSimple (hN j)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker with hbot | htop
    · exfalso
      apply hNoSec j
      have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
      let e : alternatingGroup (Fin (N j)) ≃* ψ.range := MulEquiv.ofBijective
        ψ.rangeRestrict ⟨fun x y h => hinj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
      exact ⟨ψ.range, e.symm.toMonoidHom, e.symm.surjective⟩
    · have hmem_ker : (⟨u, hu⟩ : alternatingGroup (Fin (N j))) ∈ ψ.ker := by
        rw [htop]
        trivial
      rw [MonoidHom.mem_ker] at hmem_ker
      exact (QuotientGroup.eq_one_iff _).mp hmem_ker
  have hAlt_le_M : Subgroup.pi Set.univ (fun j => alternatingGroup (Fin (N j))) ≤ M := by
    have hstep : ∀ s : Finset ι,
        ∀ a : ∀ k, Equiv.Perm (Fin (N k)),
          a ∈ Subgroup.pi Set.univ (fun k => alternatingGroup (Fin (N k))) →
          (∀ j, j ∉ s → a j = 1) → a ∈ M := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro a _ h1
        have ha1 : a = 1 := funext fun j => h1 j (Finset.notMem_empty j)
        rw [ha1]
        exact M.one_mem
      | @insert j s hj ih =>
        intro a ha h1
        let a' : ∀ k, Equiv.Perm (Fin (N k)) := Function.update a j 1
        have ha' : a' ∈ Subgroup.pi Set.univ (fun k => alternatingGroup (Fin (N k))) := by
          intro k _
          by_cases hk : k = j
          · subst hk; simp [a']
          · simp [a', hk, ha k (Set.mem_univ k)]
        have ha'_mem : a' ∈ M := by
          apply ih a' ha'
          intro k hk
          by_cases hkj : k = j
          · subst hkj; simp [a']
          · simp [a', hkj, h1 k (by simp [hkj, hk])]
        have hdecomp : a = Pi.mulSingle j (a j) * a' := by
          funext k
          by_cases hk : k = j
          · subst hk; simp [a']
          · simp [a', hk]
        rw [hdecomp]
        exact M.mul_mem (hsingle j (a j) (ha j (Set.mem_univ j))) ha'_mem
    intro a ha
    exact hstep Finset.univ a ha (fun j hj => (hj (Finset.mem_univ j)).elim)
  rw [eq_top_iff]
  intro g _
  have hdecomp : ∀ j : ι, ∃ a ∈ alternatingGroup (Fin (N j)), ∃ h ∈ (H j).toSubgroup,
      a * h = g j := fun j => sylow2_mul_alt (hN j) (H j) (g j)
  choose a ha h hh hmul using hdecomp
  have hg : g = a * h := funext fun j => (hmul j).symm
  rw [hg]
  refine Subgroup.mul_mem _ ?_ ?_
  · exact Subgroup.mem_sup_left (hAlt_le_M (fun j _ => ha j))
  · exact Subgroup.mem_sup_right (fun j _ => hh j)

/-! ### Helper for Theorem #16(b): Galois Interval Identity `Y = Z ⊔ (L_* ⊓ Y)` -/

private lemma galois_interval_identity {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (Z L_star Y : IntermediateField F Ω)
    [FiniteDimensional F L_star] [IsGalois F L_star]
    (hZY : Z ≤ Y) (hYle : Y ≤ Z ⊔ L_star) :
    Y = Z ⊔ (L_star ⊓ Y) := by
  apply le_antisymm _ (sup_le hZY inf_le_right)
  let K : IntermediateField F Ω := Z ⊔ L_star
  have hZK : Z ≤ K := le_sup_left
  have hLK : L_star ≤ K := le_sup_right
  let : Algebra Z K := (IntermediateField.inclusion hZK).toAlgebra
  let : Algebra L_star K := (IntermediateField.inclusion hLK).toAlgebra
  have : IsScalarTower F Z K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower F L_star K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨p, hp_sep, hp_sf⟩ := IsGalois.is_separable_splitting_field F L_star
  let P : Z[X] := p.map (algebraMap F Z)
  have hP_sep : P.Separable := hp_sep.map
  have hP_splits : (P.map (algebraMap Z K)).Splits := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq F Z K,
      IsScalarTower.algebraMap_eq F L_star K, ← Polynomial.map_map]
    exact hp_sf.splits.map (algebraMap L_star K)
  have hP_ne : P ≠ 0 := Polynomial.map_ne_zero hp_sep.ne_zero
  have hK_gen : Algebra.adjoin Z (P.rootSet K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hL_in_adj : ∀ y : L_star, (algebraMap L_star K y) ∈ Algebra.adjoin Z (P.rootSet K) := by
      have hsub : Algebra.adjoin F (p.rootSet L_star) ≤
          ((Algebra.adjoin Z (P.rootSet K)).restrictScalars F).comap
            (IsScalarTower.toAlgHom F L_star K) := by
        rw [Algebra.adjoin_le_iff]
        intro r hr
        change algebraMap L_star K r ∈ Algebra.adjoin Z (P.rootSet K)
        apply Algebra.subset_adjoin
        rw [Polynomial.mem_rootSet_of_ne hP_ne]
        have hr0 : Polynomial.aeval r p = 0 := (Polynomial.mem_rootSet_of_ne hp_sep.ne_zero).mp hr
        have hcomp : Polynomial.aeval (algebraMap L_star K r) P =
            algebraMap L_star K (Polynomial.aeval r p) := by
          rw [Polynomial.aeval_map_algebraMap]
          have hmap : (algebraMap Z K).comp (algebraMap F Z) =
              (algebraMap L_star K).comp (algebraMap F L_star) := by ext c; rfl
          change Polynomial.eval₂ ((algebraMap Z K).comp (algebraMap F Z))
            (algebraMap L_star K r) p = _
          rw [hmap]
          exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom F L_star K) r p
        rw [hcomp, hr0, map_zero]
      intro y
      have hy : y ∈ Algebra.adjoin F (p.rootSet L_star) := by rw [hp_sf.adjoin_rootSet]; trivial
      exact hsub hy
    let A : Subalgebra Z K := Algebra.adjoin Z (P.rootSet K)
    have hA_le_int : A ≤ integralClosure Z K := by
      rw [Algebra.adjoin_le_iff]
      intro r hr
      change IsIntegral Z r
      have hr0 : Polynomial.aeval r P = 0 := (Polynomial.mem_rootSet_of_ne hP_ne).mp hr
      exact IsAlgebraic.isIntegral ⟨P, hP_ne, hr0⟩
    have hA_inv : ∀ u : K, u ∈ A → u⁻¹ ∈ A := by
      intro u hu
      have hu_intK : IsIntegral Z u := hA_le_int hu
      by_cases hu0 : u = 0
      · subst hu0; simp
      · have hcoeff0 : (minpoly Z u).coeff 0 ≠ 0 := by
          intro hc0
          have hX : Polynomial.X ∣ minpoly Z u := Polynomial.X_dvd_iff.mpr hc0
          rcases hX with ⟨q, hq⟩
          have hirr := minpoly.irreducible hu_intK
          rcases hirr.isUnit_or_isUnit hq with hXu | hqu
          · exact Polynomial.not_isUnit_X hXu
          · have h0 := minpoly.aeval Z u
            rw [hq, map_mul, Polynomial.aeval_X] at h0
            have hq0 : Polynomial.aeval u q = 0 := (mul_eq_zero.mp h0).resolve_left hu0
            obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp
              (Polynomial.natDegree_eq_zero_of_isUnit hqu)
            rw [← hc, Polynomial.aeval_C] at hq0
            have hc0' : c = 0 := (algebraMap Z K).injective (by simpa using hq0)
            subst hc0'
            exact hqu.ne_zero (by simpa using hc.symm)
        let q : Z[X] := (minpoly Z u).divX
        have hsplit : minpoly Z u = Polynomial.C ((minpoly Z u).coeff 0) + Polynomial.X * q := by
          rw [add_comm, mul_comm]
          exact (Polynomial.divX_mul_X_add (minpoly Z u)).symm
        have h0 : algebraMap Z K ((minpoly Z u).coeff 0) + u * Polynomial.aeval u q = 0 := by
          have := minpoly.aeval Z u
          rw [hsplit, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at this
          exact this
        have hu_inv_eq : u⁻¹ =
            algebraMap Z K (-((minpoly Z u).coeff 0)⁻¹) * Polynomial.aeval u q := by
          have h1 : u * (algebraMap Z K (-((minpoly Z u).coeff 0)⁻¹) *
              Polynomial.aeval u q) = 1 := by
            have h2 : u * Polynomial.aeval u q = -algebraMap Z K ((minpoly Z u).coeff 0) :=
              eq_neg_of_add_eq_zero_right h0
            calc u * (algebraMap Z K (-((minpoly Z u).coeff 0)⁻¹) * Polynomial.aeval u q)
                = algebraMap Z K (-((minpoly Z u).coeff 0)⁻¹) *
                    (u * Polynomial.aeval u q) := by ring
              _ = algebraMap Z K (-((minpoly Z u).coeff 0)⁻¹) *
                    (-algebraMap Z K ((minpoly Z u).coeff 0)) := by rw [h2]
              _ = algebraMap Z K (((minpoly Z u).coeff 0)⁻¹ * (minpoly Z u).coeff 0) := by
                    simp [map_neg, map_mul]
              _ = 1 := by rw [inv_mul_cancel₀ hcoeff0, map_one]
          exact inv_eq_of_mul_eq_one_right h1
        rw [hu_inv_eq]
        refine A.mul_mem (A.algebraMap_mem _) ?_
        have hval : (Polynomial.aeval (⟨u, hu⟩ : A) q : K) = Polynomial.aeval u q := by
          simp
        rw [← hval]
        exact (Polynomial.aeval (⟨u, hu⟩ : A) q).2
    let S : Subalgebra F Ω := (A.restrictScalars F).map K.val
    let E : IntermediateField F Ω :=
      { carrier := (S : Set Ω)
        mul_mem' := S.mul_mem'
        one_mem' := S.one_mem'
        add_mem' := S.add_mem'
        zero_mem' := S.zero_mem'
        algebraMap_mem' := S.algebraMap_mem'
        inv_mem' := by
          rintro _ ⟨u, hu, rfl⟩
          exact ⟨u⁻¹, hA_inv u hu, map_inv₀ K.val u⟩ }
    have hZ_le : Z ≤ E := fun z hz => ⟨algebraMap Z K ⟨z, hz⟩, A.algebraMap_mem ⟨z, hz⟩, rfl⟩
    have hL_le : L_star ≤ E := fun y hy => ⟨algebraMap L_star K ⟨y, hy⟩, hL_in_adj ⟨y, hy⟩, rfl⟩
    have hK_le : K ≤ E := sup_le hZ_le hL_le
    rcases hK_le x.2 with ⟨u, hu, hux⟩
    exact (Subtype.ext hux : u = x) ▸ hu
  have : Polynomial.IsSplittingField Z K P := ⟨hP_splits, hK_gen⟩
  have : FiniteDimensional Z K := Polynomial.IsSplittingField.finiteDimensional K P
  have : IsGalois Z K := IsGalois.of_separable_splitting_field (p := P) hP_sep
  let liftZ : ∀ E : IntermediateField F Ω, Z ≤ E → E ≤ K → IntermediateField Z K :=
    fun E hZE _ =>
      { carrier := { x : K | (x : Ω) ∈ E }
        mul_mem' := fun ha hb => E.mul_mem ha hb
        one_mem' := E.one_mem
        add_mem' := fun ha hb => E.add_mem ha hb
        zero_mem' := E.zero_mem
        algebraMap_mem' := fun z => hZE z.2
        inv_mem' := fun _ ha => E.inv_mem ha }
  let Y' : IntermediateField Z K := liftZ Y hZY hYle
  let W' : IntermediateField Z K := liftZ (Z ⊔ (L_star ⊓ Y)) le_sup_left
    (sup_le hZK (inf_le_left.trans hLK))
  let res : (K ≃ₐ[Z] K) →* (L_star ≃ₐ[F] L_star) :=
    { toFun := fun σ => (σ.restrictScalars F).restrictNormal L_star
      map_one' := by
        apply AlgEquiv.ext
        intro x
        apply (algebraMap L_star K).injective
        simp
      map_mul' := fun σ τ => by
        apply AlgEquiv.ext
        intro x
        apply (algebraMap L_star K).injective
        have h1 := AlgEquiv.restrictNormal_commutes ((σ * τ).restrictScalars F) L_star x
        have h2 := AlgEquiv.restrictNormal_commutes (τ.restrictScalars F) L_star x
        have h3 := AlgEquiv.restrictNormal_commutes (σ.restrictScalars F) L_star
          ((τ.restrictScalars F).restrictNormal L_star x)
        simp [AlgEquiv.mul_apply] }
  have hres_comm : ∀ (σ : K ≃ₐ[Z] K) (x : L_star),
      ((res σ x : L_star) : Ω) = ((σ ⟨(x : Ω), hLK x.2⟩ : K) : Ω) := by
    intro σ x
    have h := AlgEquiv.restrictNormal_commutes (σ.restrictScalars F) L_star x
    exact congrArg Subtype.val h
  have hres_inj : Function.Injective res := by
    intro σ₁ σ₂ h12
    let EqF : IntermediateField F Ω :=
      { carrier := { x : Ω | ∃ hx : x ∈ K, σ₁ ⟨x, hx⟩ = σ₂ ⟨x, hx⟩ }
        mul_mem' := by
          rintro a b ⟨ha, haeq⟩ ⟨hb, hbeq⟩
          exact ⟨K.mul_mem ha hb, by
            have : (⟨a * b, K.mul_mem ha hb⟩ : K) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
            rw [this, map_mul, map_mul, haeq, hbeq]⟩
        one_mem' := ⟨K.one_mem, by change σ₁ 1 = σ₂ 1; simp⟩
        add_mem' := by
          rintro a b ⟨ha, haeq⟩ ⟨hb, hbeq⟩
          exact ⟨K.add_mem ha hb, by
            have : (⟨a + b, K.add_mem ha hb⟩ : K) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
            rw [this, map_add, map_add, haeq, hbeq]⟩
        zero_mem' := ⟨K.zero_mem, by change σ₁ 0 = σ₂ 0; simp⟩
        algebraMap_mem' := fun c => ⟨K.algebraMap_mem c, by
          have : (⟨algebraMap F Ω c, K.algebraMap_mem c⟩ : K) =
              algebraMap Z K (algebraMap F Z c) := rfl
          rw [this, σ₁.commutes, σ₂.commutes]⟩
        inv_mem' := by
          rintro a ⟨ha, haeq⟩
          exact ⟨K.inv_mem ha, by
            have : (⟨a⁻¹, K.inv_mem ha⟩ : K) = ⟨a, ha⟩⁻¹ := rfl
            rw [this, map_inv₀, map_inv₀, haeq]⟩ }
    have hZ_eq : Z ≤ EqF := fun z hz => ⟨hZK hz, by
      have : (⟨z, hZK hz⟩ : K) = algebraMap Z K ⟨z, hz⟩ := rfl
      rw [this, σ₁.commutes, σ₂.commutes]⟩
    have hL_eq : L_star ≤ EqF := fun x hx => ⟨hLK hx, by
      apply Subtype.ext
      rw [← hres_comm σ₁ ⟨x, hx⟩, ← hres_comm σ₂ ⟨x, hx⟩, h12]⟩
    have hK_eq : K ≤ EqF := sup_le hZ_eq hL_eq
    apply AlgEquiv.ext
    intro x
    rcases hK_eq x.2 with ⟨_, hxeq⟩
    exact hxeq
  let H_Y : Subgroup (K ≃ₐ[Z] K) := Y'.fixingSubgroup
  let H_0 : Subgroup (L_star ≃ₐ[F] L_star) := H_Y.map res
  have hfix_sub : W'.fixingSubgroup ≤ H_Y := by
    intro τ hτ
    have hres_τ : res τ ∈ (IntermediateField.fixedField H_0).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hxY' : (⟨(x : Ω), hLK x.2⟩ : K) ∈ IntermediateField.fixedField H_Y := by
        rw [IntermediateField.mem_fixedField_iff]
        intro σ hσ
        have hmem_H0 : res σ ∈ H_0 := ⟨σ, hσ, rfl⟩
        rw [IntermediateField.mem_fixedField_iff] at hx
        have hxfix : res σ x = x := hx (res σ) hmem_H0
        apply Subtype.ext
        rw [← hres_comm σ x]
        exact congrArg Subtype.val hxfix
      rw [IsGalois.fixedField_fixingSubgroup Y'] at hxY'
      have hxW' : (⟨(x : Ω), hLK x.2⟩ : K) ∈ W' :=
        (le_sup_right : L_star ⊓ Y ≤ Z ⊔ (L_star ⊓ Y)) ⟨x.2, hxY'⟩
      rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
      have hτx : τ ⟨(x : Ω), hLK x.2⟩ = ⟨(x : Ω), hLK x.2⟩ := hτ _ hxW'
      apply Subtype.ext
      rw [hres_comm τ x]
      exact congrArg Subtype.val hτx
    rw [IntermediateField.fixingSubgroup_fixedField H_0] at hres_τ
    rcases hres_τ with ⟨σ, hσY, hσeq⟩
    exact (hres_inj hσeq) ▸ hσY
  have hY'_le_W' : Y' ≤ W' := by
    rw [← IsGalois.fixedField_fixingSubgroup Y', ← IsGalois.fixedField_fixingSubgroup W']
    exact IntermediateField.fixedField_antitone hfix_sub
  intro y hy
  exact hY'_le_W' (x := ⟨y, hYle hy⟩) hy

/-! ### Theorem #16: Block Transitivity (P2 §2.3) and Galois Interval Identity (P2 §2.4) -/

/-- P2 §§2.3–2.4: (a) transitive `A_{N_j}`-conjugation of non-distinguished kernel blocks in
`H₀` forces `N ⊔ H₀ = ⊤` (joint disjointness of conjugate closures from `T_d(P)`); (b) Galois
interval lattice identity `Y = Z ⊔ (L_* ⊓ Y)` for `Z ≤ Y ≤ Z ⊔ L_*` with finite Galois `L_* / F`. -/
theorem lem_8_4_8_5_block_transitivity_and_interval :
    (∀ {G ι : Type*} [Group G] [Fintype ι] (N_deg : ι → ℕ),
      (∀ j, 5 ≤ N_deg j) →
      ∀ (H : ∀ j, Sylow 2 (Equiv.Perm (Fin (N_deg j))))
        (π : G →* (∀ j, Equiv.Perm (Fin (N_deg j)))),
        Function.Surjective π →
        ∀ (H₀ N : Subgroup G) [N.Normal]
          (block : ∀ j, (Equiv.Perm (Fin (N_deg j)) ⧸ (H j).toSubgroup) → Subgroup G),
          H₀.map π = Subgroup.pi Set.univ (fun j => (H j).toSubgroup) →
          Subgroup.pi Set.univ (fun j => alternatingGroup (Fin (N_deg j))) ≤ N.map π →
          π.ker = ⨆ (j : ι) (c : Equiv.Perm (Fin (N_deg j)) ⧸ (H j).toSubgroup), block j c →
          (∀ (g : G) (j : ι) (c : Equiv.Perm (Fin (N_deg j)) ⧸ (H j).toSubgroup),
            (block j c).map (MulAut.conj g) = block j ((π g j) • c)) →
          (∀ (j : ι) (c : Equiv.Perm (Fin (N_deg j)) ⧸ (H j).toSubgroup),
            c ≠ QuotientGroup.mk (1 : Equiv.Perm (Fin (N_deg j))) → block j c ≤ H₀) →
          N ⊔ H₀ = ⊤) ∧
    (∀ {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
      (Z L_star Y : IntermediateField F Ω)
      [FiniteDimensional F L_star] [IsGalois F L_star],
      Z ≤ Y → Y ≤ Z ⊔ L_star → Y = Z ⊔ (L_star ⊓ Y)) := by
  constructor
  · intro G ι _ _ N_deg hN H π _ H₀ N _ block hH₀_map hN_map hker hconj hnonid
    classical
    have hker_le : π.ker ≤ N ⊔ H₀ := by
      rw [hker]
      refine iSup_le fun j => iSup_le fun c => ?_
      by_cases hc : c = QuotientGroup.mk (1 : Equiv.Perm (Fin (N_deg j)))
      · subst hc
        have hne : (H j).toSubgroup ≠ ⊤ := sylow2_ne_top (hN j) (H j)
        obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (N_deg j)), σ ∉ (H j).toSubgroup := by
          by_contra hall
          push Not at hall
          exact hne (eq_top_iff.mpr fun x _ => hall x)
        have hc'_ne : (QuotientGroup.mk σ : Equiv.Perm (Fin (N_deg j)) ⧸ (H j).toSubgroup) ≠
            QuotientGroup.mk 1 := by
          intro heq
          have hmem : (1 : Equiv.Perm (Fin (N_deg j)))⁻¹ * σ ∈ (H j).toSubgroup :=
            QuotientGroup.eq.mp heq.symm
          exact hσ (by simpa using hmem)
        obtain ⟨a, ha, h, hh, hah⟩ := sylow2_mul_alt (hN j) (H j) σ
        have hact : a⁻¹ • (QuotientGroup.mk σ : Equiv.Perm (Fin (N_deg j)) ⧸ (H j).toSubgroup) =
            QuotientGroup.mk 1 := by
          change QuotientGroup.mk (a⁻¹ * σ) = QuotientGroup.mk 1
          rw [QuotientGroup.eq]
          have hcalc : (a⁻¹ * σ)⁻¹ * 1 = h⁻¹ := by
            rw [← hah]
            group
          rw [hcalc]
          exact Subgroup.inv_mem _ hh
        have hmem_pi : Pi.mulSingle j a⁻¹ ∈
            Subgroup.pi Set.univ (fun k => alternatingGroup (Fin (N_deg k))) := by
          intro k _
          by_cases hk : k = j
          · subst hk
            simpa using Subgroup.inv_mem _ ha
          · simp [Pi.mulSingle_eq_of_ne hk]
        rcases hN_map hmem_pi with ⟨n, hnN, hn_pi⟩
        have hconj_eq : (block j (QuotientGroup.mk σ)).map (MulAut.conj n) =
            block j (QuotientGroup.mk 1) := by
          rw [hconj n j (QuotientGroup.mk σ), hn_pi]
          simpa using congrArg (block j) hact
        rw [← hconj_eq]
        rintro _ ⟨x, hx, rfl⟩
        have hx' : x ∈ N ⊔ H₀ := Subgroup.mem_sup_right (hnonid j _ hc'_ne hx)
        have hn' : n ∈ N ⊔ H₀ := Subgroup.mem_sup_left hnN
        change n * x * n⁻¹ ∈ N ⊔ H₀
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hn' hx') (Subgroup.inv_mem _ hn')
      · exact (hnonid j c hc).trans le_sup_right
    have hmap_top : (N ⊔ H₀).map π = ⊤ := by
      rw [Subgroup.map_sup, hH₀_map, eq_top_iff]
      intro g _
      have hdecomp : ∀ j : ι, ∃ a ∈ alternatingGroup (Fin (N_deg j)),
          ∃ h ∈ (H j).toSubgroup, a * h = g j := fun j => sylow2_mul_alt (hN j) (H j) (g j)
      choose a ha h hh hmul using hdecomp
      have hg : g = a * h := funext fun j => (hmul j).symm
      rw [hg]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (hN_map fun j _ => ha j))
        (Subgroup.mem_sup_right fun j _ => hh j)
    rw [eq_top_iff]
    intro g _
    have hmem : π g ∈ (N ⊔ H₀).map π := by rw [hmap_top]; trivial
    rcases hmem with ⟨x, hx, hπx⟩
    have hker_mem : g * x⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hπx, mul_inv_cancel]
    have hg_eq : g = (g * x⁻¹) * x := by group
    rw [hg_eq]
    exact Subgroup.mul_mem _ (hker_le hker_mem) hx
  · intro F Ω _ _ _ Z L_star Y _ _ hZY hYle
    exact galois_interval_identity Z L_star Y hZY hYle

/-! ### Helpers & Theorem #17: Clebsch–Gordan, Central-Character Brauer, Cycle Return-Map Det -/

private lemma chebC_mul_sub (m n : ℕ) (x : ℝ) :
    chebC (m + 1) x * chebC (n + 1) x - chebC m x * chebC n x = chebC (m + n + 2) x := by
  induction m generalizing n with
  | zero =>
    simp [chebC]
  | succ m ih =>
    have hstep : chebC (m + 2) x = x * chebC (m + 1) x - chebC m x := rfl
    have hstep2 : chebC (n + 2) x = x * chebC (n + 1) x - chebC n x := rfl
    calc chebC (m + 2) x * chebC (n + 1) x - chebC (m + 1) x * chebC n x
        = (x * chebC (m + 1) x - chebC m x) * chebC (n + 1) x - chebC (m + 1) x * chebC n x := by
          rw [hstep]
      _ = chebC (m + 1) x * (x * chebC (n + 1) x - chebC n x) -
            chebC m x * chebC (n + 1) x := by ring
      _ = chebC (m + 1) x * chebC (n + 2) x - chebC m x * chebC (n + 1) x := by rw [← hstep2]
      _ = chebC (m + (n + 1) + 2) x := ih (n + 1)
      _ = chebC (m + 1 + n + 2) x := by congr 1; omega

private lemma gl_smul_cancel {a : ℕ} (ha : 1 ≤ a)
    (M : Matrix.GeneralLinearGroup (Fin a) ℂ) {c₁ c₂ : ℂ}
    (h : c₁ • (M : Matrix (Fin a) (Fin a) ℂ) = c₂ • (M : Matrix (Fin a) (Fin a) ℂ)) :
    c₁ = c₂ := by
  have hmul : (c₁ • (M : Matrix (Fin a) (Fin a) ℂ)) * M.inv =
      (c₂ • (M : Matrix (Fin a) (Fin a) ℂ)) * M.inv := by
    rw [h]
  rw [Matrix.smul_mul, Matrix.smul_mul, M.val_inv] at hmul
  have hentry := congrArg (fun X : Matrix (Fin a) (Fin a) ℂ => X ⟨0, ha⟩ ⟨0, ha⟩) hmul
  simpa using hentry

private lemma sign_prodCongr_finRotate (r f : ℕ) :
    Equiv.Perm.sign ((Equiv.refl (Fin r)).prodCongr (finRotate f)) =
      ((-1 : ℤˣ) ^ (f - 1)) ^ r := by
  let σ := finRotate f
  let fiber : Fin r → Equiv.Perm (Fin r × Fin f) := fun i =>
    { toFun := fun p => if p.1 = i then (p.1, σ p.2) else p
      invFun := fun p => if p.1 = i then (p.1, σ⁻¹ p.2) else p
      left_inv := fun ⟨a, b⟩ => by by_cases h : a = i <;> simp [h]
      right_inv := fun ⟨a, b⟩ => by by_cases h : a = i <;> simp [h] }
  have hfiber_sign : ∀ i : Fin r, Equiv.Perm.sign (fiber i) = (-1 : ℤˣ) ^ (f - 1) := by
    intro i
    let emb : Fin f ≃ { p : Fin r × Fin f // p.1 = i } :=
      { toFun := fun k => ⟨(i, k), rfl⟩
        invFun := fun p => p.1.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨a, b⟩, h⟩ => by subst h; rfl }
    have hconj : fiber i = σ.extendDomain emb := by
      apply Equiv.ext
      rintro ⟨j, k⟩
      by_cases hj : j = i
      · subst hj
        have h1 : (σ.extendDomain emb) (j, k) = (σ.extendDomain emb) (emb k).1 := rfl
        rw [h1, Equiv.Perm.extendDomain_apply_image]
        simp [fiber, emb]
      · simp [fiber, hj, Equiv.Perm.extendDomain_apply_not_subtype]
    rw [hconj, Equiv.Perm.sign_extendDomain, sign_finRotate]
  have hprod : ∀ s : Finset (Fin r),
      ∃ τ : Equiv.Perm (Fin r × Fin f),
        Equiv.Perm.sign τ = ((-1 : ℤˣ) ^ (f - 1)) ^ s.card ∧
        ∀ p : Fin r × Fin f, τ p = if p.1 ∈ s then (p.1, σ p.2) else p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1, by simp, fun p => by simp⟩
    | @insert i s hi ih =>
      rcases ih with ⟨τ, hτ_sign, hτ_app⟩
      refine ⟨fiber i * τ, ?_, ?_⟩
      · rw [map_mul, hfiber_sign, hτ_sign, Finset.card_insert_of_notMem hi, pow_succ']
      · intro p
        change fiber i (τ p) = _
        rw [hτ_app p]
        by_cases hp1 : p.1 = i
        · subst hp1
          simp [fiber, hi]
        · by_cases hps : p.1 ∈ s <;> simp [fiber, hp1, hps]
  obtain ⟨τ, hτ_sign, hτ_app⟩ := hprod Finset.univ
  have heq : (Equiv.refl (Fin r)).prodCongr σ = τ := by
    apply Equiv.ext
    intro p
    have hp := hτ_app p
    simp at hp
    exact hp.symm
  rw [heq, hτ_sign, Finset.card_univ, Fintype.card_fin]

private lemma det_neg_cycleShiftMat {r f : ℕ} [NeZero f] {R : Type*} [CommRing R]
    (A : Matrix (Fin r) (Fin r) R) :
    Matrix.det (- cycleShiftMat (f := f) A) = Matrix.det (- A) := by
  have hf_pos : 0 < f := NeZero.pos f
  -- Reindex from Fin f × Fin r to Fin r × Fin f (preserves determinant)
  let e : Fin r × Fin f ≃ Fin f × Fin r := Equiv.prodComm (Fin r) (Fin f)
  let M : Matrix (Fin r × Fin f) (Fin r × Fin f) R :=
    (- cycleShiftMat (f := f) A).submatrix e e
  have hdetM : Matrix.det M = Matrix.det (- cycleShiftMat (f := f) A) :=
    Matrix.det_reindex_self e.symm (- cycleShiftMat (f := f) A)
  -- Permute rows by π = refl × finRotate f so M.submatrix π id becomes blockDiagonal
  let π : Equiv.Perm (Fin r × Fin f) := (Equiv.refl (Fin r)).prodCongr (finRotate f)
  have hblock : M.submatrix π id =
      Matrix.blockDiagonal (fun k : Fin f =>
        if (k : ℕ) + 1 = f then (- A) else (- (1 : Matrix (Fin r) (Fin r) R))) := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    have hrot : ((finRotate f k₁ : Fin f) : ℕ) =
        if (k₁ : ℕ) + 1 = f then 0 else (k₁ : ℕ) + 1 := by
      have happ : finRotate f k₁ = k₁ + 1 := finRotate_apply k₁
      rw [happ]
      have hval1 : ((k₁ + 1 : Fin f) : ℕ) = ((k₁ : ℕ) + 1) % f := by
        by_cases hf1 : f = 1
        · subst hf1; omega
        · rw [Fin.val_add, Fin.val_one']
          have : 1 % f = 1 := Nat.mod_eq_of_lt (by omega)
          rw [this]
      rw [hval1]
      by_cases hlast : (k₁ : ℕ) + 1 = f
      · simp [hlast]
      · have hlt : (k₁ : ℕ) + 1 < f := by omega
        simp [hlast, Nat.mod_eq_of_lt hlt]
    simp only [Matrix.submatrix_apply, id_eq, M, e, π, Equiv.prodComm_apply,
      Equiv.prodCongr_apply, Matrix.neg_apply, cycleShiftMat, Matrix.of_apply,
      Matrix.blockDiagonal_apply]
    change -(if (k₂ : ℕ) + 1 = f then if ((finRotate f k₁ : Fin f) : ℕ) = 0 then A i₁ i₂ else 0
        else if ((finRotate f k₁ : Fin f) : ℕ) = (k₂ : ℕ) + 1 ∧ i₁ = i₂ then 1 else 0) =
      if k₁ = k₂ then
        (if (k₁ : ℕ) + 1 = f then -A else -(1 : Matrix (Fin r) (Fin r) R)) i₁ i₂
      else 0
    rw [hrot]
    by_cases hk12 : k₁ = k₂
    · subst hk12
      by_cases hlast : (k₁ : ℕ) + 1 = f
      · simp [hlast]
      · simp [hlast, Matrix.one_apply]
    · simp only [hk12, ↓reduceIte]
      by_cases hlast : (k₂ : ℕ) + 1 = f
      · have hk1_ne : (k₁ : ℕ) + 1 ≠ f := by intro h1; apply hk12; ext; omega
        simp [hlast, hk1_ne]
      · by_cases h1 : (k₁ : ℕ) + 1 = f
        · simp [hlast, h1]
        · simp [hlast, h1, Fin.val_ne_of_ne hk12]
  have hdet_perm : Matrix.det (M.submatrix π id) = (Equiv.Perm.sign π : R) * Matrix.det M := by
    rw [Matrix.det_permute]
  rw [hblock, Matrix.det_blockDiagonal] at hdet_perm
  -- Compute the product of diagonal block determinants
  let lastIdx : Fin f := ⟨f - 1, Nat.sub_lt hf_pos Nat.one_pos⟩
  have hprod_det : (∏ k : Fin f,
      Matrix.det (if (k : ℕ) + 1 = f then (- A) else (- (1 : Matrix (Fin r) (Fin r) R)))) =
      ((-1 : R) ^ r) ^ (f - 1) * Matrix.det (- A) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lastIdx)]
    have hlast_eq : (lastIdx : ℕ) + 1 = f := Nat.sub_add_cancel hf_pos
    simp only [hlast_eq, ↓reduceIte]
    have hrest : ∏ k ∈ Finset.univ.erase lastIdx,
        Matrix.det (if (k : ℕ) + 1 = f then (- A) else (- (1 : Matrix (Fin r) (Fin r) R))) =
        ((-1 : R) ^ r) ^ (f - 1) := by
      have hcongr : ∀ k ∈ Finset.univ.erase lastIdx,
          Matrix.det (if (k : ℕ) + 1 = f then (- A) else (- (1 : Matrix (Fin r) (Fin r) R))) =
            (-1 : R) ^ r := by
        intro k hk
        have hne : (k : ℕ) + 1 ≠ f := by
          intro h1
          have : k = lastIdx := by ext; simp [lastIdx]; omega
          exact (Finset.mem_erase.mp hk).1 this
        simp [hne, Matrix.det_neg, Matrix.det_one]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
      simp [Finset.card_erase_of_mem (Finset.mem_univ lastIdx)]
    rw [hrest, mul_comm]
  rw [hprod_det, hdetM] at hdet_perm
  have hsignR : (Equiv.Perm.sign π : R) = ((-1 : R) ^ (f - 1)) ^ r := by
    have hs := sign_prodCongr_finRotate r f
    have hs' : ((Equiv.Perm.sign π : ℤ) : R) = (((((-1 : ℤˣ) ^ (f - 1)) ^ r : ℤˣ) : ℤ) : R) :=
      congrArg (fun u : ℤˣ => ((u : ℤ) : R)) hs
    simpa [Units.val_pow_eq_pow_val] using hs'
  have hsign_sq : ((-1 : R) ^ (f - 1)) ^ r * ((-1 : R) ^ (f - 1)) ^ r = 1 := by
    rw [← mul_pow, ← pow_add, ← two_mul, pow_mul]
    simp
  have hsign_comm : ((-1 : R) ^ r) ^ (f - 1) = ((-1 : R) ^ (f - 1)) ^ r := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hsignR, hsign_comm] at hdet_perm
  calc Matrix.det (- cycleShiftMat (f := f) A)
      = 1 * Matrix.det (- cycleShiftMat (f := f) A) := (one_mul _).symm
    _ = (((-1 : R) ^ (f - 1)) ^ r * ((-1 : R) ^ (f - 1)) ^ r) *
          Matrix.det (- cycleShiftMat (f := f) A) := by rw [hsign_sq]
    _ = ((-1 : R) ^ (f - 1)) ^ r *
          (((-1 : R) ^ (f - 1)) ^ r * Matrix.det (- cycleShiftMat (f := f) A)) := by ring
    _ = ((-1 : R) ^ (f - 1)) ^ r *
          (((-1 : R) ^ (f - 1)) ^ r * Matrix.det (- A)) := by rw [← hdet_perm]
    _ = (((-1 : R) ^ (f - 1)) ^ r * ((-1 : R) ^ (f - 1)) ^ r) * Matrix.det (- A) := by ring
    _ = Matrix.det (- A) := by rw [hsign_sq, one_mul]

/-- P2 §§3.2, 4.1 and Appendix B: (a) `End(Sym^a)` Clebsch–Gordan identity `(C_a x)² = ∑_{j=0}^a C_{2j} x`,
dimension identity `(a + 1)² = ∑ (2j + 1)`, and single-cusp sum-of-squares test; (b) central-
character fiber-product scalar cancellation for integral Brauer induction; (c) cyclic shift
return-map determinant `det(-Shift_f A) = det(-A)`. -/
theorem thm_9_1_9_2_clebsch_gordan_brauer_cycle :
    ((∀ (a : ℕ) (x : ℝ),
        (chebC a x) ^ 2 = ∑ j ∈ Finset.range (a + 1), chebC (2 * j) x) ∧
      (∀ a : ℕ, (a + 1) ^ 2 = ∑ j ∈ Finset.range (a + 1), (2 * j + 1)) ∧
      (∀ {k : ℕ} (m : Fin k → ℕ),
        ∑ i : Fin k, (m i) ^ 2 = 1 → ∃! i : Fin k, m i = 1 ∧ ∀ j ≠ i, m j = 0)) ∧
    (∀ {S Jt J : Type*} [Group S] [Group Jt] [Group J]
      (π : S →* J) (q : Jt →* J), Function.Surjective q →
      (∀ z ∈ q.ker, ∀ j : Jt, z * j = j * z) →
      ∀ {a : ℕ}, 1 ≤ a →
      ∀ (ρ : S →* Matrix.GeneralLinearGroup (Fin a) ℂ)
        (ρt : Jt →* Matrix.GeneralLinearGroup (Fin a) ℂ)
        (ω : q.ker →* ℂˣ),
        (∀ z : q.ker, (ρt z.1 : Matrix (Fin a) (Fin a) ℂ) = (ω z : ℂ) • 1) →
        (∀ (s : S) (jt : Jt), π s = q jt →
          ∃ c : ℂˣ, (ρ s : Matrix (Fin a) (Fin a) ℂ) =
            (c : ℂ) • (ρt jt : Matrix (Fin a) (Fin a) ℂ)) →
        ∀ (E : Subgroup J) (lam : (E.comap q) →* ℂˣ),
          (∀ z : q.ker, lam (kerToComap q E z) = ω z) →
          ∃! ψ : (E.comap π) →* ℂˣ,
            ∀ (s : E.comap π) (jt : E.comap q), π s.1 = q jt.1 →
              (ψ s : ℂ) • (ρt jt.1 : Matrix (Fin a) (Fin a) ℂ) =
                (lam jt : ℂ) • (ρ s.1 : Matrix (Fin a) (Fin a) ℂ)) ∧
    (∀ {r f : ℕ} [NeZero f] {R : Type*} [CommRing R] (A : Matrix (Fin r) (Fin r) R),
      Matrix.det (- cycleShiftMat (f := f) A) = Matrix.det (- A)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a x
    induction a with
    | zero => simp [chebC]
    | succ a ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hmul := chebC_mul_sub a a x
      have heq : a + a + 2 = 2 * (a + 1) := by omega
      rw [heq] at hmul
      nlinarith
  · intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring
  · intro k m hsum
    have hex : ∃ i : Fin k, m i ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin k, (m i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by simp [hall i]
      omega
    obtain ⟨i, hi_ne⟩ := hex
    have hi_le : (m i) ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun j => (m j) ^ 2) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have hi_one : m i = 1 := by
      have hle1 : m i ≤ 1 := by nlinarith
      omega
    have hother : ∀ j : Fin k, j ≠ i → m j = 0 := by
      intro j hji
      have hpair : (m i) ^ 2 + (m j) ^ 2 ≤ 1 := by
        rw [← hsum]
        have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => (m l) ^ 2)
          hsub (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hji.symm] at hle
        exact hle
      nlinarith
    refine ⟨i, ⟨hi_one, hother⟩, ?_⟩
    rintro i' ⟨hi'_one, _⟩
    by_contra hne
    have := hother i' hne
    omega
  · intro S Jt J _ _ _ π q hq_surj _ a ha ρ ρt ω hω hproj E lam hlam
    -- For each s ∈ E.comap π, construct ψFun s and prove it is independent of jt
    have hex_val : ∀ s : E.comap π, ∃ u : ℂˣ,
        ∀ jt : E.comap q, π s.1 = q jt.1 →
          (u : ℂ) • (ρt jt.1 : Matrix (Fin a) (Fin a) ℂ) =
            (lam jt : ℂ) • (ρ s.1 : Matrix (Fin a) (Fin a) ℂ) := by
      intro s
      obtain ⟨jt₀, hjt₀⟩ := hq_surj (π s.1)
      have hjt₀E : jt₀ ∈ E.comap q := by
        change q jt₀ ∈ E
        rw [hjt₀]
        exact s.2
      obtain ⟨c, hc⟩ := hproj s.1 jt₀ hjt₀.symm
      refine ⟨lam ⟨jt₀, hjt₀E⟩ * c, ?_⟩
      intro jt hjt
      have hz_mem : jt₀⁻¹ * jt.1 ∈ q.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hjt₀, ← hjt, inv_mul_cancel]
      let z : q.ker := ⟨jt₀⁻¹ * jt.1, hz_mem⟩
      have hjt_eq : jt = ⟨jt₀, hjt₀E⟩ * kerToComap q E z := by
        apply Subtype.ext
        change jt.1 = jt₀ * (jt₀⁻¹ * jt.1)
        group
      have hlam_jt : lam jt = lam ⟨jt₀, hjt₀E⟩ * ω z := by
        rw [hjt_eq, map_mul, hlam z]
      have hρt_jt : (ρt jt.1 : Matrix (Fin a) (Fin a) ℂ) =
          (ω z : ℂ) • (ρt jt₀ : Matrix (Fin a) (Fin a) ℂ) := by
        have h1 : jt.1 = jt₀ * z.1 := by change jt.1 = jt₀ * (jt₀⁻¹ * jt.1); group
        rw [h1, map_mul]
        change (ρt jt₀ : Matrix (Fin a) (Fin a) ℂ) * (ρt z.1 : Matrix (Fin a) (Fin a) ℂ) = _
        rw [hω z, Matrix.mul_smul, Matrix.mul_one]
      rw [hρt_jt, hlam_jt, hc, smul_smul, smul_smul]
      congr 1
      push_cast
      ring
    choose ψFun hψFun using hex_val
    let ψ : (E.comap π) →* ℂˣ :=
      { toFun := ψFun
        map_one' := by
          have h1 := hψFun 1 1 (by simp)
          have h1' : (ψFun 1 : ℂ) • (ρt 1 : Matrix (Fin a) (Fin a) ℂ) =
              (1 : ℂ) • (ρt 1 : Matrix (Fin a) (Fin a) ℂ) := by
            simpa using h1
          exact Units.ext (gl_smul_cancel ha (ρt 1) h1')
        map_mul' := fun s₁ s₂ => by
          obtain ⟨jt₁, hjt₁⟩ := hq_surj (π s₁.1)
          obtain ⟨jt₂, hjt₂⟩ := hq_surj (π s₂.1)
          have hjt₁E : jt₁ ∈ E.comap q := by change q jt₁ ∈ E; rw [hjt₁]; exact s₁.2
          have hjt₂E : jt₂ ∈ E.comap q := by change q jt₂ ∈ E; rw [hjt₂]; exact s₂.2
          let j₁ : E.comap q := ⟨jt₁, hjt₁E⟩
          let j₂ : E.comap q := ⟨jt₂, hjt₂E⟩
          have h1 := hψFun s₁ j₁ hjt₁.symm
          have h2 := hψFun s₂ j₂ hjt₂.symm
          have h12 := hψFun (s₁ * s₂) (j₁ * j₂) (by
            change π (s₁.1 * s₂.1) = q (jt₁ * jt₂)
            rw [map_mul, map_mul, hjt₁, hjt₂])
          have hprod : ((ψFun s₁ * ψFun s₂ : ℂˣ) : ℂ) •
              (ρt (j₁ * j₂).1 : Matrix (Fin a) (Fin a) ℂ) =
              (lam (j₁ * j₂) : ℂ) • (ρ (s₁ * s₂).1 : Matrix (Fin a) (Fin a) ℂ) := by
            have hmul := congrArg₂ (· * ·) h1 h2
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hmul
            simp only [Subgroup.coe_mul, map_mul, Units.val_mul]
            simpa [mul_comm] using hmul
          exact Units.ext (gl_smul_cancel ha (ρt (j₁ * j₂).1) (h12.trans hprod.symm)) }
    refine ⟨ψ, hψFun, ?_⟩
    intro ψ' hψ'
    ext s
    obtain ⟨jt, hjt⟩ := hq_surj (π s.1)
    have hjtE : jt ∈ E.comap q := by change q jt ∈ E; rw [hjt]; exact s.2
    have h1 := hψ' s ⟨jt, hjtE⟩ hjt.symm
    have h2 := hψFun s ⟨jt, hjtE⟩ hjt.symm
    exact gl_smul_cancel ha (ρt jt) (h1.trans h2.symm)
  · intro r f _ R _ A
    exact det_neg_cycleShiftMat A

/-! ### Helpers & Theorem #18: Chebyshev Orthonormality, `1/125` Witness, Torus Exclusion -/

private lemma chebC_trig (n : ℕ) (θ : ℝ) :
    chebC n (2 * Real.cos θ) * Real.sin θ = Real.sin ((n + 1 : ℝ) * θ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [chebC]
    | 1 =>
      simp only [chebC, Nat.cast_one]
      have h2 : (1 + 1 : ℝ) * θ = 2 * θ := by ring
      rw [h2, Real.sin_two_mul]
      ring
    | n + 2 =>
      have hrec : chebC (n + 2) (2 * Real.cos θ) =
          (2 * Real.cos θ) * chebC (n + 1) (2 * Real.cos θ) - chebC n (2 * Real.cos θ) := rfl
      rw [hrec, sub_mul, mul_assoc, ih (n + 1) (by omega), ih n (by omega)]
      have h1 : (((n + 2 : ℕ) : ℝ) + 1) * θ = ((n : ℝ) + 2) * θ + θ := by push_cast; ring
      have h2 : ((n : ℝ) + 1) * θ = ((n : ℝ) + 2) * θ - θ := by ring
      have h3 : (((n + 1 : ℕ) : ℝ) + 1) * θ = ((n : ℝ) + 2) * θ := by push_cast; ring
      rw [h1, h2, h3, Real.sin_add, Real.sin_sub]
      ring

private lemma integral_cos_nat_mul_eq_zero {k : ℕ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = 0 := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t => Real.sin ((k : ℝ) * t) / (k : ℝ)) (Real.cos ((k : ℝ) * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * t)) (Real.cos ((k : ℝ) * θ) * (k : ℝ)) θ :=
      h1.sin
    have h3 := h2.div_const (k : ℝ)
    simpa [mul_div_cancel_right₀ _ hkR] using h3
  have hint : IntervalIntegrable (fun θ => Real.cos ((k : ℝ) * θ)) MeasureTheory.volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.sin_nat_mul_pi]

private lemma chebC_ortho (m n : ℕ) :
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
      chebC m (2 * Real.cos θ) * chebC n (2 * Real.cos θ) * (Real.sin θ) ^ 2 =
    if m = n then 1 else 0 := by
  have hrew : (fun θ : ℝ => chebC m (2 * Real.cos θ) * chebC n (2 * Real.cos θ) * (Real.sin θ) ^ 2) =
      fun θ : ℝ => Real.sin ((m + 1 : ℝ) * θ) * Real.sin ((n + 1 : ℝ) * θ) := by
    funext θ
    have hm := chebC_trig m θ
    have hn := chebC_trig n θ
    calc chebC m (2 * Real.cos θ) * chebC n (2 * Real.cos θ) * (Real.sin θ) ^ 2
        = (chebC m (2 * Real.cos θ) * Real.sin θ) * (chebC n (2 * Real.cos θ) * Real.sin θ) := by
          ring
      _ = Real.sin ((m + 1 : ℝ) * θ) * Real.sin ((n + 1 : ℝ) * θ) := by rw [hm, hn]
  rw [hrew]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    have htrig : (fun θ : ℝ => Real.sin ((m + 1 : ℝ) * θ) * Real.sin ((m + 1 : ℝ) * θ)) =
        fun θ : ℝ => (1 : ℝ) / 2 - (1 / 2) * Real.cos (((2 * m + 2 : ℕ) : ℝ) * θ) := by
      funext θ
      have hcos := Real.cos_add ((m + 1 : ℝ) * θ) ((m + 1 : ℝ) * θ)
      have h2 : ((2 * m + 2 : ℕ) : ℝ) * θ = (m + 1 : ℝ) * θ + (m + 1 : ℝ) * θ := by
        push_cast; ring
      rw [h2, hcos]
      have hsq := Real.sin_sq_add_cos_sq ((m + 1 : ℝ) * θ)
      nlinarith
    rw [htrig]
    have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ) / 2) MeasureTheory.volume 0 Real.pi :=
      intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun θ : ℝ => (1 / 2 : ℝ) * Real.cos (((2 * m + 2 : ℕ) : ℝ) * θ))
        MeasureTheory.volume 0 Real.pi :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
      integral_cos_nat_mul_eq_zero (by omega)]
    simp
    field_simp [hpi]
  · simp only [hmn, ↓reduceIte]
    -- Without loss of generality let d = |m - n| > 0
    let d : ℕ := if n ≤ m then m - n else n - m
    have hd_ne : d ≠ 0 := by dsimp [d]; split_ifs <;> omega
    have htrig : (fun θ : ℝ => Real.sin ((m + 1 : ℝ) * θ) * Real.sin ((n + 1 : ℝ) * θ)) =
        fun θ : ℝ => (1 / 2 : ℝ) * Real.cos ((d : ℝ) * θ) -
          (1 / 2 : ℝ) * Real.cos (((m + n + 2 : ℕ) : ℝ) * θ) := by
      funext θ
      have hsub := Real.cos_sub ((m + 1 : ℝ) * θ) ((n + 1 : ℝ) * θ)
      have hadd := Real.cos_add ((m + 1 : ℝ) * θ) ((n + 1 : ℝ) * θ)
      have hcos_d : Real.cos ((d : ℝ) * θ) = Real.cos ((m + 1 : ℝ) * θ - (n + 1 : ℝ) * θ) := by
        dsimp [d]
        split_ifs with hle
        · congr 1
          have : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hle
          rw [this]; ring
        · rw [← Real.cos_neg]
          congr 1
          have hle' : m ≤ n := by omega
          have : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hle'
          rw [this]; ring
      have hsum : ((m + n + 2 : ℕ) : ℝ) * θ = (m + 1 : ℝ) * θ + (n + 1 : ℝ) * θ := by
        push_cast; ring
      rw [hcos_d, hsum, hsub, hadd]
      ring
    rw [htrig]
    have hint1 : IntervalIntegrable (fun θ : ℝ => (1 / 2 : ℝ) * Real.cos ((d : ℝ) * θ))
        MeasureTheory.volume 0 Real.pi :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun θ : ℝ => (1 / 2 : ℝ) * Real.cos (((m + n + 2 : ℕ) : ℝ) * θ))
        MeasureTheory.volume 0 Real.pi :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_nat_mul_eq_zero hd_ne,
      integral_cos_nat_mul_eq_zero (by omega)]
    ring

private lemma chebC_two (n : ℕ) : chebC n 2 = (n : ℝ) + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [chebC]
    | 1 => norm_num [chebC]
    | n + 2 =>
      have hrec : chebC (n + 2) 2 = 2 * chebC (n + 1) 2 - chebC n 2 := rfl
      rw [hrec, ih (n + 1) (by omega), ih n (by omega)]
      push_cast; ring

private lemma chebC_neg_two (n : ℕ) : chebC n (-2) = (-1 : ℝ) ^ n * ((n : ℝ) + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [chebC]
    | 1 => norm_num [chebC]
    | n + 2 =>
      have hrec : chebC (n + 2) (-2) = (-2) * chebC (n + 1) (-2) - chebC n (-2) := rfl
      rw [hrec, ih (n + 1) (by omega), ih n (by omega)]
      push_cast; ring

private lemma abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) :
    |Real.sin ((n : ℝ) * θ)| ≤ (n : ℝ) * |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ℝ) * θ = (n : ℝ) * θ + θ := by push_cast; ring
    rw [h1, Real.sin_add]
    calc |Real.sin ((n : ℝ) * θ) * Real.cos θ + Real.cos ((n : ℝ) * θ) * Real.sin θ|
        ≤ |Real.sin ((n : ℝ) * θ) * Real.cos θ| + |Real.cos ((n : ℝ) * θ) * Real.sin θ| :=
          abs_add_le _ _
      _ = |Real.sin ((n : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((n : ℝ) * θ)| * |Real.sin θ| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin ((n : ℝ) * θ)| * 1 + 1 * |Real.sin θ| := by
          gcongr
          · exact Real.abs_cos_le_one θ
          · exact Real.abs_cos_le_one _
      _ ≤ (n : ℝ) * |Real.sin θ| + |Real.sin θ| := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * |Real.sin θ| := by push_cast; ring

private lemma chebC_abs_le (n : ℕ) (x : ℝ) (hx : |x| ≤ 2) :
    |chebC n x| ≤ (n : ℝ) + 1 := by
  have hx' := abs_le.mp hx
  by_cases h2 : x = 2
  · subst h2
    rw [chebC_two, abs_of_nonneg (by positivity)]
  · by_cases hm2 : x = -2
    · subst hm2
      rw [chebC_neg_two, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity)]
    · have hlt1 : -1 < x / 2 := by linarith [lt_of_le_of_ne hx'.1 (Ne.symm hm2)]
      have hlt2 : x / 2 < 1 := by linarith [lt_of_le_of_ne hx'.2 h2]
      let θ := Real.arccos (x / 2)
      have hcos : 2 * Real.cos θ = x := by
        rw [Real.cos_arccos (by linarith) (by linarith)]
        ring
      have hsin_pos : 0 < Real.sin θ := by
        rw [Real.sin_arccos]
        apply Real.sqrt_pos.mpr
        nlinarith
      have hmul : |chebC n x| * Real.sin θ ≤ ((n : ℝ) + 1) * Real.sin θ := by
        calc |chebC n x| * Real.sin θ
            = |chebC n (2 * Real.cos θ) * Real.sin θ| := by
              rw [hcos, abs_mul, abs_of_pos hsin_pos]
          _ = |Real.sin (((n + 1 : ℕ) : ℝ) * θ)| := by
              rw [chebC_trig]; push_cast; rfl
          _ ≤ ((n + 1 : ℕ) : ℝ) * |Real.sin θ| := abs_sin_nat_mul_le (n + 1) θ
          _ = ((n : ℝ) + 1) * Real.sin θ := by rw [abs_of_pos hsin_pos]; push_cast; rfl
      exact le_of_mul_le_mul_right hmul hsin_pos

private lemma continuous_chebC (n : ℕ) : Continuous (chebC n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact continuous_const
    | 1 => exact continuous_id
    | n + 2 =>
      exact (continuous_id.mul (ih (n + 1) (by omega))).sub (ih n (by omega))

private lemma perturbedTripleMoment_eval (η : ℝ) (m₁ m₂ m₃ : ℕ) :
    perturbedTripleMoment η m₁ m₂ m₃ =
      (if (0 : ℕ) = m₁ then (1 : ℝ) else 0) *
      (if (0 : ℕ) = m₂ then (1 : ℝ) else 0) *
      (if (0 : ℕ) = m₃ then (1 : ℝ) else 0) +
      η * (if (4 : ℕ) = m₁ then (1 : ℝ) else 0) *
          (if (4 : ℕ) = m₂ then (1 : ℝ) else 0) *
          (if (4 : ℕ) = m₃ then (1 : ℝ) else 0) := by
  -- Helper: single 1D integral factor I(a, b)
  let I : ℕ → ℕ → ℝ := fun a b =>
    ∫ θ in (0 : ℝ)..Real.pi,
      chebC a (2 * Real.cos θ) * chebC b (2 * Real.cos θ) * (Real.sin θ) ^ 2
  have hcont : ∀ a b : ℕ, Continuous (fun θ : ℝ =>
      chebC a (2 * Real.cos θ) * chebC b (2 * Real.cos θ) * (Real.sin θ) ^ 2) := by
    intro a b
    have hc : Continuous (fun θ : ℝ => 2 * Real.cos θ) := continuous_const.mul Real.continuous_cos
    exact (((continuous_chebC a).comp hc).mul ((continuous_chebC b).comp hc)).mul
      (Real.continuous_sin.pow 2)
  have hint : ∀ a b : ℕ, IntervalIntegrable (fun θ : ℝ =>
      chebC a (2 * Real.cos θ) * chebC b (2 * Real.cos θ) * (Real.sin θ) ^ 2)
      MeasureTheory.volume 0 Real.pi := fun a b => (hcont a b).intervalIntegrable _ _
  -- Evaluate the inner θ₃ integral
  have h3 : ∀ θ₁ θ₂ : ℝ,
      (∫ θ₃ in (0 : ℝ)..Real.pi,
        (1 + η * chebC 4 (2 * Real.cos θ₁) * chebC 4 (2 * Real.cos θ₂) *
            chebC 4 (2 * Real.cos θ₃)) *
          chebC m₁ (2 * Real.cos θ₁) * chebC m₂ (2 * Real.cos θ₂) *
          chebC m₃ (2 * Real.cos θ₃) *
          (Real.sin θ₁) ^ 2 * (Real.sin θ₂) ^ 2 * (Real.sin θ₃) ^ 2) =
      (chebC 0 (2 * Real.cos θ₁) * chebC m₁ (2 * Real.cos θ₁) * (Real.sin θ₁) ^ 2) *
        (chebC 0 (2 * Real.cos θ₂) * chebC m₂ (2 * Real.cos θ₂) * (Real.sin θ₂) ^ 2) * I 0 m₃ +
      η * (chebC 4 (2 * Real.cos θ₁) * chebC m₁ (2 * Real.cos θ₁) * (Real.sin θ₁) ^ 2) *
        (chebC 4 (2 * Real.cos θ₂) * chebC m₂ (2 * Real.cos θ₂) * (Real.sin θ₂) ^ 2) * I 4 m₃ := by
    intro θ₁ θ₂
    have hsplit : (fun θ₃ : ℝ =>
        (1 + η * chebC 4 (2 * Real.cos θ₁) * chebC 4 (2 * Real.cos θ₂) *
            chebC 4 (2 * Real.cos θ₃)) *
          chebC m₁ (2 * Real.cos θ₁) * chebC m₂ (2 * Real.cos θ₂) *
          chebC m₃ (2 * Real.cos θ₃) *
          (Real.sin θ₁) ^ 2 * (Real.sin θ₂) ^ 2 * (Real.sin θ₃) ^ 2) =
        fun θ₃ : ℝ =>
          ((chebC 0 (2 * Real.cos θ₁) * chebC m₁ (2 * Real.cos θ₁) * (Real.sin θ₁) ^ 2) *
            (chebC 0 (2 * Real.cos θ₂) * chebC m₂ (2 * Real.cos θ₂) * (Real.sin θ₂) ^ 2)) *
            (chebC 0 (2 * Real.cos θ₃) * chebC m₃ (2 * Real.cos θ₃) * (Real.sin θ₃) ^ 2) +
          (η * (chebC 4 (2 * Real.cos θ₁) * chebC m₁ (2 * Real.cos θ₁) * (Real.sin θ₁) ^ 2) *
            (chebC 4 (2 * Real.cos θ₂) * chebC m₂ (2 * Real.cos θ₂) * (Real.sin θ₂) ^ 2)) *
            (chebC 4 (2 * Real.cos θ₃) * chebC m₃ (2 * Real.cos θ₃) * (Real.sin θ₃) ^ 2) := by
      funext θ₃
      simp only [chebC]
      ring
    rw [hsplit, intervalIntegral.integral_add ((hint 0 m₃).const_mul _) ((hint 4 m₃).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- Evaluate the middle θ₂ integral
  have h2 : ∀ θ₁ : ℝ,
      (∫ θ₂ in (0 : ℝ)..Real.pi,
        ∫ θ₃ in (0 : ℝ)..Real.pi,
          (1 + η * chebC 4 (2 * Real.cos θ₁) * chebC 4 (2 * Real.cos θ₂) *
              chebC 4 (2 * Real.cos θ₃)) *
            chebC m₁ (2 * Real.cos θ₁) * chebC m₂ (2 * Real.cos θ₂) *
            chebC m₃ (2 * Real.cos θ₃) *
            (Real.sin θ₁) ^ 2 * (Real.sin θ₂) ^ 2 * (Real.sin θ₃) ^ 2) =
      (chebC 0 (2 * Real.cos θ₁) * chebC m₁ (2 * Real.cos θ₁) * (Real.sin θ₁) ^ 2) *
        (I 0 m₂ * I 0 m₃) +
      (η * (chebC 4 (2 * Real.cos θ₁) * chebC m₁ (2 * Real.cos θ₁) * (Real.sin θ₁) ^ 2)) *
        (I 4 m₂ * I 4 m₃) := by
    intro θ₁
    simp_rw [h3 θ₁]
    have hsplit2 : (fun θ₂ : ℝ =>
        (chebC 0 (2 * Real.cos θ₁) * chebC m₁ (2 * Real.cos θ₁) * (Real.sin θ₁) ^ 2) *
          (chebC 0 (2 * Real.cos θ₂) * chebC m₂ (2 * Real.cos θ₂) * (Real.sin θ₂) ^ 2) * I 0 m₃ +
        η * (chebC 4 (2 * Real.cos θ₁) * chebC m₁ (2 * Real.cos θ₁) * (Real.sin θ₁) ^ 2) *
          (chebC 4 (2 * Real.cos θ₂) * chebC m₂ (2 * Real.cos θ₂) * (Real.sin θ₂) ^ 2) * I 4 m₃) =
        fun θ₂ : ℝ =>
          ((chebC 0 (2 * Real.cos θ₁) * chebC m₁ (2 * Real.cos θ₁) * (Real.sin θ₁) ^ 2) * I 0 m₃) *
            (chebC 0 (2 * Real.cos θ₂) * chebC m₂ (2 * Real.cos θ₂) * (Real.sin θ₂) ^ 2) +
          ((η * (chebC 4 (2 * Real.cos θ₁) * chebC m₁ (2 * Real.cos θ₁) * (Real.sin θ₁) ^ 2)) *
            I 4 m₃) *
            (chebC 4 (2 * Real.cos θ₂) * chebC m₂ (2 * Real.cos θ₂) * (Real.sin θ₂) ^ 2) := by
      funext θ₂; ring
    rw [hsplit2, intervalIntegral.integral_add ((hint 0 m₂).const_mul _) ((hint 4 m₂).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  -- Evaluate the outer θ₁ integral
  unfold perturbedTripleMoment
  simp_rw [h2]
  have hsplit1 : (fun θ₁ : ℝ =>
      (chebC 0 (2 * Real.cos θ₁) * chebC m₁ (2 * Real.cos θ₁) * (Real.sin θ₁) ^ 2) *
        (I 0 m₂ * I 0 m₃) +
      (η * (chebC 4 (2 * Real.cos θ₁) * chebC m₁ (2 * Real.cos θ₁) * (Real.sin θ₁) ^ 2)) *
        (I 4 m₂ * I 4 m₃)) =
      fun θ₁ : ℝ =>
        (I 0 m₂ * I 0 m₃) *
          (chebC 0 (2 * Real.cos θ₁) * chebC m₁ (2 * Real.cos θ₁) * (Real.sin θ₁) ^ 2) +
        (η * (I 4 m₂ * I 4 m₃)) *
          (chebC 4 (2 * Real.cos θ₁) * chebC m₁ (2 * Real.cos θ₁) * (Real.sin θ₁) ^ 2) := by
    funext θ₁; ring
  rw [hsplit1, intervalIntegral.integral_add ((hint 0 m₁).const_mul _) ((hint 4 m₁).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hI : ∀ a b : ℕ, (2 / Real.pi) * I a b = if a = b then 1 else 0 := fun a b => chebC_ortho a b
  calc (2 / Real.pi) ^ 3 * (I 0 m₂ * I 0 m₃ * I 0 m₁ + η * (I 4 m₂ * I 4 m₃) * I 4 m₁)
      = ((2 / Real.pi) * I 0 m₁) * ((2 / Real.pi) * I 0 m₂) * ((2 / Real.pi) * I 0 m₃) +
        η * ((2 / Real.pi) * I 4 m₁) * ((2 / Real.pi) * I 4 m₂) * ((2 / Real.pi) * I 4 m₃) := by
        ring
    _ = (if (0 : ℕ) = m₁ then (1 : ℝ) else 0) *
        (if (0 : ℕ) = m₂ then (1 : ℝ) else 0) *
        (if (0 : ℕ) = m₃ then (1 : ℝ) else 0) +
        η * (if (4 : ℕ) = m₁ then (1 : ℝ) else 0) *
            (if (4 : ℕ) = m₂ then (1 : ℝ) else 0) *
            (if (4 : ℕ) = m₃ then (1 : ℝ) else 0) := by
        rw [hI 0 m₁, hI 0 m₂, hI 0 m₃, hI 4 m₁, hI 4 m₂, hI 4 m₃]

/-- P2 §4.3, Corollary H: Chebyshev trigonometric formula & exact semicircle orthonormality,
uniform bound `|C_n(x)| ≤ n + 1` on `[-2, 2]`, strict positivity and sharp endpoint vanishing
at `η = -1/125, (2, 2, 2)`, allowed-moment preservation with `(4, 4, 4)`-moment `η` for
`1 + η C₄(x₁) C₄(x₂) C₄(x₃)`, and diagonal norm pullback exclusion for torus Hecke characters. -/
theorem thm_9_3_chebyshev_orthonormality_and_counterexample :
    ((∀ (n : ℕ) (θ : ℝ),
        chebC n (2 * Real.cos θ) * Real.sin θ = Real.sin ((n + 1 : ℝ) * θ)) ∧
      (∀ m n : ℕ,
        (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          chebC m (2 * Real.cos θ) * chebC n (2 * Real.cos θ) * (Real.sin θ) ^ 2 =
        if m = n then 1 else 0)) ∧
    ((∀ (n : ℕ) (x : ℝ), |x| ≤ 2 → |chebC n x| ≤ (n : ℝ) + 1) ∧
      (∀ (η x₁ x₂ x₃ : ℝ), |η| < (1 : ℝ) / 125 → |x₁| ≤ 2 → |x₂| ≤ 2 → |x₃| ≤ 2 →
        0 < 1 + η * chebC 4 x₁ * chebC 4 x₂ * chebC 4 x₃) ∧
      (1 + (-((1 : ℝ) / 125)) * chebC 4 2 * chebC 4 2 * chebC 4 2 = 0) ∧
      (∀ η : ℝ,
        perturbedTripleMoment η 0 0 0 = 1 ∧
        (∀ m₁ m₂ m₃ : ℕ, IsAllowedTriple m₁ m₂ m₃ → (m₁, m₂, m₃) ≠ (0, 0, 0) →
          perturbedTripleMoment η m₁ m₂ m₃ = 0) ∧
        perturbedTripleMoment η 4 4 4 = η)) ∧
    (∀ {G : Type*} [Group G] (χ : G →* ℂˣ) (logNorm : G → ℝ),
      (∀ x y : G, logNorm (x * y) = logNorm x + logNorm y) →
      ∀ (d : ℕ) (t : ℝ), 0 < d →
      (∀ g : G, (χ g : ℂ) ^ d = Complex.exp (Complex.I * ((t : ℂ) * (logNorm g : ℂ)))) →
      ∃ ψ : G →* ℂˣ, (∀ g : G, ψ g ^ d = 1) ∧
        ∀ g : G, (χ g : ℂ) =
          (ψ g : ℂ) * Complex.exp (Complex.I * (((t / d : ℝ) : ℂ) * (logNorm g : ℂ)))) := by
  refine ⟨⟨chebC_trig, chebC_ortho⟩, ⟨chebC_abs_le, ?_, ?_, ?_⟩, ?_⟩
  · intro η x₁ x₂ x₃ hη hx₁ hx₂ hx₃
    have hc1 : |chebC 4 x₁| ≤ 5 := by have := chebC_abs_le 4 x₁ hx₁; norm_num at this; exact this
    have hc2 : |chebC 4 x₂| ≤ 5 := by have := chebC_abs_le 4 x₂ hx₂; norm_num at this; exact this
    have hc3 : |chebC 4 x₃| ≤ 5 := by have := chebC_abs_le 4 x₃ hx₃; norm_num at this; exact this
    have hprod : |chebC 4 x₁ * chebC 4 x₂ * chebC 4 x₃| ≤ 125 := by
      rw [abs_mul, abs_mul]
      have h12 : |chebC 4 x₁| * |chebC 4 x₂| ≤ 25 := by nlinarith [abs_nonneg (chebC 4 x₁), abs_nonneg (chebC 4 x₂)]
      nlinarith [abs_nonneg (chebC 4 x₁), abs_nonneg (chebC 4 x₂), abs_nonneg (chebC 4 x₃)]
    have hterm : |η * chebC 4 x₁ * chebC 4 x₂ * chebC 4 x₃| < 1 := by
      have heq : η * chebC 4 x₁ * chebC 4 x₂ * chebC 4 x₃ =
          η * (chebC 4 x₁ * chebC 4 x₂ * chebC 4 x₃) := by ring
      rw [heq, abs_mul]
      nlinarith [abs_nonneg η, abs_nonneg (chebC 4 x₁ * chebC 4 x₂ * chebC 4 x₃)]
    linarith [(abs_lt.mp hterm).1]
  · norm_num [chebC]
  · intro η
    refine ⟨?_, ?_, ?_⟩
    · rw [perturbedTripleMoment_eval]; norm_num
    · intro m₁ m₂ m₃ hallow hne
      rw [perturbedTripleMoment_eval]
      have hfirst : (if (0 : ℕ) = m₁ then (1 : ℝ) else 0) *
          (if (0 : ℕ) = m₂ then (1 : ℝ) else 0) *
          (if (0 : ℕ) = m₃ then (1 : ℝ) else 0) = 0 := by
        by_cases h1 : 0 = m₁ <;> by_cases h2 : 0 = m₂ <;> by_cases h3 : 0 = m₃
        · exfalso; apply hne; subst h1; subst h2; subst h3; rfl
        · simp [h3]
        · simp [h2]
        · simp [h2]
        · simp [h1]
        · simp [h1]
        · simp [h1]
        · simp [h1]
      have hsecond : (if (4 : ℕ) = m₁ then (1 : ℝ) else 0) *
          (if (4 : ℕ) = m₂ then (1 : ℝ) else 0) *
          (if (4 : ℕ) = m₃ then (1 : ℝ) else 0) = 0 := by
        unfold IsAllowedTriple at hallow
        rcases hallow with h | h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          simp [h]
      have hmul : η * (if (4 : ℕ) = m₁ then (1 : ℝ) else 0) *
          (if (4 : ℕ) = m₂ then (1 : ℝ) else 0) *
          (if (4 : ℕ) = m₃ then (1 : ℝ) else 0) =
          η * ((if (4 : ℕ) = m₁ then (1 : ℝ) else 0) *
            (if (4 : ℕ) = m₂ then (1 : ℝ) else 0) *
            (if (4 : ℕ) = m₃ then (1 : ℝ) else 0)) := by ring
      rw [hfirst, hmul, hsecond]
      ring
    · rw [perturbedTripleMoment_eval]; norm_num
  · intro G _ χ logNorm hlog d t hd hpow
    have hlog1 : logNorm 1 = 0 := by
      have h := hlog 1 1
      rw [mul_one] at h
      linarith
    let normChar : G →* ℂˣ :=
      { toFun := fun g =>
          Units.mk0 (Complex.exp (Complex.I * (((t / d : ℝ) : ℂ) * (logNorm g : ℂ))))
            (Complex.exp_ne_zero _)
        map_one' := by
          apply Units.ext
          simp [hlog1]
        map_mul' := fun x y => by
          apply Units.ext
          simp only [Units.val_mul, Units.val_mk0, hlog x y, Complex.ofReal_add]
          rw [← Complex.exp_add]
          congr 1
          ring }
    let ψ : G →* ℂˣ :=
      { toFun := fun g => χ g * (normChar g)⁻¹
        map_one' := by simp
        map_mul' := fun x y => by
          simp only [map_mul, mul_inv]
          ac_rfl }
    refine ⟨ψ, ?_, ?_⟩
    · intro g
      apply Units.ext
      have hmul : ((ψ g ^ d : ℂˣ) : ℂ) = ((χ g : ℂ) ^ d) * ((normChar g : ℂ) ^ d)⁻¹ := by
        simp [ψ, mul_pow, Units.val_pow_eq_pow_val]
      rw [hmul, hpow g]
      have hnp : (normChar g : ℂ) ^ d = Complex.exp (Complex.I * ((t : ℂ) * (logNorm g : ℂ))) := by
        change (Complex.exp (Complex.I * (((t / d : ℝ) : ℂ) * (logNorm g : ℂ)))) ^ d = _
        rw [← Complex.exp_nat_mul]
        congr 1
        have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        push_cast
        field_simp [hd0]
      rw [hnp, mul_inv_cancel₀ (Complex.exp_ne_zero _), Units.val_one]
    · intro g
      have hmul : χ g = ψ g * normChar g := by simp [ψ]
      rw [hmul]
      simp [normChar]


/-! ### Helpers & Theorem #11: `A_N` Section Exclusion for `GL_d(k)` (§7.1) -/

/-- Disjoint odd `a`-cycles embed `(ℤ/aℤ)^{d+1}` injectively into `A_N` for `a * (d + 1) ≤ N`. -/
private lemma embed_elem_abelian_alternating (a d N : ℕ) (ha : Nat.Prime a) (ha2 : a ≠ 2)
    (hN : a * (d + 1) ≤ N) :
    ∃ φ : (Fin (d + 1) → Multiplicative (ZMod a)) →* alternatingGroup (Fin N),
      Function.Injective φ := by
  have ha_pos : 0 < a := ha.pos
  have : NeZero a := ⟨ha.ne_zero⟩
  let blockEmb (i : Fin (d + 1)) :
      Fin a ≃ { x : Fin N // i.1 * a ≤ x.1 ∧ x.1 < (i.1 + 1) * a } :=
    { toFun := fun k =>
        ⟨⟨i.1 * a + k.1, by nlinarith [i.2, k.2]⟩,
          ⟨Nat.le_add_right _ _, by nlinarith [k.2]⟩⟩
      invFun := fun x => ⟨x.1.1 - i.1 * a, by
        have hx := x.2
        have hmul : (i.1 + 1) * a = i.1 * a + a := by ring
        omega⟩
      left_inv := fun k => by ext; dsimp; omega
      right_inv := fun x => by ext; dsimp; have := x.2; omega }
  let c (i : Fin (d + 1)) : Equiv.Perm (Fin N) := (finRotate a).extendDomain (blockEmb i)
  have hc_sign : ∀ i : Fin (d + 1), Equiv.Perm.sign (c i) = 1 := by
    intro i
    rw [Equiv.Perm.sign_extendDomain, sign_finRotate]
    have hodd : a % 2 = 1 := by
      rcases ha.eq_two_or_odd with rfl | h
      · exact (ha2 rfl).elim
      · exact h
    have heven : Even (a - 1) := ⟨(a - 1) / 2, by omega⟩
    exact heven.neg_one_pow
  have hc_apply_in : ∀ (i : Fin (d + 1)) (k : Fin a),
      c i (blockEmb i k).1 = (blockEmb i (k + 1)).1 := by
    intro i k
    simp [c, finRotate_apply]
  have hc_pow_in : ∀ (i : Fin (d + 1)) (m : ℕ) (k : Fin a),
      (c i ^ m) (blockEmb i k).1 =
        (blockEmb i ⟨(k.1 + m) % a, Nat.mod_lt _ ha_pos⟩).1 := by
    intro i m
    induction m with
    | zero =>
      intro k
      simp [Nat.mod_eq_of_lt k.2]
    | succ m ih =>
      intro k
      rw [pow_succ', Equiv.Perm.mul_apply, ih k, hc_apply_in]
      congr 2
      apply Fin.ext
      have h1 : ((⟨(k.1 + m) % a, Nat.mod_lt _ ha_pos⟩ + (1 : Fin a) : Fin a) : ℕ) =
          ((k.1 + m) % a + 1) % a := by
        rw [Fin.val_add, Fin.val_one']
        have hlt1 : 1 < a := ha.one_lt
        rw [Nat.mod_eq_of_lt hlt1]
      rw [h1]
      simp [Nat.add_assoc, Nat.mod_add_mod]
  have hc_pow_out : ∀ (i : Fin (d + 1)) (m : ℕ) (x : Fin N),
      ¬ (i.1 * a ≤ x.1 ∧ x.1 < (i.1 + 1) * a) → (c i ^ m) x = x := by
    intro i m x hx
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      exact Equiv.Perm.extendDomain_apply_not_subtype (finRotate a) (blockEmb i) hx
  have hc_order : ∀ i : Fin (d + 1), c i ^ a = 1 := by
    intro i
    apply Equiv.ext
    intro x
    by_cases hx : i.1 * a ≤ x.1 ∧ x.1 < (i.1 + 1) * a
    · let k : Fin a := (blockEmb i).symm ⟨x, hx⟩
      have hkx : (blockEmb i k).1 = x := by simp [k]
      rw [← hkx, hc_pow_in]
      have hmod : (k.1 + a) % a = k.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
      have hfin : (⟨(k.1 + a) % a, Nat.mod_lt _ ha_pos⟩ : Fin a) = k := Fin.ext hmod
      rw [hfin]
      rfl
    · exact hc_pow_out i a x hx
  have hc_comm : ∀ i j : Fin (d + 1), Commute (c i) (c j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · apply Equiv.ext
      intro x
      change c i (c j x) = c j (c i x)
      by_cases hxi : i.1 * a ≤ x.1 ∧ x.1 < (i.1 + 1) * a
      · have hxj : ¬ (j.1 * a ≤ x.1 ∧ x.1 < (j.1 + 1) * a) := by
          intro h
          have : i.1 = j.1 := by nlinarith
          exact hij (Fin.ext this)
        have hcix_in : i.1 * a ≤ (c i x).1 ∧ (c i x).1 < (i.1 + 1) * a := by
          let k := (blockEmb i).symm ⟨x, hxi⟩
          have hkx : (blockEmb i k).1 = x := by simp [k]
          rw [← hkx, hc_apply_in]
          exact (blockEmb i (k + 1)).2
        have hcix_not_j : ¬ (j.1 * a ≤ (c i x).1 ∧ (c i x).1 < (j.1 + 1) * a) := by
          intro h
          have : i.1 = j.1 := by nlinarith
          exact hij (Fin.ext this)
        have hcjx : c j x = x := Equiv.Perm.extendDomain_apply_not_subtype (finRotate a) (blockEmb j) hxj
        have hcjci : c j (c i x) = c i x :=
          Equiv.Perm.extendDomain_apply_not_subtype (finRotate a) (blockEmb j) hcix_not_j
        rw [hcjx, hcjci]
      · by_cases hxj : j.1 * a ≤ x.1 ∧ x.1 < (j.1 + 1) * a
        · have hcjx_in : j.1 * a ≤ (c j x).1 ∧ (c j x).1 < (j.1 + 1) * a := by
            let k := (blockEmb j).symm ⟨x, hxj⟩
            have hkx : (blockEmb j k).1 = x := by simp [k]
            rw [← hkx, hc_apply_in]
            exact (blockEmb j (k + 1)).2
          have hcjx_not_i : ¬ (i.1 * a ≤ (c j x).1 ∧ (c j x).1 < (i.1 + 1) * a) := by
            intro h
            have : i.1 = j.1 := by nlinarith
            exact hij (Fin.ext this)
          have hcix : c i x = x := Equiv.Perm.extendDomain_apply_not_subtype (finRotate a) (blockEmb i) hxi
          have hcicj : c i (c j x) = c j x :=
            Equiv.Perm.extendDomain_apply_not_subtype (finRotate a) (blockEmb i) hcjx_not_i
          rw [hcix, hcicj]
        · have hcix : c i x = x := Equiv.Perm.extendDomain_apply_not_subtype (finRotate a) (blockEmb i) hxi
          have hcjx : c j x = x := Equiv.Perm.extendDomain_apply_not_subtype (finRotate a) (blockEmb j) hxj
          rw [hcix, hcjx, hcix]
  let cAlt (i : Fin (d + 1)) : alternatingGroup (Fin N) :=
    ⟨c i, Equiv.Perm.mem_alternatingGroup.mpr (hc_sign i)⟩
  let factorHom (i : Fin (d + 1)) : Multiplicative (ZMod a) →* alternatingGroup (Fin N) :=
    { toFun := fun z => cAlt i ^ (Multiplicative.toAdd z).val
      map_one' := by simp
      map_mul' := fun z₁ z₂ => by
        apply Subtype.ext
        change c i ^ (Multiplicative.toAdd z₁ + Multiplicative.toAdd z₂).val =
          c i ^ (Multiplicative.toAdd z₁).val * c i ^ (Multiplicative.toAdd z₂).val
        rw [← pow_add, ZMod.val_add]
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd z₁).val + (Multiplicative.toAdd z₂).val) a
        conv_rhs => rw [← hdiv, pow_add, pow_mul, hc_order i, one_pow, one_mul] }
  have hfactor_comm : ∀ i j : Fin (d + 1), ∀ x y,
      Commute (factorHom i x) (factorHom j y) := by
    intro i j x y
    change (cAlt i ^ _ : alternatingGroup (Fin N)) * (cAlt j ^ _) =
      (cAlt j ^ _) * (cAlt i ^ _)
    apply Subtype.ext
    exact (hc_comm i j).pow_pow _ _
  let φFun (f : Fin (d + 1) → Multiplicative (ZMod a)) : alternatingGroup (Fin N) :=
    ((List.finRange (d + 1)).map fun i => factorHom i (f i)).prod
  have hlist_mul : ∀ (l : List (Fin (d + 1))) (f g : Fin (d + 1) → Multiplicative (ZMod a)),
      l.Nodup →
      (l.map fun i => factorHom i (f i * g i)).prod =
        (l.map fun i => factorHom i (f i)).prod * (l.map fun i => factorHom i (g i)).prod := by
    intro l f g hnodup
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [map_mul, ih (List.nodup_cons.mp hnodup).2]
      have hcomm_l : Commute (factorHom i (g i)) (l.map fun j => factorHom j (f j)).prod := by
        refine Commute.list_prod_right _ _ fun x hx => ?_
        rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
        exact hfactor_comm i j _ _
      calc factorHom i (f i) * factorHom i (g i) *
            ((l.map fun j => factorHom j (f j)).prod * (l.map fun j => factorHom j (g j)).prod)
          = factorHom i (f i) * (factorHom i (g i) * (l.map fun j => factorHom j (f j)).prod) *
              (l.map fun j => factorHom j (g j)).prod := by group
        _ = factorHom i (f i) * ((l.map fun j => factorHom j (f j)).prod * factorHom i (g i)) *
              (l.map fun j => factorHom j (g j)).prod := by rw [hcomm_l.eq]
        _ = factorHom i (f i) * (l.map fun j => factorHom j (f j)).prod *
              (factorHom i (g i) * (l.map fun j => factorHom j (g j)).prod) := by group
  let φ : (Fin (d + 1) → Multiplicative (ZMod a)) →* alternatingGroup (Fin N) :=
    { toFun := φFun
      map_one' := by
        change ((List.finRange (d + 1)).map fun i => factorHom i 1).prod = 1
        simp
      map_mul' := fun f g => hlist_mul (List.finRange (d + 1)) f g (List.nodup_finRange _) }
  have hact_list : ∀ (l : List (Fin (d + 1))) (f : Fin (d + 1) → Multiplicative (ZMod a))
      (i : Fin (d + 1)), l.Nodup →
      (((l.map fun j => factorHom j (f j)).prod : alternatingGroup (Fin N)) : Equiv.Perm (Fin N))
        (blockEmb i ⟨0, ha_pos⟩).1 =
        if i ∈ l then
          (blockEmb i ⟨(Multiplicative.toAdd (f i)).val, ZMod.val_lt _⟩).1
        else (blockEmb i ⟨0, ha_pos⟩).1 := by
    intro l f i hnodup
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, Equiv.Perm.mul_apply]
      have hnd := List.nodup_cons.mp hnodup
      rw [ih hnd.2]
      by_cases hij : i = j
      · subst hij
        simp only [hnd.1, ↓reduceIte, List.mem_cons, true_or]
        have h := hc_pow_in i (Multiplicative.toAdd (f i)).val ⟨0, ha_pos⟩
        have hmod : (0 + (Multiplicative.toAdd (f i)).val) % a = (Multiplicative.toAdd (f i)).val := by
          rw [zero_add, Nat.mod_eq_of_lt (ZMod.val_lt _)]
        have hfin : (⟨(0 + (Multiplicative.toAdd (f i)).val) % a, Nat.mod_lt _ ha_pos⟩ : Fin a) =
            ⟨(Multiplicative.toAdd (f i)).val, ZMod.val_lt _⟩ := Fin.ext hmod
        rw [hfin] at h
        exact h
      · have hnotj : ¬ (j.1 * a ≤ (blockEmb i ⟨0, ha_pos⟩).1.1 ∧
            (blockEmb i ⟨0, ha_pos⟩).1.1 < (j.1 + 1) * a) := by
          intro h
          have : i.1 = j.1 := by have := (blockEmb i ⟨0, ha_pos⟩).2; nlinarith
          exact hij (Fin.ext this)
        by_cases hil : i ∈ l
        · have hnotj2 : ¬ (j.1 * a ≤ (blockEmb i ⟨(Multiplicative.toAdd (f i)).val, ZMod.val_lt _⟩).1.1 ∧
              (blockEmb i ⟨(Multiplicative.toAdd (f i)).val, ZMod.val_lt _⟩).1.1 < (j.1 + 1) * a) := by
            intro h
            have : i.1 = j.1 := by
              have := (blockEmb i ⟨(Multiplicative.toAdd (f i)).val, ZMod.val_lt _⟩).2
              nlinarith
            exact hij (Fin.ext this)
          simp only [hil, ↓reduceIte, List.mem_cons, hij, false_or]
          exact hc_pow_out j _ _ hnotj2
        · simp only [hil, ↓reduceIte, List.mem_cons, hij, or_self]
          exact hc_pow_out j _ _ hnotj
  refine ⟨φ, ?_⟩
  intro f g hfg
  funext i
  have h1 := hact_list (List.finRange (d + 1)) f i (List.nodup_finRange _)
  have h2 := hact_list (List.finRange (d + 1)) g i (List.nodup_finRange _)
  have hmem : i ∈ List.finRange (d + 1) := List.mem_finRange i
  simp only [hmem, ↓reduceIte] at h1 h2
  have heq : (blockEmb i ⟨(Multiplicative.toAdd (f i)).val, ZMod.val_lt _⟩).1 =
      (blockEmb i ⟨(Multiplicative.toAdd (g i)).val, ZMod.val_lt _⟩).1 := by
    rw [← h1, ← h2]
    exact congrArg (fun u : alternatingGroup (Fin N) =>
      (u : Equiv.Perm (Fin N)) (blockEmb i ⟨0, ha_pos⟩).1) hfg
  have hval_eq : (Multiplicative.toAdd (f i)).val = (Multiplicative.toAdd (g i)).val :=
    congrArg Fin.val ((blockEmb i).injective (Subtype.ext heq))
  apply Multiplicative.toAdd.injective
  exact (ZMod.val_injective a) hval_eq

/-- For a commuting finite group `E` of prime exponent `ℓ` acting on a finite-dimensional vector
space `V` over an algebraically closed field `L` with `(ℓ : L) ≠ 0`, `|ρ(E)| ≤ ℓ ^ dim V`. -/
private lemma card_range_le_pow_of_comm_exp_prime {L : Type*} [Field L] [IsAlgClosed L]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hchar : (ℓ : L) ≠ 0)
    {E : Type*} [CommGroup E] [Fintype E] (hexp : ∀ g : E, g ^ ℓ = 1) :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
      (ρ : E →* (V ≃ₗ[L] V)), Module.finrank L V = n → Nat.card ρ.range ≤ ℓ ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ ρ hdim
    classical
    by_cases hn0 : n = 0
    · subst hn0
      have hsub : Subsingleton V := Module.finrank_zero_iff.mp hdim
      have hsubE : Subsingleton (V ≃ₗ[L] V) :=
        ⟨fun f g => LinearEquiv.ext fun _ => Subsingleton.elim _ _⟩
      have hsubR : Subsingleton ρ.range := inferInstance
      have hle1 : Nat.card ρ.range ≤ 1 := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_one_iff_subsingleton.mpr hsubR
      simpa using hle1
    · have hdim_pos : 0 < Module.finrank L V := by omega
      have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hdim_pos
      by_cases hscal : ∀ g : E, ∃ c : L, ∀ v : V, ρ g v = c • v
      · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
        have hpoly_ne : (Polynomial.X ^ ℓ - 1 : L[X]) ≠ 0 := by
          intro h0
          have hc := congrArg (fun p : L[X] => p.coeff ℓ) h0
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hℓ.ne_zero] at hc
        let rfin : Finset L := (Polynomial.X ^ ℓ - 1 : L[X]).roots.toFinset
        have hrfin_le : rfin.card ≤ ℓ := by
          have hdeg : (Polynomial.X ^ ℓ - 1 : L[X]).natDegree ≤ ℓ := by compute_degree!
          exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)
        have hchoose : ∀ u : ρ.range, ∃ c : L, ∀ v : V, u.1 v = c • v := by
          rintro ⟨u, g, rfl⟩
          exact hscal g
        choose cFun hcFun using hchoose
        let emb : ρ.range → rfin := fun u => ⟨cFun u, by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
          rcases u.2 with ⟨g, hg⟩
          have hpow : (u.1 ^ ℓ) v₀ = v₀ := by
            rw [← hg, ← map_pow, hexp g, map_one]; rfl
          have hpow_c : ∀ m : ℕ, (u.1 ^ m) v₀ = (cFun u) ^ m • v₀ := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [pow_succ', LinearEquiv.mul_apply, ihm, hcFun u, smul_smul, pow_succ']
          rw [hpow_c ℓ] at hpow
          have hc1 : (cFun u) ^ ℓ = 1 := by
            have hsub0 : ((cFun u) ^ ℓ - 1) • v₀ = 0 := by
              rw [sub_smul, one_smul, hpow, sub_self]
            exact sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right hv₀)
          simp [hc1]⟩
        have hemb_inj : Function.Injective emb := by
          intro u₁ u₂ heq
          have hc : cFun u₁ = cFun u₂ := congrArg Subtype.val heq
          apply Subtype.ext
          apply LinearEquiv.ext
          intro v
          rw [hcFun u₁ v, hcFun u₂ v, hc]
        have hle : Nat.card ρ.range ≤ rfin.card := by
          have h := Nat.card_le_card_of_injective emb hemb_inj
          have hcf : Nat.card rfin = rfin.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
          rwa [hcf] at h
        have hpow_ge : ℓ ≤ ℓ ^ n := Nat.le_self_pow hn0 ℓ
        exact hle.trans (hrfin_le.trans hpow_ge)
      · push Not at hscal
        obtain ⟨g₀, hg₀⟩ := hscal
        let T : Module.End L V := (ρ g₀).toLinearMap
        obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
        obtain ⟨v_eig, hv_eig⟩ := hμ.exists_hasEigenvector
        have hW1_ne_bot : LinearMap.ker (T - μ • LinearMap.id) ≠ ⊥ := by
          intro hbot
          have hmem : v_eig ∈ LinearMap.ker (T - μ • LinearMap.id) := by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
              sub_eq_zero]
            exact hv_eig.apply_eq_smul
          rw [hbot, Submodule.mem_bot] at hmem
          exact hv_eig.2 hmem
        have hW1_ne_top : LinearMap.ker (T - μ • LinearMap.id) ≠ ⊤ := by
          intro htop
          obtain ⟨v, hv⟩ := hg₀ μ
          have hmem : v ∈ LinearMap.ker (T - μ • LinearMap.id) := by rw [htop]; trivial
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            sub_eq_zero] at hmem
          exact hv hmem
        have hT_pow : T ^ ℓ = 1 := by
          have : (ρ g₀) ^ ℓ = 1 := by rw [← map_pow, hexp g₀, map_one]
          ext v
          have hpow_eq : ∀ m : ℕ, (T ^ m) v = ((ρ g₀) ^ m) v := by
            intro m
            induction m with
            | zero => rfl
            | succ m ihm =>
              rw [pow_succ', Module.End.mul_apply, ihm, pow_succ', LinearEquiv.mul_apply]; rfl
          rw [hpow_eq ℓ, this]; rfl
        have hμ_pow : μ ^ ℓ = 1 := by
          obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW1_ne_bot
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            sub_eq_zero] at hv_mem
          have hpow_v : ∀ m : ℕ, (T ^ m) v = μ ^ m • v := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [pow_succ', Module.End.mul_apply, ihm, map_smul, hv_mem, smul_smul, pow_succ]
          have h1 : μ ^ ℓ • v = v := by rw [← hpow_v ℓ, hT_pow]; rfl
          have h0 : (μ ^ ℓ - 1) • v = 0 := by rw [sub_smul, one_smul, h1, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv_ne)
        have hμ_ne : μ ≠ 0 := by
          intro h0; subst h0; rw [zero_pow hℓ.ne_zero] at hμ_pow; exact zero_ne_one hμ_pow
        let Q : L[X] := ∑ j ∈ Finset.range ℓ, Polynomial.C (μ ^ (ℓ - 1 - j)) * Polynomial.X ^ j
        have hXQ : (Polynomial.X - Polynomial.C μ) * Q = Polynomial.X ^ ℓ - 1 := by
          have hsub : (Polynomial.X - Polynomial.C μ) * Q =
              ∑ j ∈ Finset.range ℓ, Polynomial.C (μ ^ (ℓ - 1 - j)) * Polynomial.X ^ (j + 1) -
              ∑ j ∈ Finset.range ℓ, Polynomial.C (μ ^ (ℓ - j)) * Polynomial.X ^ j := by
            rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun j _ => by ring
            · refine Finset.sum_congr rfl fun j hj => ?_
              have hjlt : j < ℓ := Finset.mem_range.mp hj
              have hexp_eq : ℓ - j = (ℓ - 1 - j) + 1 := by omega
              rw [hexp_eq, pow_succ, map_mul]
              ring
          rw [hsub]
          have hshift : ∑ j ∈ Finset.range ℓ, Polynomial.C (μ ^ (ℓ - 1 - j)) * Polynomial.X ^ (j + 1) =
              ∑ j ∈ Finset.range ℓ, Polynomial.C (μ ^ (ℓ - (j + 1))) * Polynomial.X ^ (j + 1) :=
            Finset.sum_congr rfl fun j _ => by
              have hsub1 : ℓ - 1 - j = ℓ - (j + 1) := by rw [Nat.sub_sub, Nat.add_comm]
              rw [hsub1]
          rw [hshift]
          have htele : (∑ j ∈ Finset.range ℓ,
              (Polynomial.C (μ ^ (ℓ - (j + 1))) * Polynomial.X ^ (j + 1) -
               Polynomial.C (μ ^ (ℓ - j)) * Polynomial.X ^ j)) =
              Polynomial.C (μ ^ (ℓ - ℓ)) * Polynomial.X ^ ℓ -
              Polynomial.C (μ ^ (ℓ - 0)) * Polynomial.X ^ 0 :=
            Finset.sum_range_sub (fun j => Polynomial.C (μ ^ (ℓ - j)) * Polynomial.X ^ j) ℓ
          rw [← Finset.sum_sub_distrib, htele]
          simp [hμ_pow]
        have hQ_eval : Q.eval μ ≠ 0 := by
          have hev : Q.eval μ = (ℓ : L) * μ ^ (ℓ - 1) := by
            simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X]
            have hterm : ∀ j ∈ Finset.range ℓ, μ ^ (ℓ - 1 - j) * μ ^ j = μ ^ (ℓ - 1) := by
              intro j hj
              have hjlt : j < ℓ := Finset.mem_range.mp hj
              have hℓ1 : 1 ≤ ℓ := hℓ.one_lt.le
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [hev]
          exact mul_ne_zero hchar (pow_ne_zero _ hμ_ne)
        let W₁ : Submodule L V := LinearMap.ker (T - μ • LinearMap.id)
        let W₂ : Submodule L V := LinearMap.ker (Polynomial.aeval T Q)
        have hcompl : IsCompl W₁ W₂ := by
          constructor
          · rw [disjoint_iff, eq_bot_iff]
            intro v ⟨hv1, hv2⟩
            rw [Submodule.mem_bot]
            rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.id_apply, sub_eq_zero] at hv1
            have haev : Polynomial.aeval T Q v = (Q.eval μ) • v := by
              simp only [Q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
                LinearMap.sum_apply, Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
                Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_smul]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hpow_v : ∀ m : ℕ, (T ^ m) v = μ ^ m • v := by
                intro m
                induction m with
                | zero => simp
                | succ m ihm =>
                  rw [pow_succ', Module.End.mul_apply, ihm, map_smul, hv1, smul_smul, pow_succ]
              rw [hpow_v j, smul_pow, one_pow, LinearMap.smul_apply, Module.End.one_apply, smul_smul]
            rw [SetLike.mem_coe, LinearMap.mem_ker, haev] at hv2
            exact (smul_eq_zero.mp hv2).resolve_left hQ_eval
          · rw [codisjoint_iff, eq_top_iff]
            intro v _
            have hdvd : Polynomial.X - Polynomial.C μ ∣ Q - Polynomial.C (Q.eval μ) := by
              rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
                Polynomial.eval_C, sub_self]
            rcases hdvd with ⟨R, hR⟩
            let v₁ : V := (Q.eval μ)⁻¹ • (Polynomial.aeval T Q v)
            let v₂ : V := - ((Q.eval μ)⁻¹ • (Polynomial.aeval T ((Polynomial.X - Polynomial.C μ) * R) v))
            have hv1 : v₁ ∈ W₁ := by
              rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
              have hlin : T v₁ - μ • v₁ =
                  (Q.eval μ)⁻¹ • (Polynomial.aeval T ((Polynomial.X - Polynomial.C μ) * Q) v) := by
                simp only [v₁, map_smul, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
                  Algebra.algebraMap_eq_smul_one, Module.End.mul_apply, LinearMap.sub_apply,
                  LinearMap.smul_apply, Module.End.one_apply, smul_sub, smul_comm μ]
              rw [hlin, hXQ, map_sub, map_pow, Polynomial.aeval_X, map_one, hT_pow, sub_self]
              simp
            have hv2 : v₂ ∈ W₂ := by
              rw [LinearMap.mem_ker]
              have hlin : Polynomial.aeval T Q v₂ =
                  - ((Q.eval μ)⁻¹ • (Polynomial.aeval T (Q * ((Polynomial.X - Polynomial.C μ) * R)) v)) := by
                simp only [v₂, map_neg, map_smul, map_mul, Module.End.mul_apply]
              have hcomm : Q * ((Polynomial.X - Polynomial.C μ) * R) =
                  ((Polynomial.X - Polynomial.C μ) * Q) * R := by ring
              rw [hlin, hcomm, hXQ, map_mul, map_sub, map_pow, Polynomial.aeval_X, map_one,
                hT_pow, sub_self, zero_mul]
              simp
            have hsum : v₁ + v₂ = v := by
              have hpoly1 : Polynomial.aeval T (Q - (Polynomial.X - Polynomial.C μ) * R) v =
                  (Q.eval μ) • v := by
                have hQsub : Q - (Polynomial.X - Polynomial.C μ) * R = Polynomial.C (Q.eval μ) := by
                  rw [← hR]; ring
                rw [hQsub, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
                simp
              rw [map_sub, LinearMap.sub_apply] at hpoly1
              calc v₁ + v₂
                  = (Q.eval μ)⁻¹ • (Polynomial.aeval T Q v -
                      Polynomial.aeval T ((Polynomial.X - Polynomial.C μ) * R) v) := by
                    simp [v₁, v₂, sub_eq_add_neg]
                _ = (Q.eval μ)⁻¹ • ((Q.eval μ) • v) := by rw [hpoly1]
                _ = v := by rw [smul_smul, inv_mul_cancel₀ hQ_eval, one_smul]
            rw [← hsum]
            exact Submodule.add_mem_sup hv1 hv2
        have hcomm_T : ∀ g : E, ∀ v : V, T (ρ g v) = ρ g (T v) := by
          intro g v
          have hc : ρ g₀ * ρ g = ρ g * ρ g₀ := by rw [← map_mul, ← map_mul, mul_comm]
          exact congrArg (fun f : V ≃ₗ[L] V => f v) hc
        have hW1_inv : ∀ g : E, ∀ v ∈ W₁, ρ g v ∈ W₁ := by
          intro g v hv
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            sub_eq_zero] at hv ⊢
          rw [hcomm_T g v, hv, map_smul]
        have hW2_inv : ∀ g : E, ∀ v ∈ W₂, ρ g v ∈ W₂ := by
          intro g v hv
          rw [LinearMap.mem_ker] at hv ⊢
          have hcomm_poly : ∀ (p : L[X]) (w : V),
              Polynomial.aeval T p (ρ g w) = ρ g (Polynomial.aeval T p w) := by
            intro p
            induction p using Polynomial.induction_on' with
            | add p₁ p₂ ih₁ ih₂ =>
              intro w; simp [ih₁ w, ih₂ w]
            | monomial k a =>
              intro w
              simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
                Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply, map_smul]
              congr 1
              induction k generalizing w with
              | zero => simp
              | succ k ihk =>
                rw [pow_succ', Module.End.mul_apply, ihk w, hcomm_T g]
                rfl
          rw [hcomm_poly Q v, hv, map_zero]
        let restr (W : Submodule L V) (hinv : ∀ g : E, ∀ v ∈ W, ρ g v ∈ W) :
            E →* (W ≃ₗ[L] W) :=
          { toFun := fun g =>
              { toFun := fun w => ⟨ρ g w.1, hinv g w.1 w.2⟩
                map_add' := fun x y => Subtype.ext (map_add (ρ g) x.1 y.1)
                map_smul' := fun c x => Subtype.ext (map_smul (ρ g) c x.1)
                invFun := fun w => ⟨ρ g⁻¹ w.1, hinv g⁻¹ w.1 w.2⟩
                left_inv := fun w => Subtype.ext (by
                  change (ρ g⁻¹ * ρ g) w.1 = w.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl)
                right_inv := fun w => Subtype.ext (by
                  change (ρ g * ρ g⁻¹) w.1 = w.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl) }
            map_one' := by ext ⟨w, _⟩; simp
            map_mul' := fun g₁ g₂ => by ext ⟨w, _⟩; simp }
        let ρ₁ := restr W₁ hW1_inv
        let ρ₂ := restr W₂ hW2_inv
        have hdim_sum : Module.finrank L W₁ + Module.finrank L W₂ = n := by
          rw [← hdim]
          exact Submodule.finrank_add_eq_of_isCompl hcompl
        have hdim1_pos : 0 < Module.finrank L W₁ := by
          by_contra h0; push Not at h0
          have hz : Module.finrank L W₁ = 0 := Nat.eq_zero_of_le_zero h0
          exact hW1_ne_bot (Submodule.finrank_eq_zero.mp hz)
        have hdim2_pos : 0 < Module.finrank L W₂ := by
          by_contra h0; push Not at h0
          have hW2_bot : W₂ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
          have hW1_top : W₁ = ⊤ := by
            have := hcompl.sup_eq_top
            rw [hW2_bot, sup_bot_eq] at this
            exact this
          exact hW1_ne_top hW1_top
        have hdim1_lt : Module.finrank L W₁ < n := by linarith
        have hdim2_lt : Module.finrank L W₂ < n := by linarith
        have hcard1 : Nat.card ρ₁.range ≤ ℓ ^ Module.finrank L W₁ :=
          ih (Module.finrank L W₁) hdim1_lt ρ₁ rfl
        have hcard2 : Nat.card ρ₂.range ≤ ℓ ^ Module.finrank L W₂ :=
          ih (Module.finrank L W₂) hdim2_lt ρ₂ rfl
        let pairMap : ρ.range → ρ₁.range × ρ₂.range := fun u =>
          let g := Classical.choose u.2
          (⟨ρ₁ g, g, rfl⟩, ⟨ρ₂ g, g, rfl⟩)
        have hpair_inj : Function.Injective pairMap := by
          intro u₁ u₂ heq
          let g₁ := Classical.choose u₁.2
          let g₂ := Classical.choose u₂.2
          have hg₁ : ρ g₁ = u₁.1 := Classical.choose_spec u₁.2
          have hg₂ : ρ g₂ = u₂.1 := Classical.choose_spec u₂.2
          have h1 : ρ₁ g₁ = ρ₁ g₂ := congrArg (fun p => p.1.1) heq
          have h2 : ρ₂ g₁ = ρ₂ g₂ := congrArg (fun p => p.2.1) heq
          apply Subtype.ext
          rw [← hg₁, ← hg₂]
          apply LinearEquiv.ext
          intro v
          have hv : v ∈ W₁ ⊔ W₂ := by rw [hcompl.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hv with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
          rw [map_add, map_add]
          have hw1_eq : ρ g₁ w₁ = ρ g₂ w₁ :=
            congrArg (fun f : W₁ ≃ₗ[L] W₁ => (f ⟨w₁, hw₁⟩ : V)) h1
          have hw2_eq : ρ g₁ w₂ = ρ g₂ w₂ :=
            congrArg (fun f : W₂ ≃ₗ[L] W₂ => (f ⟨w₂, hw₂⟩ : V)) h2
          rw [hw1_eq, hw2_eq]
        calc Nat.card ρ.range
            ≤ Nat.card (ρ₁.range × ρ₂.range) := Nat.card_le_card_of_injective pairMap hpair_inj
          _ = Nat.card ρ₁.range * Nat.card ρ₂.range := Nat.card_prod _ _
          _ ≤ ℓ ^ Module.finrank L W₁ * ℓ ^ Module.finrank L W₂ := Nat.mul_le_mul hcard1 hcard2
          _ = ℓ ^ (Module.finrank L W₁ + Module.finrank L W₂) := (pow_add _ _ _).symm
          _ = ℓ ^ n := by rw [hdim_sum]

/-- A finite abelian group acting on a nonzero finite-dimensional space over an algebraically
closed field has a common eigenvector. -/
private lemma exists_common_eigenspace_abelian {L : Type*} [Field L] [IsAlgClosed L]
    {A : Type*} [CommGroup A] [Fintype A] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
      (ρ : A →* (V ≃ₗ[L] V)), 0 < n → Module.finrank L V = n →
      ∃ (χ : A →* Lˣ) (v : V), v ≠ 0 ∧ ∀ a : A, ρ a v = (χ a : L) • v := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ ρ hn hdim
    classical
    have hdim_pos : 0 < Module.finrank L V := by omega
    have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hdim_pos
    by_cases hscal : ∀ a : A, ∃ c : L, ∀ v : V, ρ a v = c • v
    · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
      choose c hc using hscal
      have hc_ne : ∀ a : A, c a ≠ 0 := by
        intro a h0
        have := hc a v₀
        rw [h0, zero_smul] at this
        exact hv₀ ((ρ a).injective (by simpa using this))
      let χ : A →* Lˣ :=
        { toFun := fun a => Units.mk0 (c a) (hc_ne a)
          map_one' := by
            apply Units.ext
            have h1 : v₀ = c 1 • v₀ := by
              have := hc 1 v₀
              rw [map_one] at this
              exact this
            have h0 : (c 1 - 1) • v₀ = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
            exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv₀)
          map_mul' := fun a b => by
            apply Units.ext
            have hab : (c a * c b) • v₀ = c (a * b) • v₀ := by
              have h1 := hc (a * b) v₀
              rw [map_mul, LinearEquiv.mul_apply, hc b v₀, map_smul, hc a v₀, smul_smul,
                mul_comm (c b) (c a)] at h1
              exact h1
            have h0 : (c (a * b) - c a * c b) • v₀ = 0 := by
              rw [sub_smul, hab, sub_self]
            exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv₀) }
      exact ⟨χ, v₀, hv₀, fun a => hc a v₀⟩
    · push Not at hscal
      obtain ⟨a₀, ha₀⟩ := hscal
      let T : Module.End L V := (ρ a₀).toLinearMap
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
      obtain ⟨v_eig, hv_eig⟩ := hμ.exists_hasEigenvector
      let W : Submodule L V := LinearMap.ker (T - μ • LinearMap.id)
      have hW_ne_bot : W ≠ ⊥ := by
        intro hbot
        have hmem : v_eig ∈ W := by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            sub_eq_zero]
          exact hv_eig.apply_eq_smul
        rw [hbot, Submodule.mem_bot] at hmem
        exact hv_eig.2 hmem
      have hW_ne_top : W ≠ ⊤ := by
        intro htop
        obtain ⟨v, hv⟩ := ha₀ μ
        have hmem : v ∈ W := by rw [htop]; trivial
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero] at hmem
        exact hv hmem
      have hW_inv : ∀ a : A, ∀ v ∈ W, ρ a v ∈ W := by
        intro a v hv
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero] at hv ⊢
        have hc : ρ a₀ * ρ a = ρ a * ρ a₀ := by rw [← map_mul, ← map_mul, mul_comm]
        have hcomm : T (ρ a v) = ρ a (T v) := congrArg (fun f : V ≃ₗ[L] V => f v) hc
        rw [hcomm, hv, map_smul]
      let ρW : A →* (W ≃ₗ[L] W) :=
        { toFun := fun a =>
            { toFun := fun w => ⟨ρ a w.1, hW_inv a w.1 w.2⟩
              map_add' := fun x y => Subtype.ext (map_add (ρ a) x.1 y.1)
              map_smul' := fun c x => Subtype.ext (map_smul (ρ a) c x.1)
              invFun := fun w => ⟨ρ a⁻¹ w.1, hW_inv a⁻¹ w.1 w.2⟩
              left_inv := fun w => Subtype.ext (by
                change (ρ a⁻¹ * ρ a) w.1 = w.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl)
              right_inv := fun w => Subtype.ext (by
                change (ρ a * ρ a⁻¹) w.1 = w.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl) }
          map_one' := by ext ⟨w, _⟩; simp
          map_mul' := fun a₁ a₂ => by ext ⟨w, _⟩; simp }
      have hW_pos : 0 < Module.finrank L W := by
        by_contra h0; push Not at h0
        exact hW_ne_bot (Submodule.finrank_eq_zero.mp (by omega))
      have hW_lt : Module.finrank L W < n := by
        rw [← hdim]
        exact Submodule.finrank_lt hW_ne_top
      obtain ⟨χ, w, hw_ne, hw_act⟩ := ih (Module.finrank L W) hW_lt ρW hW_pos rfl
      refine ⟨χ, w.1, fun h0 => hw_ne (Subtype.ext h0), fun a => ?_⟩
      exact congrArg Subtype.val (hw_act a)

/-- Eigenvectors of a group action for pairwise distinct 1-dimensional characters are linearly
independent. -/
private lemma linearIndependent_eigenvectors {L A V : Type*} [Field L] [Group A]
    [AddCommGroup V] [Module L V] [DecidableEq (A →* Lˣ)] (ρ : A →* (V ≃ₗ[L] V)) :
    ∀ (s : Finset (A →* Lˣ)) (v : (A →* Lˣ) → V),
      (∀ χ ∈ s, v χ ≠ 0) →
      (∀ χ ∈ s, ∀ a : A, ρ a (v χ) = (χ a : L) • v χ) →
      ∀ c : (A →* Lˣ) → L, (∑ χ ∈ s, c χ • v χ = 0) → ∀ χ ∈ s, c χ = 0 := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _ _ _ _ _ h; exact (Finset.notMem_empty _ h).elim
  | @insert χ₀ s hχ₀ ih =>
    intro v hv_ne hv_act c hsum
    rw [Finset.sum_insert hχ₀] at hsum
    have hs_zero : ∀ χ ∈ s, c χ = 0 := by
      have hkill : ∀ a : A, ∑ χ ∈ s, (c χ * ((χ a : L) - (χ₀ a : L))) • v χ = 0 := by
        intro a
        have h1 : ρ a (c χ₀ • v χ₀ + ∑ χ ∈ s, c χ • v χ) -
            (χ₀ a : L) • (c χ₀ • v χ₀ + ∑ χ ∈ s, c χ • v χ) = 0 := by
          rw [hsum, map_zero, smul_zero, sub_self]
        rw [map_add, map_smul, map_sum, hv_act χ₀ (Finset.mem_insert_self _ _) a,
          smul_add, smul_comm (χ₀ a : L) (c χ₀), Finset.smul_sum] at h1
        have hsimp : (c χ₀ • (χ₀ a : L) • v χ₀ + ∑ x ∈ s, ρ a (c x • v x)) -
            (c χ₀ • (χ₀ a : L) • v χ₀ + ∑ x ∈ s, (χ₀ a : L) • c x • v x) =
            ∑ x ∈ s, (c x * ((x a : L) - (χ₀ a : L))) • v x := by
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun χ hχ => ?_
          rw [map_smul, hv_act χ (Finset.mem_insert_of_mem hχ) a, smul_smul, smul_smul,
            ← sub_smul]
          congr 1; ring
        rw [← hsimp]
        exact h1
      intro χ hχ
      have hne : χ ≠ χ₀ := fun h => hχ₀ (h ▸ hχ)
      have hex_a : ∃ a : A, (χ a : L) ≠ (χ₀ a : L) := by
        by_contra hall
        push Not at hall
        apply hne
        ext a
        exact hall a
      obtain ⟨a, ha⟩ := hex_a
      have hprod0 := ih v (fun x hx => hv_ne x (Finset.mem_insert_of_mem hx))
        (fun x hx => hv_act x (Finset.mem_insert_of_mem hx))
        (fun x => c x * ((x a : L) - (χ₀ a : L))) (hkill a) χ hχ
      exact (mul_eq_zero.mp hprod0).resolve_right (sub_ne_zero.mpr ha)
    intro χ hχ
    rcases Finset.mem_insert.mp hχ with rfl | hχs
    · have hsum_s : ∑ x ∈ s, c x • v x = 0 := Finset.sum_eq_zero fun x hx => by
        rw [hs_zero x hx, zero_smul]
      rw [hsum_s, add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right (hv_ne χ (Finset.mem_insert_self _ _))
    · exact hs_zero χ hχs

/-- Every finite `ℓ`-group acting faithfully on a vector space of dimension `< ℓ` over an
algebraically closed field of characteristic `≠ ℓ` is commutative (§7.1). -/
private lemma pgroup_comm_of_finrank_lt {L : Type*} [Field L] [IsAlgClosed L]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hchar : (ℓ : L) ≠ 0) :
    ∀ (n : ℕ), n < ℓ →
      ∀ {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
        {P : Type*} [Group P] [Fintype P],
        IsPGroup ℓ P →
        ∀ (ρ : P →* (V ≃ₗ[L] V)), Function.Injective ρ → Module.finrank L V = n →
        ∀ x y : P, x * y = y * x := by
  have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn_lt V _ _ _ P _ _ hP ρ hρ_inj hdim
    classical
    by_cases hred : ∃ W : Submodule L V, W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ g : P, ∀ v ∈ W, ρ g v ∈ W
    · obtain ⟨W, hW_bot, hW_top, hW_inv⟩ := hred
      obtain ⟨W₀, hW₀⟩ := Submodule.exists_isCompl W
      let π₀ : V →ₗ[L] W := Submodule.projectionOnto W W₀ hW₀
      have hcardP_ne : (Fintype.card P : L) ≠ 0 := by
        obtain ⟨k, hk⟩ := hP.exists_card_eq
        rw [Nat.card_eq_fintype_card] at hk
        rw [hk, Nat.cast_pow]
        exact pow_ne_zero k hchar
      let ρW : P →* (W ≃ₗ[L] W) :=
        { toFun := fun g =>
            { toFun := fun w => ⟨ρ g w.1, hW_inv g w.1 w.2⟩
              map_add' := fun x y => Subtype.ext (map_add (ρ g) x.1 y.1)
              map_smul' := fun c x => Subtype.ext (map_smul (ρ g) c x.1)
              invFun := fun w => ⟨ρ g⁻¹ w.1, hW_inv g⁻¹ w.1 w.2⟩
              left_inv := fun w => Subtype.ext (by
                change (ρ g⁻¹ * ρ g) w.1 = w.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl)
              right_inv := fun w => Subtype.ext (by
                change (ρ g * ρ g⁻¹) w.1 = w.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl) }
          map_one' := by ext ⟨w, _⟩; simp
          map_mul' := fun g₁ g₂ => by ext ⟨w, _⟩; simp }
      let π : V →ₗ[L] W :=
        (Fintype.card P : L)⁻¹ • ∑ g : P, (ρW g⁻¹).toLinearMap.comp (π₀.comp (ρ g).toLinearMap)
      have hπ_id : ∀ w : W, π w.1 = w := by
        intro w
        simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap]
        have hterm : ∀ g : P, ρW g⁻¹ (π₀ (ρ g w.1)) = w := by
          intro g
          have hmem : ρ g w.1 = (ρW g w).1 := rfl
          rw [hmem]
          have hproj : π₀ (ρW g w).1 = ρW g w := Submodule.projectionOnto_apply_left hW₀ (ρW g w)
          rw [hproj]
          change (ρW g⁻¹ * ρW g) w = w
          rw [← map_mul, inv_mul_cancel, map_one]; rfl
        rw [Finset.sum_congr rfl (fun g _ => hterm g), Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul L, smul_smul, inv_mul_cancel₀ hcardP_ne, one_smul]
      have hπ_equiv : ∀ (h : P) (v : V), π (ρ h v) = ρW h (π v) := by
        intro h v
        simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, map_smul, map_sum]
        congr 1
        rw [← Equiv.sum_comp (Equiv.mulRight h⁻¹)]
        refine Finset.sum_congr rfl fun g _ => ?_
        have h1 : ρ (g * h⁻¹) (ρ h v) = ρ g v := by
          change (ρ (g * h⁻¹) * ρ h) v = ρ g v
          rw [← map_mul, inv_mul_cancel_right]
        have h2 : ρW (g * h⁻¹)⁻¹ = ρW h * ρW g⁻¹ := by
          rw [mul_inv_rev, inv_inv, map_mul]
        change ρW (g * h⁻¹)⁻¹ (π₀ (ρ (g * h⁻¹) (ρ h v))) = ρW h (ρW g⁻¹ (π₀ (ρ g v)))
        rw [h1, h2]
        rfl
      let W' : Submodule L V := LinearMap.ker π
      have hW'_inv : ∀ g : P, ∀ v ∈ W', ρ g v ∈ W' := by
        intro g v hv
        rw [LinearMap.mem_ker] at hv ⊢
        rw [hπ_equiv g v, hv, map_zero]
      have hcompl : IsCompl W W' := by
        constructor
        · rw [disjoint_iff, eq_bot_iff]
          intro v ⟨hvW, hvW'⟩
          rw [Submodule.mem_bot]
          rw [SetLike.mem_coe, LinearMap.mem_ker] at hvW'
          have := hπ_id ⟨v, hvW⟩
          rw [hvW'] at this
          exact (congrArg Subtype.val this).symm
        · rw [codisjoint_iff, eq_top_iff]
          intro v _
          have hv' : v - (π v).1 ∈ W' := by
            rw [LinearMap.mem_ker, map_sub, hπ_id, sub_self]
          have hsum : (π v).1 + (v - (π v).1) = v := by abel
          rw [← hsum]
          exact Submodule.add_mem_sup (π v).2 hv'
      let ρW' : P →* (W' ≃ₗ[L] W') :=
        { toFun := fun g =>
            { toFun := fun w => ⟨ρ g w.1, hW'_inv g w.1 w.2⟩
              map_add' := fun x y => Subtype.ext (map_add (ρ g) x.1 y.1)
              map_smul' := fun c x => Subtype.ext (map_smul (ρ g) c x.1)
              invFun := fun w => ⟨ρ g⁻¹ w.1, hW'_inv g⁻¹ w.1 w.2⟩
              left_inv := fun w => Subtype.ext (by
                change (ρ g⁻¹ * ρ g) w.1 = w.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl)
              right_inv := fun w => Subtype.ext (by
                change (ρ g * ρ g⁻¹) w.1 = w.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl) }
          map_one' := by ext ⟨w, _⟩; simp
          map_mul' := fun g₁ g₂ => by ext ⟨w, _⟩; simp }
      have hdim_sum : Module.finrank L W + Module.finrank L W' = n := by
        rw [← hdim]
        exact Submodule.finrank_add_eq_of_isCompl hcompl
      have hdim1_pos : 0 < Module.finrank L W := by
        by_contra h0; push Not at h0
        exact hW_bot (Submodule.finrank_eq_zero.mp (by omega))
      have hdim2_pos : 0 < Module.finrank L W' := by
        by_contra h0; push Not at h0
        have hW'_bot : W' = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        have hW_t := hcompl.sup_eq_top
        rw [hW'_bot, sup_bot_eq] at hW_t
        exact hW_top hW_t
      let ρW_q : (P ⧸ ρW.ker) →* (W ≃ₗ[L] W) :=
        QuotientGroup.lift ρW.ker ρW (fun _ h => h)
      let ρW'_q : (P ⧸ ρW'.ker) →* (W' ≃ₗ[L] W') :=
        QuotientGroup.lift ρW'.ker ρW' (fun _ h => h)
      have hρW_q_inj : Function.Injective ρW_q := by
        intro q₁ q₂ heq
        rcases QuotientGroup.mk_surjective q₁ with ⟨x₁, rfl⟩
        rcases QuotientGroup.mk_surjective q₂ with ⟨x₂, rfl⟩
        rw [QuotientGroup.eq, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
        exact heq
      have hρW'_q_inj : Function.Injective ρW'_q := by
        intro q₁ q₂ heq
        rcases QuotientGroup.mk_surjective q₁ with ⟨x₁, rfl⟩
        rcases QuotientGroup.mk_surjective q₂ with ⟨x₂, rfl⟩
        rw [QuotientGroup.eq, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
        exact heq
      have hP1 : IsPGroup ℓ (P ⧸ ρW.ker) := hP.to_quotient ρW.ker
      have hP2 : IsPGroup ℓ (P ⧸ ρW'.ker) := hP.to_quotient ρW'.ker
      have hcomm1 := ih (Module.finrank L W) (by omega) (by omega) hP1 ρW_q hρW_q_inj rfl
      have hcomm2 := ih (Module.finrank L W') (by omega) (by omega) hP2 ρW'_q hρW'_q_inj rfl
      intro x y
      apply hρ_inj
      apply LinearEquiv.ext
      intro v
      have hv : v ∈ W ⊔ W' := by rw [hcompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hv with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      rw [map_add, map_add]
      have h1 : ρ (x * y) w₁ = ρ (y * x) w₁ := by
        have hc := hcomm1 (QuotientGroup.mk x) (QuotientGroup.mk y)
        have hc' : ρW (x * y) = ρW (y * x) := by
          have := congrArg ρW_q hc
          simpa [ρW_q, map_mul] using this
        exact congrArg (fun f : W ≃ₗ[L] W => (f ⟨w₁, hw₁⟩ : V)) hc'
      have h2 : ρ (x * y) w₂ = ρ (y * x) w₂ := by
        have hc := hcomm2 (QuotientGroup.mk x) (QuotientGroup.mk y)
        have hc' : ρW' (x * y) = ρW' (y * x) := by
          have := congrArg ρW'_q hc
          simpa [ρW'_q, map_mul] using this
        exact congrArg (fun f : W' ≃ₗ[L] W' => (f ⟨w₂, hw₂⟩ : V)) hc'
      rw [h1, h2]
    · push Not at hred
      by_contra hnoncomm
      push Not at hnoncomm
      obtain ⟨x₀, y₀, hxy⟩ := hnoncomm
      have hx₀_notZ : x₀ ∉ Subgroup.center P := by
        intro hxZ
        exact hxy (Subgroup.mem_center_iff.mp hxZ y₀).symm
      have hQ_nt : Nontrivial (P ⧸ Subgroup.center P) :=
        ⟨⟨QuotientGroup.mk x₀, 1, fun h => hx₀_notZ ((QuotientGroup.eq_one_iff x₀).mp h)⟩⟩
      have hQ_pg : IsPGroup ℓ (P ⧸ Subgroup.center P) := hP.to_quotient (Subgroup.center P)
      have hZQ_nt : Nontrivial (Subgroup.center (P ⧸ Subgroup.center P)) :=
        hQ_pg.center_nontrivial
      obtain ⟨q, hq_ne⟩ := exists_ne (1 : Subgroup.center (P ⧸ Subgroup.center P))
      obtain ⟨x, hx_mk⟩ := QuotientGroup.mk_surjective q.1
      have hx_notZ : x ∉ Subgroup.center P := by
        intro hxZ
        apply hq_ne
        apply Subtype.ext
        rw [← hx_mk]
        exact (QuotientGroup.eq_one_iff x).mpr hxZ
      have hx_comm_Z : ∀ g : P, g * x * g⁻¹ * x⁻¹ ∈ Subgroup.center P := by
        intro g
        rw [← QuotientGroup.eq_one_iff]
        have hqZ := Subgroup.mem_center_iff.mp q.2 (QuotientGroup.mk g)
        have hmk : QuotientGroup.mk (g * x * g⁻¹ * x⁻¹) =
            (QuotientGroup.mk g : P ⧸ Subgroup.center P) * q.1 *
              (QuotientGroup.mk g)⁻¹ * q.1⁻¹ := by
          rw [← hx_mk]; rfl
        rw [hmk, hqZ]
        group
      let A : Subgroup P := Subgroup.closure ((Subgroup.center P : Set P) ∪ {x})
      have hA_comm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
        have hgen : ∀ a ∈ (Subgroup.center P : Set P) ∪ {x},
            ∀ b ∈ (Subgroup.center P : Set P) ∪ {x}, a * b = b * a := by
          intro a ha b hb
          rcases ha with haZ | haX <;> rcases hb with hbZ | hbX
          · exact (Subgroup.mem_center_iff.mp haZ b).symm
          · rw [Set.mem_singleton_iff.mp hbX]
            exact (Subgroup.mem_center_iff.mp haZ x).symm
          · rw [Set.mem_singleton_iff.mp haX]
            exact Subgroup.mem_center_iff.mp hbZ x
          · rw [Set.mem_singleton_iff.mp haX, Set.mem_singleton_iff.mp hbX]
        intro a ha b hb
        induction ha using Subgroup.closure_induction with
        | mem u hu =>
          induction hb using Subgroup.closure_induction with
          | mem w hw => exact hgen u hu w hw
          | one => simp
          | mul w₁ w₂ _ _ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
          | inv w _ ihw =>
            calc u * w⁻¹ = w⁻¹ * (w * u) * w⁻¹ := by group
              _ = w⁻¹ * (u * w) * w⁻¹ := by rw [ihw]
              _ = w⁻¹ * u := by group
        | one => simp
        | mul u₁ u₂ _ _ ih₁ ih₂ => rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
        | inv u _ ihu =>
          calc u⁻¹ * b = u⁻¹ * (b * u) * u⁻¹ := by group
            _ = u⁻¹ * (u * b) * u⁻¹ := by rw [ihu]
            _ = b * u⁻¹ := by group
      have hA_norm : A.Normal := by
        constructor
        intro a ha g
        induction ha using Subgroup.closure_induction with
        | mem u hu =>
          rcases hu with huZ | huX
          · have hconj : g * u * g⁻¹ = u := by
              rw [Subgroup.mem_center_iff.mp huZ g]; group
            rw [hconj]
            exact Subgroup.subset_closure (Or.inl huZ)
          · rw [Set.mem_singleton_iff.mp huX]
            have hconj : g * x * g⁻¹ = (g * x * g⁻¹ * x⁻¹) * x := by group
            rw [hconj]
            exact A.mul_mem (Subgroup.subset_closure (Or.inl (hx_comm_Z g)))
              (Subgroup.subset_closure (Or.inr rfl))
        | one => simp
        | mul u₁ u₂ _ _ ih₁ ih₂ =>
          have : g * (u₁ * u₂) * g⁻¹ = (g * u₁ * g⁻¹) * (g * u₂ * g⁻¹) := by group
          rw [this]; exact A.mul_mem ih₁ ih₂
        | inv u _ ihu =>
          have : g * u⁻¹ * g⁻¹ = (g * u * g⁻¹)⁻¹ := by group
          rw [this]; exact A.inv_mem ihu
      let : CommGroup A :=
        { (inferInstance : Group A) with
          mul_comm := fun a b => Subtype.ext (hA_comm a.1 a.2 b.1 b.2) }
      have hn_pos : 0 < n := by
        by_contra h0; push Not at h0
        have hdim0 : Module.finrank L V = 0 := by omega
        have hsub : Subsingleton V := Module.finrank_zero_iff.mp hdim0
        have h1 : ρ x = ρ 1 := LinearEquiv.ext fun _ => Subsingleton.elim _ _
        exact hx_notZ ((hρ_inj h1) ▸ Subgroup.one_mem _)
      obtain ⟨χ₀, v₀, hv₀_ne, hv₀_act⟩ :=
        exists_common_eigenspace_abelian n (ρ.comp A.subtype) hn_pos hdim
      have hv₀_act' : ∀ a : A, ρ a.1 v₀ = (χ₀ a : L) • v₀ := hv₀_act
      let actChar (g : P) (χ : A →* Lˣ) : A →* Lˣ :=
        { toFun := fun a => χ ⟨g⁻¹ * a.1 * g, by
            have := hA_norm.conj_mem a.1 a.2 g⁻¹; simpa using this⟩
          map_one' := by
            have h1 : (⟨g⁻¹ * (1 : A).1 * g, by
                have := hA_norm.conj_mem 1 A.one_mem g⁻¹; simp⟩ : A) = 1 := by
              apply Subtype.ext; change g⁻¹ * (1 : A).1 * g = 1; simp
            rw [h1, map_one]
          map_mul' := fun a b => by
            have hmul : (⟨g⁻¹ * (a.1 * b.1) * g, by
                have := hA_norm.conj_mem (a.1 * b.1) (A.mul_mem a.2 b.2) g⁻¹; simpa using this⟩ : A) =
              ⟨g⁻¹ * a.1 * g, by
                have := hA_norm.conj_mem a.1 a.2 g⁻¹; simpa using this⟩ *
              ⟨g⁻¹ * b.1 * g, by
                have := hA_norm.conj_mem b.1 b.2 g⁻¹; simpa using this⟩ := by
              apply Subtype.ext
              change g⁻¹ * (a.1 * b.1) * g = (g⁻¹ * a.1 * g) * (g⁻¹ * b.1 * g)
              group
            exact (congrArg χ hmul).trans (map_mul χ _ _) }
      have hgv_act : ∀ (g : P) (a : A), ρ a.1 (ρ g v₀) = (actChar g χ₀ a : L) • (ρ g v₀) := by
        intro g a
        let a' : A := ⟨g⁻¹ * a.1 * g, by
          have := hA_norm.conj_mem a.1 a.2 g⁻¹; simpa using this⟩
        have h1 : ρ a.1 (ρ g v₀) = ρ g (ρ a'.1 v₀) := by
          change (ρ a.1 * ρ g) v₀ = (ρ g * ρ a'.1) v₀
          rw [← map_mul, ← map_mul]
          have : a.1 * g = g * (g⁻¹ * a.1 * g) := by group
          rw [this]
        rw [h1, hv₀_act' a', map_smul]
        rfl
      let orbit : Finset (A →* Lˣ) := Finset.univ.image (fun g : P => actChar g χ₀)
      have horbit_gt1 : 1 < orbit.card := by
        by_contra hle1
        push Not at hle1
        have hχ₀_mem : χ₀ ∈ orbit := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by
          apply MonoidHom.ext; intro a; simp [actChar]⟩
        have hall_eq : ∀ g : P, actChar g χ₀ = χ₀ := by
          intro g
          have hmem : actChar g χ₀ ∈ orbit := Finset.mem_image_of_mem _ (Finset.mem_univ g)
          exact Finset.card_le_one.mp hle1 (actChar g χ₀) hmem χ₀ hχ₀_mem
        let Wχ : Submodule L V :=
          { carrier := { v : V | ∀ a : A, ρ a.1 v = (χ₀ a : L) • v }
            add_mem' := fun {u w} hu hw a => by rw [map_add, hu a, hw a, smul_add]
            zero_mem' := fun a => by simp
            smul_mem' := fun c u hu a => by rw [map_smul, hu a, smul_comm] }
        have hWχ_bot : Wχ ≠ ⊥ := by
          intro hbot
          have hmem : v₀ ∈ Wχ := hv₀_act'
          rw [hbot, Submodule.mem_bot] at hmem
          exact hv₀_ne hmem
        have hWχ_inv : ∀ g : P, ∀ v ∈ Wχ, ρ g v ∈ Wχ := by
          intro g v hv a
          let a' : A := ⟨g⁻¹ * a.1 * g, by
            have := hA_norm.conj_mem a.1 a.2 g⁻¹; simpa using this⟩
          have h1 : ρ a.1 (ρ g v) = ρ g (ρ a'.1 v) := by
            change (ρ a.1 * ρ g) v = (ρ g * ρ a'.1) v
            rw [← map_mul, ← map_mul]
            have : a.1 * g = g * (g⁻¹ * a.1 * g) := by group
            rw [this]
          rw [h1, hv a', map_smul]
          have hact : actChar g χ₀ a = χ₀ a := congrArg (fun f : A →* Lˣ => f a) (hall_eq g)
          exact congrArg (fun u : Lˣ => (u : L) • ρ g v) hact
        have hWχ_top : Wχ = ⊤ := by
          by_contra hnt
          rcases hred Wχ hWχ_bot hnt with ⟨g, v, hv, hgv⟩
          exact hgv (hWχ_inv g v hv)
        apply hx_notZ
        rw [Subgroup.mem_center_iff]
        intro g
        apply hρ_inj
        apply LinearEquiv.ext
        intro v
        have hxA : x ∈ A := Subgroup.subset_closure (Or.inr rfl)
        have hgv : ρ g v ∈ Wχ := by rw [hWχ_top]; trivial
        have hv' : v ∈ Wχ := by rw [hWχ_top]; trivial
        have h1 : ρ x v = (χ₀ ⟨x, hxA⟩ : L) • v := hv' ⟨x, hxA⟩
        have h2 : ρ x (ρ g v) = (χ₀ ⟨x, hxA⟩ : L) • ρ g v := hgv ⟨x, hxA⟩
        have hmul1 : ρ (g * x) v = ρ g (ρ x v) := by rw [map_mul]; rfl
        have hmul2 : ρ (x * g) v = ρ x (ρ g v) := by rw [map_mul]; rfl
        rw [hmul1, hmul2, h1, map_smul, h2]
      let stab : Subgroup P :=
        { carrier := { g : P | actChar g χ₀ = χ₀ }
          mul_mem' := fun {g₁ g₂} h₁ h₂ => by
            apply MonoidHom.ext; intro a
            have hstep : actChar (g₁ * g₂) χ₀ a = actChar g₁ (actChar g₂ χ₀) a := by
              simp only [actChar, MonoidHom.coe_mk, OneHom.coe_mk]
              congr 1; apply Subtype.ext
              change (g₁ * g₂)⁻¹ * a.1 * (g₁ * g₂) = g₂⁻¹ * (g₁⁻¹ * a.1 * g₁) * g₂
              group
            rw [hstep, h₂, h₁]
          one_mem' := by apply MonoidHom.ext; intro a; simp [actChar]
          inv_mem' := fun {g} hg => by
            apply MonoidHom.ext; intro a
            have h3 := congrArg (fun f : A →* Lˣ => f ⟨g * a.1 * g⁻¹,
              hA_norm.conj_mem a.1 a.2 g⟩) hg
            have hsimp : (⟨g⁻¹ * (g * a.1 * g⁻¹) * g, by
                have := hA_norm.conj_mem (g * a.1 * g⁻¹) (hA_norm.conj_mem a.1 a.2 g) g⁻¹
                simpa using this⟩ : A) = a := by
              apply Subtype.ext; group
            have harg : (⟨g⁻¹⁻¹ * a.1 * g⁻¹, by
                have := hA_norm.conj_mem a.1 a.2 g⁻¹⁻¹; simpa using this⟩ : A) =
                ⟨g * a.1 * g⁻¹, hA_norm.conj_mem a.1 a.2 g⟩ := by
              apply Subtype.ext; simp
            change χ₀ ⟨g⁻¹⁻¹ * a.1 * g⁻¹, _⟩ = χ₀ a
            rw [harg]
            have h3' : χ₀ a = χ₀ ⟨g * a.1 * g⁻¹, hA_norm.conj_mem a.1 a.2 g⟩ := by
              simpa [actChar, hsimp] using h3
            exact h3'.symm }
      have horbit_eq_idx : orbit.card = stab.index := by
        let toOrb : (P ⧸ stab) → orbit := Quotient.lift
          (fun g => ⟨actChar g χ₀, Finset.mem_image_of_mem _ (Finset.mem_univ g)⟩)
          (fun g₁ g₂ hrel => by
            apply Subtype.ext
            have hmem : g₁⁻¹ * g₂ ∈ stab := QuotientGroup.leftRel_apply.mp hrel
            apply MonoidHom.ext; intro a
            have h1 := congrArg (fun f : A →* Lˣ => f ⟨g₁⁻¹ * a.1 * g₁, by
              have := hA_norm.conj_mem a.1 a.2 g₁⁻¹; simpa using this⟩) hmem
            have harg : (⟨(g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * a.1 * g₁) * (g₁⁻¹ * g₂), by
                have := hA_norm.conj_mem (g₁⁻¹ * a.1 * g₁)
                  (by have := hA_norm.conj_mem a.1 a.2 g₁⁻¹; simpa using this) (g₁⁻¹ * g₂)⁻¹
                simpa using this⟩ : A) =
                ⟨g₂⁻¹ * a.1 * g₂, by
                  have := hA_norm.conj_mem a.1 a.2 g₂⁻¹; simpa using this⟩ := by
              apply Subtype.ext; group
            change actChar g₁ χ₀ a = actChar g₂ χ₀ a
            have h1' : χ₀ ⟨g₂⁻¹ * a.1 * g₂, by
                have := hA_norm.conj_mem a.1 a.2 g₂⁻¹; simpa using this⟩ =
                χ₀ ⟨g₁⁻¹ * a.1 * g₁, by
                have := hA_norm.conj_mem a.1 a.2 g₁⁻¹; simpa using this⟩ := by
              have h1_eq : actChar (g₁⁻¹ * g₂) χ₀ ⟨g₁⁻¹ * a.1 * g₁, by
                  have := hA_norm.conj_mem a.1 a.2 g₁⁻¹; simpa using this⟩ =
                  χ₀ ⟨g₁⁻¹ * a.1 * g₁, by
                  have := hA_norm.conj_mem a.1 a.2 g₁⁻¹; simpa using this⟩ := h1
              change χ₀ ⟨(g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * a.1 * g₁) * (g₁⁻¹ * g₂), _⟩ = _ at h1_eq
              rw [harg] at h1_eq
              exact h1_eq
            exact h1'.symm)
        have hbij : Function.Bijective toOrb := by
          constructor
          · intro q₁ q₂ heq
            rcases QuotientGroup.mk_surjective q₁ with ⟨g₁, rfl⟩
            rcases QuotientGroup.mk_surjective q₂ with ⟨g₂, rfl⟩
            rw [QuotientGroup.eq]
            change actChar (g₁⁻¹ * g₂) χ₀ = χ₀
            have hact : actChar g₁ χ₀ = actChar g₂ χ₀ := congrArg Subtype.val heq
            apply MonoidHom.ext; intro a
            have h1 := congrArg (fun f : A →* Lˣ => f ⟨g₁ * a.1 * g₁⁻¹,
              hA_norm.conj_mem a.1 a.2 g₁⟩) hact
            have harg1 : (⟨g₁⁻¹ * (g₁ * a.1 * g₁⁻¹) * g₁, by
                have := hA_norm.conj_mem (g₁ * a.1 * g₁⁻¹) (hA_norm.conj_mem a.1 a.2 g₁) g₁⁻¹
                simpa using this⟩ : A) = a := by apply Subtype.ext; group
            have harg2 : (⟨g₂⁻¹ * (g₁ * a.1 * g₁⁻¹) * g₂, by
                have := hA_norm.conj_mem (g₁ * a.1 * g₁⁻¹) (hA_norm.conj_mem a.1 a.2 g₁) g₂⁻¹
                simpa using this⟩ : A) =
                ⟨(g₁⁻¹ * g₂)⁻¹ * a.1 * (g₁⁻¹ * g₂), by
                  have := hA_norm.conj_mem a.1 a.2 (g₁⁻¹ * g₂)⁻¹; simpa using this⟩ := by
              apply Subtype.ext; group
            change χ₀ ⟨(g₁⁻¹ * g₂)⁻¹ * a.1 * (g₁⁻¹ * g₂), _⟩ = χ₀ a
            have h1' : χ₀ a = χ₀ ⟨(g₁⁻¹ * g₂)⁻¹ * a.1 * (g₁⁻¹ * g₂), by
                have := hA_norm.conj_mem a.1 a.2 (g₁⁻¹ * g₂)⁻¹; simpa using this⟩ := by
              simpa [actChar, harg1, harg2] using h1
            exact h1'.symm
          · rintro ⟨χ, hχ⟩
            rcases Finset.mem_image.mp hχ with ⟨g, _, rfl⟩
            exact ⟨QuotientGroup.mk g, rfl⟩
        have hc := Nat.card_congr (Equiv.ofBijective toOrb hbij)
        have hco : Nat.card orbit = orbit.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        rw [hco] at hc
        rw [← hc, ← Subgroup.index_eq_card]
      have hℓ_le_orb : ℓ ≤ orbit.card := by
        have hdvd : orbit.card ∣ Nat.card P := by
          rw [horbit_eq_idx]
          exact Subgroup.index_dvd_card stab
        obtain ⟨k, hk⟩ := hP.exists_card_eq
        rw [hk] at hdvd
        obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hℓ).mp hdvd
        have hm_pos : 1 ≤ m := by
          by_contra h0
          have hm0 : m = 0 := by omega
          rw [hm0, pow_zero] at hm
          omega
        rw [hm]
        exact Nat.le_self_pow (by omega) ℓ
      have hpick : ∀ χ : A →* Lˣ, χ ∈ orbit →
          ∃ v : V, v ≠ 0 ∧ ∀ a : A, ρ a.1 v = (χ a : L) • v := by
        intro χ hχ
        rcases Finset.mem_image.mp hχ with ⟨g, _, rfl⟩
        exact ⟨ρ g v₀, fun h0 => hv₀_ne ((ρ g).injective (by simpa using h0)), hgv_act g⟩
      let vec : (A →* Lˣ) → V := fun χ =>
        if h : χ ∈ orbit then Classical.choose (hpick χ h) else 0
      have hli : LinearIndependent L (fun χ : orbit => vec χ.1) := by
        rw [Fintype.linearIndependent_iff]
        intro c hsum χ
        let c' : (A →* Lˣ) → L := fun ψ => if h : ψ ∈ orbit then c ⟨ψ, h⟩ else 0
        have hsum' : ∑ ψ ∈ orbit, c' ψ • vec ψ = 0 := by
          rw [← Finset.sum_attach]
          simpa [c'] using hsum
        have hc0 := linearIndependent_eigenvectors (ρ.comp A.subtype) orbit vec
          (fun ψ hψ => by simp only [vec, hψ, ↓reduceDIte]; exact (Classical.choose_spec (hpick ψ hψ)).1)
          (fun ψ hψ a => by simp only [vec, hψ, ↓reduceDIte]; exact (Classical.choose_spec (hpick ψ hψ)).2 a)
          c' hsum' χ.1 χ.2
        simpa [c', χ.2] using hc0
      have hle_dim : orbit.card ≤ n := by
        rw [← hdim]
        have h := hli.fintype_card_le_finrank
        simpa [Fintype.card_coe] using h
      omega

/-! ### Closure Properties of `NoSection S` for Simple `S` (Universe-Polymorphic Helpers) -/

private lemma noSection_of_injective {S G₁ G₂ : Type*} [Group S] [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (hf : Function.Injective f) (hG₂ : NoSection S G₂) :
    NoSection S G₁ := by
  rintro ⟨K, φ, hφ⟩
  apply hG₂
  let g : K →* G₂ := f.comp K.subtype
  have hg_inj : Function.Injective g := hf.comp Subtype.val_injective
  let e : K ≃* g.range := MulEquiv.ofBijective g.rangeRestrict
    ⟨fun x y h => hg_inj (congrArg Subtype.val h), g.rangeRestrict_surjective⟩
  exact ⟨g.range, φ.comp e.symm.toMonoidHom, hφ.comp e.symm.surjective⟩

private lemma noSection_subgroup {S G : Type*} [Group S] [Group G]
    (hG : NoSection S G) (H : Subgroup G) : NoSection S H :=
  noSection_of_injective H.subtype Subtype.val_injective hG

private lemma noSection_quotient {S G : Type*} [Group S] [Group G]
    (hG : NoSection S G) (N : Subgroup G) [N.Normal] : NoSection S (G ⧸ N) := by
  rintro ⟨K, φ, hφ⟩
  apply hG
  let K' : Subgroup G := K.comap (QuotientGroup.mk' N)
  let proj : K' →* K :=
    { toFun := fun x => ⟨QuotientGroup.mk x.1, x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hproj_surj : Function.Surjective proj := by
    rintro ⟨q, hq⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨⟨g, hq⟩, rfl⟩
  exact ⟨K', φ.comp proj, hφ.comp hproj_surj⟩

private lemma noSection_extension {S G : Type*} [Group S] [IsSimpleGroup S] [Group G]
    (N : Subgroup G) [N.Normal] (hNoN : NoSection S N) (hNoQ : NoSection S (G ⧸ N)) :
    NoSection S G := by
  rintro ⟨H, φ, hφ⟩
  let NH : Subgroup H := N.subgroupOf H
  have hNH_norm : NH.Normal := inferInstance
  let M : Subgroup S := NH.map φ
  have hM_norm : M.Normal := hNH_norm.map φ hφ
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal M with hbot | htop
  · apply hNoQ
    let K : Subgroup (G ⧸ N) := H.map (QuotientGroup.mk' N)
    have hker : ∀ h₁ h₂ : H, QuotientGroup.mk (s := N) h₁.1 = QuotientGroup.mk h₂.1 →
        φ h₁ = φ h₂ := by
      intro h₁ h₂ heq
      have hmem : h₁.1⁻¹ * h₂.1 ∈ N := QuotientGroup.eq.mp heq
      have hmemNH : h₁⁻¹ * h₂ ∈ NH := hmem
      have hmemM : φ (h₁⁻¹ * h₂) ∈ M := ⟨h₁⁻¹ * h₂, hmemNH, rfl⟩
      rw [hbot, Subgroup.mem_bot, map_mul, map_inv, inv_mul_eq_one] at hmemM
      exact hmemM
    have hex_ψ : ∀ q : K, ∃ s : S, ∀ h : H, QuotientGroup.mk (s := N) h.1 = q.1 → φ h = s := by
      rintro ⟨q, h, hh, rfl⟩
      exact ⟨φ ⟨h, hh⟩, fun h' hh' => hker h' ⟨h, hh⟩ hh'⟩
    choose ψFun hψFun using hex_ψ
    let ψ : K →* S :=
      { toFun := ψFun
        map_one' := by
          have := hψFun 1 1 rfl
          rw [map_one] at this; exact this.symm
        map_mul' := fun q₁ q₂ => by
          rcases q₁.2 with ⟨h₁, hh₁, hq₁⟩
          rcases q₂.2 with ⟨h₂, hh₂, hq₂⟩
          have h1 := hψFun q₁ ⟨h₁, hh₁⟩ hq₁
          have h2 := hψFun q₂ ⟨h₂, hh₂⟩ hq₂
          have h12 := hψFun (q₁ * q₂) ⟨h₁ * h₂, H.mul_mem hh₁ hh₂⟩ (by
            have hm : QuotientGroup.mk (s := N) (h₁ * h₂) =
                QuotientGroup.mk h₁ * QuotientGroup.mk h₂ :=
              map_mul (QuotientGroup.mk' N) h₁ h₂
            rw [hm]
            exact congrArg₂ (· * ·) hq₁ hq₂)
          rw [← h12, ← h1, ← h2]
          exact map_mul φ ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ }
    refine ⟨K, ψ, ?_⟩
    intro s
    obtain ⟨h, rfl⟩ := hφ s
    refine ⟨⟨QuotientGroup.mk h.1, ⟨h.1, h.2, rfl⟩⟩, ?_⟩
    exact (hψFun _ h rfl).symm
  · apply hNoN
    let K : Subgroup N := H.subgroupOf N
    let incl : K →* H :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    refine ⟨K, φ.comp incl, ?_⟩
    intro s
    have hs : s ∈ M := by rw [htop]; trivial
    rcases hs with ⟨h, hhN, rfl⟩
    exact ⟨⟨⟨h.1, hhN⟩, h.2⟩, rfl⟩

private lemma noSection_prod {S A B : Type*} [Group S] [IsSimpleGroup S] [Group A] [Group B]
    (hA : NoSection S A) (hB : NoSection S B) : NoSection S (A × B) := by
  let N : Subgroup (A × B) := Subgroup.prod ⊤ ⊥
  have hN_norm : N.Normal := by
    constructor
    rintro ⟨a, b⟩ ⟨_, hb⟩ ⟨g₁, g₂⟩
    have hb1 : b = 1 := hb
    subst hb1
    exact ⟨trivial, by change g₂ * 1 * g₂⁻¹ = 1; group⟩
  have hNoN : NoSection S N := by
    let fstN : N →* A := (MonoidHom.fst A B).comp N.subtype
    have hfst_inj : Function.Injective fstN := by
      rintro ⟨⟨a₁, b₁⟩, _, hb₁⟩ ⟨⟨a₂, b₂⟩, _, hb₂⟩ heq
      have h1 : b₁ = 1 := hb₁
      have h2 : b₂ = 1 := hb₂
      subst h1; subst h2
      exact Subtype.ext (Prod.ext heq rfl)
    exact noSection_of_injective fstN hfst_inj hA
  have hNoQ : NoSection S ((A × B) ⧸ N) := by
    let sndQ : ((A × B) ⧸ N) →* B := QuotientGroup.lift N (MonoidHom.snd A B) (by
      rintro ⟨a, b⟩ ⟨_, hb⟩
      exact hb)
    have hsnd_inj : Function.Injective sndQ := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro q hq
      obtain ⟨⟨a, b⟩, rfl⟩ := QuotientGroup.mk_surjective q
      rw [MonoidHom.mem_ker] at hq
      change b = 1 at hq
      subst hq
      rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
      exact ⟨trivial, rfl⟩
    exact noSection_of_injective sndQ hsnd_inj hB
  exact noSection_extension N hNoN hNoQ

private lemma noSection_subsingleton {S G : Type*} [Group S] [IsSimpleGroup S]
    [Group G] [Subsingleton G] : NoSection S G := by
  rintro ⟨H, φ, hφ⟩
  obtain ⟨s, hs⟩ := exists_ne (1 : S)
  obtain ⟨h, rfl⟩ := hφ s
  have hh : h = 1 := Subsingleton.elim h 1
  rw [hh, map_one] at hs
  exact hs rfl

private lemma noSection_pi_fin {S : Type*} [Group S] [IsSimpleGroup S] :
    ∀ (m : ℕ) (F : Fin m → Type*) [∀ i, Group (F i)],
      (∀ i, NoSection S (F i)) → NoSection S (∀ i, F i) := by
  intro m
  induction m with
  | zero => intro F _ _; exact noSection_subsingleton
  | succ m ih =>
    intro F _ hF
    have h2 := noSection_prod (hF 0) (ih (fun i => F i.succ) (fun i => hF i.succ))
    let iso : (∀ i : Fin (m + 1), F i) →* (F 0 × ∀ i : Fin m, F i.succ) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hiso_inj : Function.Injective iso := by
      intro f g hfg
      funext i
      refine Fin.cases (congrArg Prod.fst hfg) (fun j => congrFun (congrArg Prod.snd hfg) j) i
    exact noSection_of_injective iso hiso_inj h2

private lemma noSection_pi {S ι : Type*} [Group S] [IsSimpleGroup S] [Finite ι]
    (G : ι → Type*) [∀ i, Group (G i)] (hG : ∀ i, NoSection S (G i)) :
    NoSection S (∀ i, G i) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hF := noSection_pi_fin n (fun i => G (e.symm i)) (fun i => hG (e.symm i))
  let iso : (∀ i, G i) →* (∀ j : Fin n, G (e.symm j)) :=
    { toFun := fun f j => f (e.symm j)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hiso_inj : Function.Injective iso := by
    intro f g hfg
    funext i
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    exact congrFun hfg j
  exact noSection_of_injective iso hiso_inj hF

/-- Section 7.1: disjoint `a`-cycles embed `(ℤ/aℤ)^{d+1}` into `A_N`, `GL_d(k)` cannot contain
an elementary abelian `ℓ`-group of rank `d + 1` in char `≠ ℓ` nor have `A_N` as a section for
`N ≥ max(a, b)(d + 1)` with distinct odd primes `a, b > d`, and `NoSection S` for simple `S` is
closed under subgroups, quotients, extensions, and finite direct products. -/
theorem thm_7_1_an_section_exclusion_gld :
    (∀ (a d N : ℕ), Nat.Prime a → a ≠ 2 → a * (d + 1) ≤ N →
      ∃ φ : (Fin (d + 1) → Multiplicative (ZMod a)) →* alternatingGroup (Fin N),
        Function.Injective φ) ∧
    (∀ {K : Type*} [Field K] (ℓ d : ℕ), Nat.Prime ℓ → ringChar K ≠ ℓ →
      ¬ ∃ φ : (Fin (d + 1) → Multiplicative (ZMod ℓ)) →* Matrix.GeneralLinearGroup (Fin d) K,
        Function.Injective φ) ∧
    (∀ (d a b N : ℕ), Nat.Prime a → Nat.Prime b → a ≠ 2 → b ≠ 2 → a ≠ b →
      d < a → d < b → max a b * (d + 1) ≤ N →
      ∀ {k : Type*} [Field k] [Fintype k] [DecidableEq k],
        NoSection (alternatingGroup (Fin N)) (Matrix.GeneralLinearGroup (Fin d) k)) ∧
    (∀ {S : Type*} [Group S] [IsSimpleGroup S],
      (∀ {G : Type*} [Group G], NoSection S G → ∀ H : Subgroup G, NoSection S H) ∧
      (∀ {G : Type*} [Group G], NoSection S G →
        ∀ (N : Subgroup G) [N.Normal], NoSection S (G ⧸ N)) ∧
      (∀ {G : Type*} [Group G] (N : Subgroup G) [N.Normal],
        NoSection S N → NoSection S (G ⧸ N) → NoSection S G) ∧
      (∀ {ι : Type*} [Finite ι] (G : ι → Type*) [∀ i, Group (G i)],
        (∀ i, NoSection S (G i)) → NoSection S (∀ i, G i))) := by
  refine ⟨embed_elem_abelian_alternating, ?_, ?_, ?_⟩
  · intro K _ ℓ d hℓ hchar ⟨φ, hφ_inj⟩
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    let L := AlgebraicClosure K
    have hcharL : (ℓ : L) ≠ 0 := by
      intro h0
      have h0K : (ℓ : K) = 0 := (algebraMap K L).injective (by simpa using h0)
      have hdvd : ringChar K ∣ ℓ := (CharP.cast_eq_zero_iff K (ringChar K) ℓ).mp h0K
      rcases hℓ.eq_one_or_self_of_dvd _ hdvd with h1 | heq
      · exact (CharP.ringChar_ne_one (R := K)) h1
      · exact hchar heq
    let mapGL : Matrix.GeneralLinearGroup (Fin d) K →* ((Fin d → L) ≃ₗ[L] (Fin d → L)) :=
      { toFun := fun g =>
          let M : Matrix (Fin d) (Fin d) L := (g : Matrix (Fin d) (Fin d) K).map (algebraMap K L)
          let Mi : Matrix (Fin d) (Fin d) L := g.inv.map (algebraMap K L)
          LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' Mi)
            (by
              rw [← Matrix.toLin'_mul, ← Matrix.map_mul, g.val_inv, Matrix.map_one (algebraMap K L)
                (map_zero _) (map_one _), Matrix.toLin'_one])
            (by
              rw [← Matrix.toLin'_mul, ← Matrix.map_mul, g.inv_val, Matrix.map_one (algebraMap K L)
                (map_zero _) (map_one _), Matrix.toLin'_one])
        map_one' := by
          apply LinearEquiv.ext; intro v
          change Matrix.mulVec ((1 : Matrix (Fin d) (Fin d) K).map (algebraMap K L)) v = v
          rw [Matrix.map_one (algebraMap K L) (map_zero _) (map_one _), Matrix.one_mulVec]
        map_mul' := fun g₁ g₂ => by
          apply LinearEquiv.ext; intro v
          change Matrix.mulVec (((g₁ * g₂ : Matrix.GeneralLinearGroup (Fin d) K) :
            Matrix (Fin d) (Fin d) K).map (algebraMap K L)) v =
            Matrix.mulVec ((g₁ : Matrix (Fin d) (Fin d) K).map (algebraMap K L))
              (Matrix.mulVec ((g₂ : Matrix (Fin d) (Fin d) K).map (algebraMap K L)) v)
          rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.map_mul, Matrix.mulVec_mulVec] }
    have hmapGL_inj : Function.Injective mapGL := by
      intro g₁ g₂ h12
      apply Units.ext
      ext i j
      apply (algebraMap K L).injective
      have hv := congrArg (fun f : (Fin d → L) ≃ₗ[L] (Fin d → L) =>
        f (Pi.single j 1) i) h12
      simpa [mapGL, Matrix.mulVec_single] using hv
    let ρ := mapGL.comp φ
    have hρ_inj : Function.Injective ρ := hmapGL_inj.comp hφ_inj
    have hexp : ∀ g : Fin (d + 1) → Multiplicative (ZMod ℓ), g ^ ℓ = 1 := by
      intro g; funext i
      apply Multiplicative.toAdd.injective
      simp [nsmul_eq_mul]
    have hbound := card_range_le_pow_of_comm_exp_prime hℓ hcharL hexp d ρ
      (Module.finrank_fin_fun L)
    have hcard_range : Nat.card ρ.range = ℓ ^ (d + 1) := by
      have e : (Fin (d + 1) → Multiplicative (ZMod ℓ)) ≃ ρ.range :=
        Equiv.ofBijective ρ.rangeRestrict ⟨fun x y h => hρ_inj (congrArg Subtype.val h),
          ρ.rangeRestrict_surjective⟩
      rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
      have hcz : Fintype.card (Multiplicative (ZMod ℓ)) = ℓ := by
        rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
      rw [hcz]
    rw [hcard_range] at hbound
    have hlt : ℓ ^ d < ℓ ^ (d + 1) := Nat.pow_lt_pow_right hℓ.one_lt (Nat.lt_succ_self d)
    omega
  · intro d a b N ha hb ha2 hb2 hab hda hdb hN k _ _ _
    classical
    have hpick_ℓ : ∃ ℓ : ℕ, Nat.Prime ℓ ∧ ℓ ≠ 2 ∧ d < ℓ ∧ ℓ * (d + 1) ≤ N ∧ ringChar k ≠ ℓ := by
      by_cases hca : ringChar k = a
      · exact ⟨b, hb, hb2, hdb, (Nat.mul_le_mul_right _ (le_max_right a b)).trans hN, by omega⟩
      · exact ⟨a, ha, ha2, hda, (Nat.mul_le_mul_right _ (le_max_left a b)).trans hN, hca⟩
    obtain ⟨ℓ, hℓ, hℓ2, hdℓ, hNℓ, hchar⟩ := hpick_ℓ
    have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    rintro ⟨H, f, hf_surj⟩
    obtain ⟨ι, hι_inj⟩ := embed_elem_abelian_alternating ℓ d N hℓ hℓ2 hNℓ
    let E := Fin (d + 1) → Multiplicative (ZMod ℓ)
    let H₀ : Subgroup H := ι.range.comap f
    let eι : E ≃* ι.range := MulEquiv.ofBijective ι.rangeRestrict
      ⟨fun x y h => hι_inj (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
    let f₀ : H₀ →* E := eι.symm.toMonoidHom.comp
      { toFun := fun x => ⟨f x.1, x.2⟩
        map_one' := by apply Subtype.ext; exact map_one f
        map_mul' := fun x y => by apply Subtype.ext; exact map_mul f x.1 y.1 }
    have hf₀_surj : Function.Surjective f₀ := by
      intro y
      obtain ⟨h, hh⟩ := hf_surj (ι y)
      have hh0 : h ∈ H₀ := ⟨y, hh.symm⟩
      refine ⟨⟨h, hh0⟩, ?_⟩
      apply eι.injective
      apply Subtype.ext
      change (eι (f₀ ⟨h, hh0⟩) : alternatingGroup (Fin N)) = ι y
      have hcomp : eι (f₀ ⟨h, hh0⟩) = ⟨f h, hh0⟩ := eι.apply_symm_apply ⟨f h, hh0⟩
      rw [hcomp]
      exact hh
    have : Finite H₀ := Subtype.finite
    let : Fintype H₀ := Fintype.ofFinite H₀
    obtain ⟨P⟩ := Sylow.nonempty (p := ℓ) (G := H₀)
    have hP_surj : Function.Surjective (f₀.comp P.toSubgroup.subtype) := by
      let Q : Subgroup E := P.toSubgroup.map f₀
      have hQ_top : Q = ⊤ := by
        have hnotdvd : ¬ (ℓ ∣ P.toSubgroup.index) := by
          have hcard := P.card_eq_multiplicity
          have hmul := Subgroup.card_mul_index P.toSubgroup
          have hne : Nat.card H₀ ≠ 0 := by
            rw [Nat.card_eq_fintype_card]; exact Fintype.card_ne_zero
          intro hdvd
          have hpow : ℓ ^ ((Nat.card H₀).factorization ℓ + 1) ∣ Nat.card H₀ := by
            rw [pow_succ, ← hcard, ← hmul]
            exact mul_dvd_mul_left _ hdvd
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization hℓ hne).mp hpow
          omega
        have hidx_dvd_P : Q.index ∣ P.toSubgroup.index := by
          have hle : P.toSubgroup ≤ Q.comap f₀ := fun x hx => ⟨x, hx, rfl⟩
          have h1 := Subgroup.index_dvd_of_le hle
          rwa [Subgroup.index_comap_of_surjective Q hf₀_surj] at h1
        have hidx_dvd_E : Q.index ∣ ℓ ^ (d + 1) := by
          have hd := Subgroup.index_dvd_card Q
          have hcardE : Nat.card E = ℓ ^ (d + 1) := by
            rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
            have hcz : Fintype.card (Multiplicative (ZMod ℓ)) = ℓ := by
              rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
            rw [hcz]
          rwa [hcardE] at hd
        obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hℓ).mp hidx_dvd_E
        have hm0 : m = 0 := by
          by_contra hm_ne
          have hℓdvd : ℓ ∣ Q.index := by
            rw [hm]; exact dvd_pow_self ℓ hm_ne
          exact hnotdvd (hℓdvd.trans hidx_dvd_P)
        rw [hm0, pow_zero] at hm
        exact Subgroup.index_eq_one.mp hm
      intro y
      have hy : y ∈ Q := by rw [hQ_top]; trivial
      rcases hy with ⟨x, hxP, hxy⟩
      exact ⟨⟨x, hxP⟩, hxy⟩
    let L := AlgebraicClosure k
    have hcharL : (ℓ : L) ≠ 0 := by
      intro h0
      have h0k : (ℓ : k) = 0 := (algebraMap k L).injective (by simpa using h0)
      have hdvd : ringChar k ∣ ℓ := (CharP.cast_eq_zero_iff k (ringChar k) ℓ).mp h0k
      rcases hℓ.eq_one_or_self_of_dvd _ hdvd with h1 | heq
      · exact (CharP.ringChar_ne_one (R := k)) h1
      · exact hchar heq
    let mapGL : Matrix.GeneralLinearGroup (Fin d) k →* ((Fin d → L) ≃ₗ[L] (Fin d → L)) :=
      { toFun := fun g =>
          let M : Matrix (Fin d) (Fin d) L := (g : Matrix (Fin d) (Fin d) k).map (algebraMap k L)
          let Mi : Matrix (Fin d) (Fin d) L := g.inv.map (algebraMap k L)
          LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' Mi)
            (by
              rw [← Matrix.toLin'_mul, ← Matrix.map_mul, g.val_inv, Matrix.map_one (algebraMap k L)
                (map_zero _) (map_one _), Matrix.toLin'_one])
            (by
              rw [← Matrix.toLin'_mul, ← Matrix.map_mul, g.inv_val, Matrix.map_one (algebraMap k L)
                (map_zero _) (map_one _), Matrix.toLin'_one])
        map_one' := by
          apply LinearEquiv.ext; intro v
          change Matrix.mulVec ((1 : Matrix (Fin d) (Fin d) k).map (algebraMap k L)) v = v
          rw [Matrix.map_one (algebraMap k L) (map_zero _) (map_one _), Matrix.one_mulVec]
        map_mul' := fun g₁ g₂ => by
          apply LinearEquiv.ext; intro v
          change Matrix.mulVec (((g₁ * g₂ : Matrix.GeneralLinearGroup (Fin d) k) :
            Matrix (Fin d) (Fin d) k).map (algebraMap k L)) v =
            Matrix.mulVec ((g₁ : Matrix (Fin d) (Fin d) k).map (algebraMap k L))
              (Matrix.mulVec ((g₂ : Matrix (Fin d) (Fin d) k).map (algebraMap k L)) v)
          rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.map_mul, Matrix.mulVec_mulVec] }
    have hmapGL_inj : Function.Injective mapGL := by
      intro g₁ g₂ h12
      apply Units.ext; ext i j
      apply (algebraMap k L).injective
      have hv := congrArg (fun fn : (Fin d → L) ≃ₗ[L] (Fin d → L) =>
        fn (Pi.single j 1) i) h12
      simpa [mapGL, Matrix.mulVec_single] using hv
    let incP : P.toSubgroup →* Matrix.GeneralLinearGroup (Fin d) k :=
      H.subtype.comp (H₀.subtype.comp P.toSubgroup.subtype)
    have hincP_inj : Function.Injective incP :=
      Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective)
    let ρP : P.toSubgroup →* ((Fin d → L) ≃ₗ[L] (Fin d → L)) := mapGL.comp incP
    have hρP_inj : Function.Injective ρP := hmapGL_inj.comp hincP_inj
    have : Finite P.toSubgroup := Subtype.finite
    let : Fintype P.toSubgroup := Fintype.ofFinite P.toSubgroup
    have hP_comm : ∀ x y : P.toSubgroup, x * y = y * x :=
      pgroup_comm_of_finrank_lt hℓ hcharL d hdℓ P.isPGroup' ρP hρP_inj (Module.finrank_fin_fun L)
    let : CommGroup P.toSubgroup :=
      { (inferInstance : Group P.toSubgroup) with mul_comm := hP_comm }
    let powL : P.toSubgroup →* P.toSubgroup := powMonoidHom ℓ
    let P_tors : Subgroup P.toSubgroup := powL.ker
    let fP : P.toSubgroup →* E := f₀.comp P.toSubgroup.subtype
    have hrange_le_ker : powL.range ≤ fP.ker := by
      rintro _ ⟨x, rfl⟩
      rw [MonoidHom.mem_ker]
      change fP (x ^ ℓ) = 1
      rw [map_pow]
      funext i
      change (fP x i) ^ ℓ = 1
      apply Multiplicative.toAdd.injective
      simp [nsmul_eq_mul]
    have hE_le_tors : ℓ ^ (d + 1) ≤ Nat.card P_tors := by
      have hcardE : Nat.card E = ℓ ^ (d + 1) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
        have hcz : Fintype.card (Multiplicative (ZMod ℓ)) = ℓ := by
          rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
        rw [hcz]
      have hE_eq_idx : Nat.card E = fP.ker.index := by
        have e := QuotientGroup.quotientKerEquivOfSurjective fP hP_surj
        rw [← Nat.card_congr e.toEquiv]
        exact (Subgroup.index_eq_card fP.ker).symm
      have hidx_le : fP.ker.index ≤ powL.range.index :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
          (Subgroup.index_dvd_of_le hrange_le_ker)
      have hpow_idx : powL.range.index = Nat.card P_tors := by
        have h1 : Nat.card powL.range * powL.range.index = Nat.card P.toSubgroup :=
          Subgroup.card_mul_index powL.range
        have h2 : Nat.card P_tors * Nat.card powL.range = Nat.card P.toSubgroup := by
          have hm := Subgroup.card_mul_index P_tors
          have hr : Nat.card powL.range = P_tors.index := by
            have e := QuotientGroup.quotientKerEquivRange powL
            rw [← Nat.card_congr e.toEquiv]
            exact (Subgroup.index_eq_card P_tors).symm
          rwa [← hr] at hm
        have hpos : 0 < Nat.card powL.range := Nat.card_pos
        nlinarith
      omega
    have : Finite P_tors := Subtype.finite
    let : Fintype P_tors := Fintype.ofFinite P_tors
    let ρT := ρP.comp P_tors.subtype
    have hρT_inj : Function.Injective ρT := hρP_inj.comp Subtype.val_injective
    have hbound := card_range_le_pow_of_comm_exp_prime hℓ hcharL
      (fun x : P_tors => Subtype.ext x.2) d ρT (Module.finrank_fin_fun L)
    have hcardT : Nat.card ρT.range = Nat.card P_tors := by
      have e : P_tors ≃ ρT.range := Equiv.ofBijective ρT.rangeRestrict
        ⟨fun x y h => hρT_inj (congrArg Subtype.val h), ρT.rangeRestrict_surjective⟩
      exact (Nat.card_congr e).symm
    rw [hcardT] at hbound
    have hlt : ℓ ^ d < ℓ ^ (d + 1) := Nat.pow_lt_pow_right hℓ.one_lt (Nat.lt_succ_self d)
    omega
  · intro S _ _
    exact ⟨fun hG H => noSection_subgroup hG H,
      fun hG N _ => noSection_quotient hG N,
      fun N _ hNoN hNoQ => noSection_extension N hNoN hNoQ,
      fun G _ hG => noSection_pi G hG⟩

/-! ### Shared Helpers for Semidirect Products, Orbit Averages, and Subnormality (P2 §§2.1–2.3) -/

private lemma sdp_conj_inl {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    (g : G) (n : N) :
    (SemidirectProduct.inr g : N ⋊[φ] G) * SemidirectProduct.inl n *
      (SemidirectProduct.inr g)⁻¹ = SemidirectProduct.inl (φ g n) := by
  apply SemidirectProduct.ext
  · simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left]
  · simp

private lemma sdp_comm_inr_inl {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    (g : G) (n : N) :
    (SemidirectProduct.inr g : N ⋊[φ] G) * SemidirectProduct.inl n *
      (SemidirectProduct.inr g)⁻¹ * (SemidirectProduct.inl n)⁻¹ =
      SemidirectProduct.inl (φ g n * n⁻¹) := by
  rw [sdp_conj_inl, ← map_inv, ← map_mul]

private lemma finRotate_val {m : ℕ} (hm : 0 < m) (k : Fin m) :
    ((finRotate m k : Fin m) : ℕ) = if (k : ℕ) + 1 = m then 0 else (k : ℕ) + 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [finRotate_apply]
  have hval1 : ((k + 1 : Fin m) : ℕ) = ((k : ℕ) + 1) % m := by
    by_cases hm1 : m = 1
    · subst hm1; omega
    · rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]
  rw [hval1]
  by_cases hlast : (k : ℕ) + 1 = m
  · simp [hlast]
  · have hlt : (k : ℕ) + 1 < m := by omega
    simp [hlast, Nat.mod_eq_of_lt hlt]

/-- Orbit difference operator `(T_σ f)(y) = f(σ⁻¹ y) - f(y)` on `α → ZMod p`. -/
private def orbitDiff {α : Type*} {p : ℕ} (σ : Equiv.Perm α) (f : α → ZMod p) : α → ZMod p :=
  fun y => f (σ⁻¹ y) - f y

/-- Orbit average operator `(P_σ f)(y) = m⁻¹ ∑_{k < m} f(σ^k y)` on `α → ZMod p`. -/
private def orbitAvg {α : Type*} {p : ℕ} (σ : Equiv.Perm α) (m : ℕ) (f : α → ZMod p) :
    α → ZMod p :=
  fun y => (m : ZMod p)⁻¹ * ∑ k : Fin m, f ((σ ^ (k : ℕ)) y)

private lemma orbitDiff_sub {α : Type*} {p : ℕ} (σ : Equiv.Perm α) (f g : α → ZMod p) :
    orbitDiff σ (f - g) = orbitDiff σ f - orbitDiff σ g := by
  funext y; simp [orbitDiff]; ring

private lemma orbitAvg_sub {α : Type*} {p : ℕ} (σ : Equiv.Perm α) (m : ℕ) (f g : α → ZMod p) :
    orbitAvg σ m (f - g) = orbitAvg σ m f - orbitAvg σ m g := by
  funext y
  simp [orbitAvg, Finset.sum_sub_distrib, mul_sub]

private lemma orbitAvg_orbitDiff {α : Type*} {p m : ℕ} (σ : Equiv.Perm α) (hm : 0 < m)
    (hord : σ ^ m = 1) (f : α → ZMod p) :
    orbitAvg σ m (orbitDiff σ f) = 0 := by
  funext y
  change (m : ZMod p)⁻¹ * ∑ k : Fin m, (f (σ⁻¹ ((σ ^ (k : ℕ)) y)) - f ((σ ^ (k : ℕ)) y)) = 0
  rw [Finset.sum_sub_distrib]
  have hshift : ∑ k : Fin m, f (σ⁻¹ ((σ ^ (k : ℕ)) y)) = ∑ k : Fin m, f ((σ ^ (k : ℕ)) y) := by
    rw [← Equiv.sum_comp (finRotate m)]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [finRotate_val hm k]
    by_cases hlast : (k : ℕ) + 1 = m
    · simp only [hlast, ↓reduceIte, pow_zero, Equiv.Perm.coe_one, id_eq]
      have h1 : σ⁻¹ = σ ^ (k : ℕ) := by
        have hmul : σ * σ ^ (k : ℕ) = 1 := by rw [← pow_succ', hlast, hord]
        exact inv_eq_of_mul_eq_one_right hmul
      rw [h1]
    · simp only [hlast, ↓reduceIte]
      rw [← Equiv.Perm.mul_apply, pow_succ', ← mul_assoc, inv_mul_cancel, one_mul]
  rw [hshift, sub_self, mul_zero]

private lemma orbitAvg_eq_self_of_orbitDiff_eq_zero {α : Type*} {p m : ℕ} [Fact (Nat.Prime p)]
    (σ : Equiv.Perm α) (hm_ne : (m : ZMod p) ≠ 0) (f : α → ZMod p)
    (hdiff : orbitDiff σ f = 0) :
    orbitAvg σ m f = f := by
  have hinv : ∀ y : α, f (σ⁻¹ y) = f y := fun y => sub_eq_zero.mp (congrFun hdiff y)
  have hfwd : ∀ y : α, f (σ y) = f y := fun y => by simpa using (hinv (σ y)).symm
  have hpow : ∀ (k : ℕ) (y : α), f ((σ ^ k) y) = f y := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ', Equiv.Perm.mul_apply, hfwd, ih]
  funext y
  change (m : ZMod p)⁻¹ * ∑ k : Fin m, f ((σ ^ (k : ℕ)) y) = f y
  have hsum : ∑ k : Fin m, f ((σ ^ (k : ℕ)) y) = (m : ZMod p) * f y := by
    rw [Finset.sum_congr rfl (fun k _ => hpow k.1 y), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]

private lemma orbitDiff_orbitAvg {α : Type*} {p m : ℕ} (σ : Equiv.Perm α) (hm : 0 < m)
    (hord : σ ^ m = 1) (f : α → ZMod p) :
    orbitDiff σ (orbitAvg σ m f) = 0 := by
  funext y
  change (m : ZMod p)⁻¹ * ∑ k : Fin m, f ((σ ^ (k : ℕ)) (σ⁻¹ y)) -
    (m : ZMod p)⁻¹ * ∑ k : Fin m, f ((σ ^ (k : ℕ)) y) = 0
  have hshift : ∑ k : Fin m, f ((σ ^ (k : ℕ)) (σ⁻¹ y)) = ∑ k : Fin m, f ((σ ^ (k : ℕ)) y) := by
    rw [← Equiv.sum_comp (finRotate m)]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [finRotate_val hm k]
    by_cases hlast : (k : ℕ) + 1 = m
    · simp only [hlast, ↓reduceIte, pow_zero, Equiv.Perm.coe_one, id_eq]
      have h1 : σ⁻¹ = σ ^ (k : ℕ) := by
        have hmul : σ * σ ^ (k : ℕ) = 1 := by rw [← pow_succ', hlast, hord]
        exact inv_eq_of_mul_eq_one_right hmul
      rw [h1]
    · simp only [hlast, ↓reduceIte]
      rw [← Equiv.Perm.mul_apply, pow_succ, mul_assoc, mul_inv_cancel, mul_one]
  rw [hshift, sub_self]

private lemma orbitDiff_iter_eq_zero_of_avg_zero {α : Type*} {p m : ℕ} [Fact (Nat.Prime p)]
    (σ : Equiv.Perm α) (hm : 0 < m) (hord : σ ^ m = 1) (hm_ne : (m : ZMod p) ≠ 0) :
    ∀ (r : ℕ) (f : α → ZMod p),
      orbitAvg σ m f = 0 → (orbitDiff σ)^[r] f = 0 → f = 0 := by
  intro r
  induction r with
  | zero => intro f _ h0; exact h0
  | succ r ih =>
    intro f havg hiter
    rw [Function.iterate_succ_apply] at hiter
    have hT0 : orbitDiff σ f = 0 := ih (orbitDiff σ f) (orbitAvg_orbitDiff σ hm hord f) hiter
    have heq := orbitAvg_eq_self_of_orbitDiff_eq_zero σ hm_ne f hT0
    rw [← heq, havg]

private lemma orbitDiff_iter_surj_on_ker_avg {α : Type*} [Finite α] {p m : ℕ} [Fact (Nat.Prime p)]
    (σ : Equiv.Perm α) (hm : 0 < m) (hord : σ ^ m = 1) (hm_ne : (m : ZMod p) ≠ 0) :
    ∀ (r : ℕ) (f : α → ZMod p), orbitAvg σ m f = 0 →
      ∃ h : α → ZMod p, orbitAvg σ m h = 0 ∧ (orbitDiff σ)^[r] h = f := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  let K := { f : α → ZMod p // orbitAvg σ m f = 0 }
  have : Finite K := Subtype.finite
  let step : K → K := fun f => ⟨orbitDiff σ f.1, orbitAvg_orbitDiff σ hm hord f.1⟩
  have hstep_inj : Function.Injective step := by
    intro f g hfg
    have hdiff0 : orbitDiff σ (f.1 - g.1) = 0 := by
      rw [orbitDiff_sub, sub_eq_zero]
      exact congrArg Subtype.val hfg
    have havg0 : orbitAvg σ m (f.1 - g.1) = 0 := by
      rw [orbitAvg_sub, f.2, g.2, sub_self]
    have hfg0 : f.1 - g.1 = 0 := by
      have := orbitAvg_eq_self_of_orbitDiff_eq_zero σ hm_ne (f.1 - g.1) hdiff0
      rw [← this, havg0]
    exact Subtype.ext (sub_eq_zero.mp hfg0)
  have hstep_surj : Function.Surjective step := Finite.injective_iff_surjective.mp hstep_inj
  intro r
  induction r with
  | zero => intro f hf; exact ⟨f, hf, rfl⟩
  | succ r ih =>
    intro f hf
    obtain ⟨⟨g, hg⟩, hstep_g⟩ := hstep_surj ⟨f, hf⟩
    obtain ⟨h, hh_avg, hh_iter⟩ := ih g hg
    refine ⟨h, hh_avg, ?_⟩
    rw [Function.iterate_succ_apply', hh_iter]
    exact congrArg Subtype.val hstep_g

private lemma subnormal_iter_comm_mem {G : Type*} [Group G] {H : Subgroup G}
    (hH : IsSubnormal H) :
    ∃ r : ℕ, ∀ g ∈ H, ∀ y : G, (fun z => g * z * g⁻¹ * z⁻¹)^[r] y ∈ H := by
  induction hH with
  | top => exact ⟨0, fun _ _ _ => trivial⟩
  | @step H K hle hK hN ih =>
    rcases ih with ⟨r, hr⟩
    refine ⟨r + 1, fun g hg y => ?_⟩
    rw [Function.iterate_succ_apply']
    have hzK : (fun z => g * z * g⁻¹ * z⁻¹)^[r] y ∈ K := hr g (hle hg) y
    let z : K := ⟨(fun z => g * z * g⁻¹ * z⁻¹)^[r] y, hzK⟩
    let gK : K := ⟨g, hle hg⟩
    have hgH : gK ∈ H.subgroupOf K := hg
    have hconj : z * gK⁻¹ * z⁻¹ ∈ H.subgroupOf K :=
      hN.conj_mem gK⁻¹ ((H.subgroupOf K).inv_mem hgH) z
    have hprod : gK * (z * gK⁻¹ * z⁻¹) ∈ H.subgroupOf K :=
      (H.subgroupOf K).mul_mem hgH hconj
    have heq : (gK * (z * gK⁻¹ * z⁻¹) : K).1 = g * z.1 * g⁻¹ * z.1⁻¹ := by
      change g * (z.1 * g⁻¹ * z.1⁻¹) = g * z.1 * g⁻¹ * z.1⁻¹
      group
    change g * z.1 * g⁻¹ * z.1⁻¹ ∈ H
    rw [← heq]
    exact hprod

private lemma isSubnormal_inf {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    (h₁ : IsSubnormal H₁) (h₂ : IsSubnormal H₂) : IsSubnormal (H₁ ⊓ H₂) := by
  induction h₁ with
  | top => simpa using h₂
  | @step H K hle hK hN ih =>
    have hle' : H ⊓ H₂ ≤ K ⊓ H₂ := inf_le_inf_right H₂ hle
    refine IsSubnormal.step hle' ih ?_
    constructor
    rintro ⟨x, hxK, hx₂⟩ hxH ⟨y, hyK, hy₂⟩
    refine ⟨?_, H₂.mul_mem (H₂.mul_mem hy₂ hx₂) (H₂.inv_mem hy₂)⟩
    exact hN.conj_mem ⟨x, hxK⟩ hxH.1 ⟨y, hyK⟩

private lemma isSubnormal_conj {G : Type*} [Group G] {H : Subgroup G}
    (hH : IsSubnormal H) (t : G) : IsSubnormal (H.map (MulAut.conj t).toMonoidHom) := by
  induction hH with
  | top =>
    have htop : (⊤ : Subgroup G).map (MulAut.conj t).toMonoidHom = ⊤ :=
      Subgroup.map_top_of_surjective _ (MulAut.conj t).surjective
    rw [htop]
    exact IsSubnormal.top
  | @step H K hle hK hN ih =>
    refine IsSubnormal.step (Subgroup.map_mono hle) ih ?_
    constructor
    rintro ⟨x, hxK⟩ hxH ⟨y, hyK⟩
    rcases hxH with ⟨a, haH, rfl⟩
    rcases hyK with ⟨b, hbK, rfl⟩
    refine ⟨b * a * b⁻¹, ?_, ?_⟩
    · exact hN.conj_mem ⟨a, hle haH⟩ haH ⟨b, hbK⟩
    · change t * (b * a * b⁻¹) * t⁻¹ = (t * b * t⁻¹) * (t * a * t⁻¹) * (t * b * t⁻¹)⁻¹
      group

private lemma isSubnormal_subgroupOf {G : Type*} [Group G] {H : Subgroup G}
    (hH : IsSubnormal H) (L : Subgroup G) : IsSubnormal (H.subgroupOf L) := by
  induction hH with
  | top =>
    have htop : (⊤ : Subgroup G).subgroupOf L = ⊤ := by ext x; simp
    rw [htop]
    exact IsSubnormal.top
  | @step H K hle hK hN ih =>
    refine IsSubnormal.step (Subgroup.subgroupOf_mono L hle) ih ?_
    constructor
    rintro ⟨⟨x, hxL⟩, hxK⟩ hxH ⟨⟨y, hyL⟩, hyK⟩
    exact hN.conj_mem ⟨x, hxK⟩ hxH ⟨y, hyK⟩

private lemma isSubnormal_map_subtype {G : Type*} [Group G] {S : Subgroup G}
    (hS : IsSubnormal S) {M : Subgroup S} (hM : M.Normal) :
    IsSubnormal (M.map S.subtype) := by
  refine IsSubnormal.step (fun _ ⟨x, _, hx⟩ => hx ▸ x.2) hS ?_
  constructor
  rintro ⟨x, hxS⟩ ⟨⟨a, haS⟩, haM, hax⟩ ⟨y, hyS⟩
  have hxa : a = x := hax
  subst hxa
  refine ⟨⟨y * a * y⁻¹, S.mul_mem (S.mul_mem hyS haS) (S.inv_mem hyS)⟩, ?_, rfl⟩
  exact hM.conj_mem ⟨a, haS⟩ haM ⟨y, hyS⟩

private lemma exists_proper_normal_of_subnormal_ne_top {G : Type*} [Group G] {K : Subgroup G}
    (hK : IsSubnormal K) (hne : K ≠ ⊤) :
    ∃ M : Subgroup G, K ≤ M ∧ M ≠ ⊤ ∧ M.Normal := by
  induction hK with
  | top => exact (hne rfl).elim
  | @step H L hle hL hN ih =>
    by_cases hLtop : L = ⊤
    · subst hLtop
      refine ⟨H, le_refl H, hne, ?_⟩
      constructor
      intro a ha g
      exact hN.conj_mem ⟨a, trivial⟩ ha ⟨g, trivial⟩
    · obtain ⟨M, hLM, hMne, hMnorm⟩ := ih hLtop
      exact ⟨M, hle.trans hLM, hMne, hMnorm⟩

/-! ### Theorem #13: Solvability & Zero Subnormal Subgroups of `Δ ≤ W` in `WreathG W b c` (P2 §2.1) -/

private lemma isSolvable_semidirectProduct {N G : Type*} [Group N] [Group G]
    {φ : G →* MulAut N} [Group.IsSolvable N] [Group.IsSolvable G] :
    Group.IsSolvable (N ⋊[φ] G) := by
  have hker : (SemidirectProduct.rightHom (N := N) (G := G) (φ := φ)).ker ≤
      (SemidirectProduct.inl (N := N) (G := G) (φ := φ)).range := by
    rintro ⟨n, g⟩ hg
    rw [MonoidHom.mem_ker] at hg
    change g = 1 at hg
    subst hg
    exact ⟨n, rfl⟩
  exact Group.isSolvable_of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom hker

/-- P2 §2.1, Eq. (2.1): `WreathG W b c = (U ⋊ V) ⋊ W` is solvable whenever `W` is solvable,
and for prime `b > |W|` no nontrivial subgroup `D ≤ W` is subnormal in `WreathG W b c`. -/
theorem thm_8_1_wreath_no_subnormal_delta :
    ∀ {W : Type*} [Group W] [Fintype W] (b c : ℕ),
      (Group.IsSolvable W → Group.IsSolvable (WreathG W b c)) ∧
      (Nat.Prime b → Fintype.card W < b →
        ∀ D : Subgroup W,
          IsSubnormal (D.map (SemidirectProduct.inr : W →* WreathG W b c)) →
          D = ⊥) := by
  intro W _ _ b c
  constructor
  · intro _
    have : Group.IsSolvable (WreathU W b c) := inferInstance
    have : Group.IsSolvable (WreathV W b) := inferInstance
    have : Group.IsSolvable (WreathUV W b c) := isSolvable_semidirectProduct
    exact isSolvable_semidirectProduct
  · intro hb hcard D hsub
    classical
    have : Fact (Nat.Prime b) := ⟨hb⟩
    rw [eq_bot_iff]
    intro x hxD
    rw [Subgroup.mem_bot]
    by_contra hx1
    obtain ⟨r, hr⟩ := subnormal_iter_comm_mem hsub
    let gx : WreathG W b c := SemidirectProduct.inr x
    have hgx_mem : gx ∈ D.map (SemidirectProduct.inr : W →* WreathG W b c) := ⟨x, hxD, rfl⟩
    let σ : Equiv.Perm W := Equiv.mulLeft x
    have hiter : ∀ (k : ℕ) (f : W → ZMod b),
        (fun z => gx * z * gx⁻¹ * z⁻¹)^[k]
          (SemidirectProduct.inl (SemidirectProduct.inr (Multiplicative.ofAdd f) : WreathUV W b c) :
            WreathG W b c) =
        SemidirectProduct.inl (SemidirectProduct.inr
          (Multiplicative.ofAdd ((orbitDiff σ)^[k] f)) : WreathUV W b c) := by
      intro k
      induction k with
      | zero => intro f; rfl
      | succ k ih =>
        intro f
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih f]
        rw [sdp_comm_inr_inl]
        congr 1
        have hw : wActUV W b c x
            (SemidirectProduct.inr (Multiplicative.ofAdd ((orbitDiff σ)^[k] f))) =
            SemidirectProduct.inr (wActV W b x (Multiplicative.ofAdd ((orbitDiff σ)^[k] f))) := by
          apply SemidirectProduct.ext
          · change wActU W b c x 1 = 1; exact map_one _
          · rfl
        rw [hw, ← map_inv, ← map_mul]
        congr 1
        apply Multiplicative.toAdd.injective
        funext y
        simp [wActV, orbitDiff, σ, sub_eq_add_neg]
    let m : ℕ := orderOf x
    have hm_pos : 0 < m := orderOf_pos x
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by omega
      exact hx1 (orderOf_eq_one_iff.mp hm1)
    have hm_le : m ≤ Fintype.card W := Nat.le_of_dvd Fintype.card_pos orderOf_dvd_card
    have hm_lt_b : m < b := lt_of_le_of_lt hm_le hcard
    have hm_ne_b : (m : ZMod b) ≠ 0 := by
      intro h0
      have hdvd : b ∣ m := (ZMod.natCast_eq_zero_iff m b).mp h0
      have hle := Nat.le_of_dvd hm_pos hdvd
      omega
    have hσ_pow : ∀ (n : ℕ) (y : W), (σ ^ n) y = x ^ n * y := by
      intro n
      induction n with
      | zero => intro y; simp
      | succ n ihn => intro y; rw [pow_succ', Equiv.Perm.mul_apply, ihn, pow_succ', mul_assoc]; rfl
    have hσ_ord : σ ^ m = 1 := by
      apply Equiv.ext; intro y
      rw [hσ_pow m y, pow_orderOf_eq_one, one_mul]; rfl
    let e1 : W → ZMod b := fun y => if y = 1 then 1 else 0
    let f0 : W → ZMod b := e1 - orbitAvg σ m e1
    have hf0_avg : orbitAvg σ m f0 = 0 := by
      rw [orbitAvg_sub]
      have hsame : orbitAvg σ m (orbitAvg σ m e1) = orbitAvg σ m e1 :=
        orbitAvg_eq_self_of_orbitDiff_eq_zero σ hm_ne_b _ (orbitDiff_orbitAvg σ hm_pos hσ_ord e1)
      rw [hsame, sub_self]
    have hmem_D := hr gx hgx_mem
      (SemidirectProduct.inl (SemidirectProduct.inr (Multiplicative.ofAdd f0) : WreathUV W b c))
    rw [hiter r f0] at hmem_D
    rcases hmem_D with ⟨d, _, hd_eq⟩
    have hiter0 : (orbitDiff σ)^[r] f0 = 0 := by
      have hleft := congrArg (fun g : WreathG W b c => Multiplicative.toAdd g.left.right) hd_eq
      simpa using hleft.symm
    have hf0_zero : f0 = 0 := orbitDiff_iter_eq_zero_of_avg_zero σ hm_pos hσ_ord hm_ne_b r f0
      hf0_avg hiter0
    have hval1 : f0 1 = 1 - (m : ZMod b)⁻¹ := by
      have hsum1 : ∑ k : Fin m, e1 ((σ ^ (k : ℕ)) 1) = 1 := by
        rw [Finset.sum_eq_single (⟨0, hm_pos⟩ : Fin m)]
        · simp [e1]
        · intro k _ hk_ne
          have hxk_ne : x ^ (k : ℕ) ≠ 1 := by
            intro h1
            have hdvd : m ∣ (k : ℕ) := orderOf_dvd_of_pow_eq_one h1
            have hk_pos : 0 < (k : ℕ) := Nat.pos_of_ne_zero (fun h0 => hk_ne (Fin.ext h0))
            have hle := Nat.le_of_dvd hk_pos hdvd
            omega
          rw [hσ_pow k.1 1, mul_one]
          simp [e1, hxk_ne]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      change e1 1 - (m : ZMod b)⁻¹ * ∑ k : Fin m, e1 ((σ ^ (k : ℕ)) 1) = 1 - (m : ZMod b)⁻¹
      rw [hsum1, mul_one]
      simp [e1]
    have h0 : (1 : ZMod b) - (m : ZMod b)⁻¹ = 0 := by
      rw [← hval1, hf0_zero]; rfl
    have hm1_zmod : (m : ZMod b) = 1 := by
      have hinv1 : (m : ZMod b)⁻¹ = 1 := (sub_eq_zero.mp h0).symm
      calc (m : ZMod b) = (m : ZMod b) * (m : ZMod b)⁻¹ := by rw [hinv1, mul_one]
        _ = 1 := mul_inv_cancel₀ hm_ne_b
    have hval_m : (m : ZMod b).val = m := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt_b]
    have hval_1 : (1 : ZMod b).val = 1 := ZMod.val_one b
    rw [hm1_zmod, hval_1] at hval_m
    omega

/-! ### Theorem #14: Iterated Augmentation Fitting Height `J_h` and `Q = (J_h × J_h) ⋊ C₂` (P2 §2.1 and Appendix A.1) -/

private lemma hasNilpotentSeriesOfLen_of_surjective {G G' : Type*} [Group G] [Group G']
    (φ : G →* G') (hφ : Function.Surjective φ) :
    ∀ k : ℕ, HasNilpotentSeriesOfLen G k → HasNilpotentSeriesOfLen G' k := by
  intro k
  induction k generalizing G G' with
  | zero =>
    intro hsub
    have : Subsingleton G := hsub
    change Subsingleton G'
    constructor
    intro a b
    obtain ⟨x, rfl⟩ := hφ a
    obtain ⟨y, rfl⟩ := hφ b
    exact congrArg φ (Subsingleton.elim x y)
  | succ k ih =>
    rintro ⟨N, hN, hN_nilp, hQ⟩
    let N' : Subgroup G' := N.map φ
    have hN'_norm : N'.Normal := hN.map φ hφ
    have hN'_nilp : Group.IsNilpotent N' := by
      let ψ : N →* N' :=
        { toFun := fun x => ⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩
          map_one' := by apply Subtype.ext; exact map_one φ
          map_mul' := fun x y => by apply Subtype.ext; exact map_mul φ x.1 y.1 }
      have hψ_surj : Function.Surjective ψ := by
        rintro ⟨y, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      exact Group.nilpotent_of_surjective ψ hψ_surj
    let φQ : (G ⧸ N) →* (G' ⧸ N') :=
      QuotientGroup.map N N' φ (fun x hx => ⟨x, hx, rfl⟩)
    have hφQ_surj : Function.Surjective φQ := by
      intro q'
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q'
      obtain ⟨x, rfl⟩ := hφ y
      exact ⟨QuotientGroup.mk x, rfl⟩
    exact ⟨N', hN'_norm, hN'_nilp, ih φQ hφQ_surj hQ⟩

/-- P2 Lemma 2.2 and Appendix A.1: iterated augmentation group `J_h` has faithful self-commuting Fitting
subgroup `Aug(𝔽_p[J_i])`, normal generation by its section involution `t`, exact Fitting height
`h`, and in `Q = (J_h × J_h) ⋊ C₂`, `I = J_h × 1` is subnormal and core-free while `(t, 1)`
normally generates `J_h × J_h`. -/
theorem thm_8_1_8_2_fitting_height_jh_and_q :
    (∀ (T : JTower) (p : ℕ) [Fact (Nat.Prime p)],
      2 ≤ Fintype.card T.carrier → Fintype.card T.carrier < p →
      HasExactFittingHeight T.carrier T.height →
      Subgroup.normalClosure ({T.involution} : Set T.carrier) = ⊤ →
      HasExactFittingHeight (jTowerStep T p).carrier (T.height + 1) ∧
      Subgroup.normalClosure ({(jTowerStep T p).involution} : Set (jTowerStep T p).carrier) = ⊤) ∧
    (HasExactFittingHeight jTowerBase.carrier 1 ∧
      Subgroup.normalClosure ({jTowerBase.involution} : Set jTowerBase.carrier) = ⊤) ∧
    (∀ (T : JTower),
      Subgroup.normalClosure ({T.involution} : Set T.carrier) = ⊤ →
      let I : Subgroup (QGroup T.carrier) :=
        (Subgroup.prod (⊤ : Subgroup T.carrier) (⊥ : Subgroup T.carrier)).map SemidirectProduct.inl
      IsSubnormal I ∧
      normalCore I = ⊥ ∧
      Subgroup.normalClosure
        ({SemidirectProduct.inl (T.involution, (1 : T.carrier))} : Set (QGroup T.carrier)) =
        (⊤ : Subgroup (T.carrier × T.carrier)).map SemidirectProduct.inl) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Inductive step for J_{i+1} = Aug(𝔽_p[J_i]) ⋊ J_i
    intro T p hp hcard2 hcard_lt hFH hgen
    have hp_prime : Nat.Prime p := hp.out
    have : NeZero p := ⟨hp_prime.ne_zero⟩
    let J := T.carrier
    let J' := AugStep J p
    have hcard2' : 2 ≤ Fintype.card J := hcard2
    have hcard_lt' : Fintype.card J < p := hcard_lt
    have hFH_step : HasExactFittingHeight J' (T.height + 1) := by
      constructor
      · let N : Subgroup J' := (SemidirectProduct.rightHom (N := AugMult J p) (G := J)
          (φ := augAct J p)).ker
        have hN_norm : N.Normal := MonoidHom.normal_ker _
        have hN_comm : ∀ a b : N, a * b = b * a := by
          rintro ⟨⟨a₁, g₁⟩, h₁⟩ ⟨⟨a₂, g₂⟩, h₂⟩
          have hg1 : g₁ = 1 := h₁
          have hg2 : g₂ = 1 := h₂
          subst hg1; subst hg2
          apply Subtype.ext
          apply SemidirectProduct.ext
          · change a₁ * augAct J p 1 a₂ = a₂ * augAct J p 1 a₁
            simp [mul_comm]
          · change (1 : J) * 1 = 1 * 1; rfl
        let : CommGroup N := { (inferInstance : Group N) with mul_comm := hN_comm }
        have hN_nilp : Group.IsNilpotent N := CommGroup.isNilpotent
        have hQ_len : HasNilpotentSeriesOfLen (J' ⧸ N) T.height := by
          let eQ : J ≃* (J' ⧸ N) :=
            (QuotientGroup.quotientKerEquivOfSurjective
              (SemidirectProduct.rightHom (N := AugMult J p) (G := J) (φ := augAct J p))
              (fun g => ⟨SemidirectProduct.inr g, rfl⟩)).symm
          exact hasNilpotentSeriesOfLen_of_surjective eQ.toMonoidHom eQ.surjective T.height hFH.1
        exact ⟨N, hN_norm, hN_nilp, hQ_len⟩
      · intro k hk hlen
        cases k with
        | zero =>
          have : Subsingleton J' := hlen
          have hsubJ : Subsingleton J := ⟨fun a b => by
            have := Subsingleton.elim (SemidirectProduct.inr a : J') (SemidirectProduct.inr b)
            exact congrArg SemidirectProduct.right this⟩
          have hle1 : Fintype.card J ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsubJ
          omega
        | succ k =>
          rcases hlen with ⟨M, hM_norm, hM_nilp, hQ_len⟩
          have hM_le_ker : M ≤ (SemidirectProduct.rightHom (N := AugMult J p) (G := J)
              (φ := augAct J p)).ker := by
            rintro ⟨a, g⟩ hmg
            rw [MonoidHom.mem_ker]
            change g = 1
            by_contra hg1
            let m : J' := ⟨a, g⟩
            let t : ℕ := orderOf g
            have ht_pos : 0 < t := orderOf_pos g
            have ht_ge2 : 2 ≤ t := by
              by_contra hlt
              have ht1 : t = 1 := by omega
              exact hg1 (orderOf_eq_one_iff.mp ht1)
            have ht_le : t ≤ Fintype.card J := Nat.le_of_dvd Fintype.card_pos orderOf_dvd_card
            have ht_lt_p : t < p := lt_of_le_of_lt ht_le hcard_lt'
            have hcop : Nat.Coprime t p :=
              (hp_prime.coprime_iff_not_dvd.mpr (fun hdvd => by
                have := Nat.le_of_dvd ht_pos hdvd; omega)).symm
            have hmt_right : (m ^ t).right = 1 := by
              have hmap := map_pow (SemidirectProduct.rightHom (N := AugMult J p) (G := J)
                (φ := augAct J p)) m t
              change (m ^ t).right = g ^ t at hmap
              rw [hmap, pow_orderOf_eq_one]
            have haug_pow : ∀ v : AugMult J p, v ^ p = 1 := by
              intro v
              apply Multiplicative.toAdd.injective
              apply Subtype.ext
              funext y
              change (p • (Multiplicative.toAdd v).1) y = 0
              simp [nsmul_eq_mul]
            have hmtp : (m ^ t) ^ p = 1 := by
              have hmt_eq : m ^ t = SemidirectProduct.inl (m ^ t).left := by
                apply SemidirectProduct.ext
                · rfl
                · exact hmt_right
              rw [hmt_eq, ← map_pow, haug_pow, map_one]
            let u : M := ⟨m ^ p, M.pow_mem hmg p⟩
            have hu_pow_t : u ^ t = 1 := by
              apply Subtype.ext
              change (m ^ p) ^ t = 1
              rw [← pow_mul, mul_comm, pow_mul, hmtp]
            let h : J := g ^ p
            have hh_ne1 : h ≠ 1 := by
              intro hh1
              have hdvd : t ∣ p := orderOf_dvd_of_pow_eq_one hh1
              rcases hp_prime.eq_one_or_self_of_dvd t hdvd with h1 | htp
              · omega
              · omega
            have hu_right : u.1.right = h :=
              map_pow (SemidirectProduct.rightHom (N := AugMult J p) (G := J) (φ := augAct J p)) m p
            have hu_conj_inl : ∀ w₀ : AugMult J p,
                u.1 * SemidirectProduct.inl w₀ * u.1⁻¹ =
                  SemidirectProduct.inl (augAct J p h w₀) := by
              intro w₀
              have hu_decomp : u.1 = SemidirectProduct.inl u.1.left * SemidirectProduct.inr h := by
                apply SemidirectProduct.ext
                · change u.1.left = u.1.left * augAct J p 1 1; simp
                · change u.1.right = 1 * h; rw [one_mul, hu_right]
              rw [hu_decomp]
              have hcomm_inl : ∀ a₁ a₂ : AugMult J p,
                  (SemidirectProduct.inl a₁ : J') * SemidirectProduct.inl a₂ =
                  SemidirectProduct.inl a₂ * SemidirectProduct.inl a₁ := by
                intro a₁ a₂; rw [← map_mul, ← map_mul, mul_comm]
              calc SemidirectProduct.inl u.1.left * SemidirectProduct.inr h *
                    SemidirectProduct.inl w₀ *
                    (SemidirectProduct.inl u.1.left * SemidirectProduct.inr h)⁻¹
                  = SemidirectProduct.inl u.1.left *
                      (SemidirectProduct.inr h * SemidirectProduct.inl w₀ *
                        (SemidirectProduct.inr h)⁻¹) *
                      (SemidirectProduct.inl u.1.left)⁻¹ := by group
                _ = SemidirectProduct.inl u.1.left * SemidirectProduct.inl (augAct J p h w₀) *
                      (SemidirectProduct.inl u.1.left)⁻¹ := by rw [sdp_conj_inl]
                _ = SemidirectProduct.inl (augAct J p h w₀) * SemidirectProduct.inl u.1.left *
                      (SemidirectProduct.inl u.1.left)⁻¹ := by rw [hcomm_inl]
                _ = SemidirectProduct.inl (augAct J p h w₀) := by group
            let σ : Equiv.Perm J := Equiv.mulLeft h
            have hcomm_iter : ∀ f : AugSubmod J p, (orbitDiff σ)^[2] f.1 = 0 := by
              intro f
              let v : AugMult J p := Multiplicative.ofAdd f
              let cJ : J' := u.1 * SemidirectProduct.inl v * u.1⁻¹ * (SemidirectProduct.inl v)⁻¹
              have hcJ_mem : cJ ∈ M := by
                have hconj : SemidirectProduct.inl v * u.1⁻¹ * (SemidirectProduct.inl v)⁻¹ ∈ M :=
                  hM_norm.conj_mem u.1⁻¹ (M.inv_mem u.2) (SemidirectProduct.inl v)
                have heq : cJ = u.1 * (SemidirectProduct.inl v * u.1⁻¹ * (SemidirectProduct.inl v)⁻¹) := by
                  change u.1 * SemidirectProduct.inl v * u.1⁻¹ * (SemidirectProduct.inl v)⁻¹ = _
                  simp only [mul_assoc]
                rw [heq]
                exact M.mul_mem u.2 hconj
              have hcJ_eq : cJ = SemidirectProduct.inl (augAct J p h v * v⁻¹) := by
                change u.1 * SemidirectProduct.inl v * u.1⁻¹ * (SemidirectProduct.inl v)⁻¹ = _
                rw [hu_conj_inl v, ← map_inv, ← map_mul]
              let c : M := ⟨cJ, hcJ_mem⟩
              have hc_pow_p : c ^ p = 1 := by
                apply Subtype.ext
                change cJ ^ p = 1
                rw [hcJ_eq, ← map_pow, haug_pow, map_one]
              have hcop_ord : Nat.Coprime (orderOf u) (orderOf c) := by
                have hd1 : orderOf u ∣ t := orderOf_dvd_of_pow_eq_one hu_pow_t
                have hd2 : orderOf c ∣ p := orderOf_dvd_of_pow_eq_one hc_pow_p
                exact (hcop.coprime_dvd_left hd1).coprime_dvd_right hd2
              have hcomm_uc : Commute u c := Group.IsNilpotent.commute_of_orderOf_coprime hcop_ord
              have hcomm_J' : u.1 * cJ * u.1⁻¹ * cJ⁻¹ = 1 := by
                have huc : u.1 * cJ = cJ * u.1 := congrArg Subtype.val hcomm_uc.eq
                rw [huc, mul_assoc cJ, mul_inv_cancel, mul_one, mul_inv_cancel]
              let w : AugMult J p := augAct J p h v * v⁻¹
              rw [hcJ_eq, hu_conj_inl w, ← map_inv, ← map_mul] at hcomm_J'
              have hw_eq : augAct J p h w * w⁻¹ = 1 := congrArg SemidirectProduct.left hcomm_J'
              funext y
              have hval := congrFun (congrArg Subtype.val (congrArg Multiplicative.toAdd hw_eq)) y
              simpa [w, v, augAct, orbitDiff, σ, Function.iterate_succ_apply, sub_eq_add_neg] using hval
            let d : ℕ := orderOf h
            have hd_pos : 0 < d := orderOf_pos h
            have hd_ge2 : 2 ≤ d := by
              by_contra hlt
              have hd1 : d = 1 := by omega
              exact hh_ne1 (orderOf_eq_one_iff.mp hd1)
            have hd_le : d ≤ Fintype.card J := Nat.le_of_dvd Fintype.card_pos orderOf_dvd_card
            have hd_lt_p : d < p := lt_of_le_of_lt hd_le hcard_lt'
            have hd_ne_p : (d : ZMod p) ≠ 0 := by
              intro h0
              have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h0
              have := Nat.le_of_dvd hd_pos hdvd; omega
            have hσ_pow : ∀ (n : ℕ) (y : J), (σ ^ n) y = h ^ n * y := by
              intro n
              induction n with
              | zero => intro y; simp
              | succ n ihn => intro y; rw [pow_succ', Equiv.Perm.mul_apply, ihn, pow_succ', mul_assoc]; rfl
            have hσ_ord : σ ^ d = 1 := by
              apply Equiv.ext; intro y
              rw [hσ_pow d y, pow_orderOf_eq_one, one_mul]; rfl
            let e1 : J → ZMod p := fun y => if y = 1 then 1 else 0
            let f0Fun : J → ZMod p := e1 - orbitAvg σ d e1
            have hf0_sum : ∑ y : J, f0Fun y = 0 := by
              change ∑ y : J, (e1 y - (d : ZMod p)⁻¹ * ∑ i : Fin d, e1 ((σ ^ (i : ℕ)) y)) = 0
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
              have hse1 : ∑ y : J, e1 y = 1 := by simp [e1]
              have hterm : ∀ i : Fin d, ∑ y : J, e1 ((σ ^ (i : ℕ)) y) = 1 := by
                intro i
                rw [Equiv.sum_comp (σ ^ (i : ℕ)) e1]
                exact hse1
              rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hd_ne_p, hse1, sub_self]
            let f0 : AugSubmod J p := ⟨f0Fun, hf0_sum⟩
            have hf0_avg : orbitAvg σ d f0.1 = 0 := by
              change orbitAvg σ d (e1 - orbitAvg σ d e1) = 0
              rw [orbitAvg_sub]
              have hsame := orbitAvg_eq_self_of_orbitDiff_eq_zero σ hd_ne_p _
                (orbitDiff_orbitAvg σ hd_pos hσ_ord e1)
              rw [hsame, sub_self]
            have hf0_zero : f0.1 = 0 :=
              orbitDiff_iter_eq_zero_of_avg_zero σ hd_pos hσ_ord hd_ne_p 2 f0.1 hf0_avg (hcomm_iter f0)
            have hval1 : f0.1 1 = 1 - (d : ZMod p)⁻¹ := by
              have hsum1 : ∑ i : Fin d, e1 ((σ ^ (i : ℕ)) 1) = 1 := by
                rw [Finset.sum_eq_single (⟨0, hd_pos⟩ : Fin d)]
                · simp [e1]
                · intro i _ hi_ne
                  have hhi_ne : h ^ (i : ℕ) ≠ 1 := by
                    intro h1
                    have hdvd : d ∣ (i : ℕ) := orderOf_dvd_of_pow_eq_one h1
                    have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero (fun h0 => hi_ne (Fin.ext h0))
                    have := Nat.le_of_dvd hi_pos hdvd; omega
                  rw [hσ_pow i.1 1, mul_one]
                  simp [e1, hhi_ne]
                · intro h0; exact (h0 (Finset.mem_univ _)).elim
              change e1 1 - (d : ZMod p)⁻¹ * ∑ i : Fin d, e1 ((σ ^ (i : ℕ)) 1) = 1 - (d : ZMod p)⁻¹
              rw [hsum1, mul_one]; simp [e1]
            have h0 : (1 : ZMod p) - (d : ZMod p)⁻¹ = 0 := by rw [← hval1, hf0_zero]; rfl
            have hd1_zmod : (d : ZMod p) = 1 := by
              have hinv1 : (d : ZMod p)⁻¹ = 1 := (sub_eq_zero.mp h0).symm
              calc (d : ZMod p) = (d : ZMod p) * (d : ZMod p)⁻¹ := by rw [hinv1, mul_one]
                _ = 1 := mul_inv_cancel₀ hd_ne_p
            have hval_d : (d : ZMod p).val = d := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt_p]
            rw [hd1_zmod, ZMod.val_one p] at hval_d
            omega
          let proj : (J' ⧸ M) →* J :=
            QuotientGroup.lift M
              (SemidirectProduct.rightHom (N := AugMult J p) (G := J) (φ := augAct J p)) hM_le_ker
          have hproj_surj : Function.Surjective proj := fun g =>
            ⟨QuotientGroup.mk (SemidirectProduct.inr g), rfl⟩
          exact hFH.2 k (by omega) (hasNilpotentSeriesOfLen_of_surjective proj hproj_surj k hQ_len)
    have hgen_step :
        Subgroup.normalClosure ({(jTowerStep T p).involution} : Set (jTowerStep T p).carrier) = ⊤ := by
      let N : Subgroup J' := Subgroup.normalClosure ({SemidirectProduct.inr T.involution} : Set J')
      have hN_norm : N.Normal := Subgroup.normalClosure_normal
      have hmap_top : N.map (SemidirectProduct.rightHom (N := AugMult J p) (G := J)
          (φ := augAct J p)) = ⊤ := by
        have hnorm_map : (N.map (SemidirectProduct.rightHom (N := AugMult J p) (G := J)
            (φ := augAct J p))).Normal :=
          hN_norm.map _ (fun g => ⟨SemidirectProduct.inr g, rfl⟩)
        rw [eq_top_iff, ← hgen]
        refine Subgroup.normalClosure_le_normal ?_
        rintro _ rfl
        exact ⟨SemidirectProduct.inr T.involution, Subgroup.subset_normalClosure rfl, rfl⟩
      have hinl_le : ∀ v : AugMult J p, SemidirectProduct.inl v ∈ N := by
        intro v
        have hlift : ∀ g : J, ∃ m ∈ N, m.right = g := by
          intro g
          have hg : g ∈ N.map (SemidirectProduct.rightHom (N := AugMult J p) (G := J)
              (φ := augAct J p)) := by rw [hmap_top]; trivial
          rcases hg with ⟨m, hmN, hmg⟩
          exact ⟨m, hmN, hmg⟩
        choose m hmN hmg using hlift
        have hstep_mem : ∀ g : J,
            SemidirectProduct.inl (v * (augAct J p g v)⁻¹) ∈ N := by
          intro g
          have hcomm_mem : SemidirectProduct.inl v * m g * (SemidirectProduct.inl v)⁻¹ * (m g)⁻¹ ∈ N := by
            have hconj : SemidirectProduct.inl v * m g * (SemidirectProduct.inl v)⁻¹ ∈ N :=
              hN_norm.conj_mem (m g) (hmN g) (SemidirectProduct.inl v)
            exact N.mul_mem hconj (N.inv_mem (hmN g))
          have hcalc : SemidirectProduct.inl v * m g * (SemidirectProduct.inl v)⁻¹ * (m g)⁻¹ =
              SemidirectProduct.inl (v * (augAct J p g v)⁻¹) := by
            have hm_decomp : m g = SemidirectProduct.inl (m g).left * SemidirectProduct.inr g := by
              apply SemidirectProduct.ext
              · change (m g).left = (m g).left * augAct J p 1 1; simp
              · change (m g).right = 1 * g; rw [one_mul, hmg g]
            rw [hm_decomp]
            have hconj1 : (SemidirectProduct.inr g : J') * (SemidirectProduct.inl v)⁻¹ *
                (SemidirectProduct.inr g)⁻¹ = SemidirectProduct.inl (augAct J p g v)⁻¹ := by
              rw [← map_inv, sdp_conj_inl, map_inv]
            have hcomm_inl : ∀ a₁ a₂ : AugMult J p,
                (SemidirectProduct.inl a₁ : J') * SemidirectProduct.inl a₂ =
                SemidirectProduct.inl a₂ * SemidirectProduct.inl a₁ := by
              intro a₁ a₂; rw [← map_mul, ← map_mul, mul_comm]
            calc SemidirectProduct.inl v *
                  (SemidirectProduct.inl (m g).left * SemidirectProduct.inr g) *
                  (SemidirectProduct.inl v)⁻¹ *
                  (SemidirectProduct.inl (m g).left * SemidirectProduct.inr g)⁻¹
                = SemidirectProduct.inl v * SemidirectProduct.inl (m g).left *
                    (SemidirectProduct.inr g * (SemidirectProduct.inl v)⁻¹ *
                      (SemidirectProduct.inr g)⁻¹) *
                    (SemidirectProduct.inl (m g).left)⁻¹ := by group
              _ = SemidirectProduct.inl v * SemidirectProduct.inl (m g).left *
                    SemidirectProduct.inl (augAct J p g v)⁻¹ *
                    (SemidirectProduct.inl (m g).left)⁻¹ := by rw [hconj1]
              _ = SemidirectProduct.inl v *
                    (SemidirectProduct.inl (augAct J p g v)⁻¹ * SemidirectProduct.inl (m g).left) *
                    (SemidirectProduct.inl (m g).left)⁻¹ := by
                      rw [mul_assoc (SemidirectProduct.inl v), hcomm_inl]
              _ = SemidirectProduct.inl v * SemidirectProduct.inl (augAct J p g v)⁻¹ := by group
              _ = SemidirectProduct.inl (v * (augAct J p g v)⁻¹) := (map_mul _ _ _).symm
          rwa [← hcalc]
        have hprod_mem : SemidirectProduct.inl (∏ g : J, (v * (augAct J p g v)⁻¹)) ∈ N :=
          Subgroup.prod_mem
            (N.comap (SemidirectProduct.inl (N := AugMult J p) (G := J) (φ := augAct J p)))
            fun g _ => hstep_mem g
        have hprod_eq : (∏ g : J, (v * (augAct J p g v)⁻¹)) = v ^ Fintype.card J := by
          apply Multiplicative.toAdd.injective
          apply Subtype.ext
          funext y
          have hsum_add : (Multiplicative.toAdd (∏ g : J, (v * (augAct J p g v)⁻¹))).1 y =
              ∑ g : J, ((Multiplicative.toAdd v).1 y - (Multiplicative.toAdd v).1 (g⁻¹ * y)) := by
            rw [toAdd_prod]
            change (∑ g : J, (Multiplicative.toAdd (v * (augAct J p g v)⁻¹))).1 y = _
            rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
            refine Finset.sum_congr rfl fun g _ => ?_
            simp [augAct, sub_eq_add_neg]
          rw [hsum_add, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hsum0 : ∑ g : J, (Multiplicative.toAdd v).1 (g⁻¹ * y) = 0 := by
            let e : J ≃ J := (Equiv.inv J).trans (Equiv.mulRight y)
            have heq : (fun g : J => (Multiplicative.toAdd v).1 (g⁻¹ * y)) =
                fun g => (Multiplicative.toAdd v).1 (e g) := rfl
            rw [heq, Equiv.sum_comp e (fun z => (Multiplicative.toAdd v).1 z)]
            exact (Multiplicative.toAdd v).2
          rw [hsum0, sub_zero, toAdd_pow]
          simp [nsmul_eq_mul]
        rw [hprod_eq] at hprod_mem
        have hcardJ_ne : (Fintype.card J : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ Fintype.card J := (ZMod.natCast_eq_zero_iff _ p).mp h0
          have := Nat.le_of_dvd (by omega : 0 < Fintype.card J) hdvd
          omega
        let invVal : ℕ := ((Fintype.card J : ZMod p)⁻¹).val
        have hpow_mem : (SemidirectProduct.inl (v ^ Fintype.card J) : J') ^ invVal ∈ N :=
          N.pow_mem hprod_mem invVal
        rw [← map_pow, ← pow_mul] at hpow_mem
        have hv_eq : v ^ (Fintype.card J * invVal) = v := by
          apply Multiplicative.toAdd.injective
          apply Subtype.ext
          funext y
          rw [toAdd_pow]
          change ((Fintype.card J * invVal : ℕ) • (Multiplicative.toAdd v).1) y =
            (Multiplicative.toAdd v).1 y
          rw [Pi.smul_apply, nsmul_eq_mul]
          have h1 : ((Fintype.card J * invVal : ℕ) : ZMod p) = 1 := by
            rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hcardJ_ne]
          rw [h1, one_mul]
        rwa [hv_eq] at hpow_mem
      rw [eq_top_iff]
      rintro ⟨a, g⟩ _
      have hg : g ∈ N.map (SemidirectProduct.rightHom (N := AugMult J p) (G := J)
          (φ := augAct J p)) := by rw [hmap_top]; trivial
      rcases hg with ⟨⟨a₀, g₀⟩, hmN, hg₀⟩
      have hgg : g₀ = g := hg₀
      subst hgg
      have hdecomp : (⟨a, g₀⟩ : J') = SemidirectProduct.inl (a * a₀⁻¹) * ⟨a₀, g₀⟩ := by
        apply SemidirectProduct.ext <;> simp [SemidirectProduct.mul_left]
      rw [hdecomp]
      exact N.mul_mem (hinl_le (a * a₀⁻¹)) hmN
    exact ⟨hFH_step, hgen_step⟩
  · -- Base case J₁ = Multiplicative (ZMod 2)
    change HasExactFittingHeight (Multiplicative (ZMod 2)) 1 ∧
      Subgroup.normalClosure ({Multiplicative.ofAdd (1 : ZMod 2)} : Set (Multiplicative (ZMod 2))) = ⊤
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine ⟨⊤, inferInstance, ?_, ?_⟩
      · have : CommGroup (⊤ : Subgroup (Multiplicative (ZMod 2))) := inferInstance
        exact CommGroup.isNilpotent
      · change Subsingleton (Multiplicative (ZMod 2) ⧸ (⊤ : Subgroup _))
        constructor
        intro a b
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
        exact QuotientGroup.eq.mpr trivial
    · intro k hk hlen
      have hk0 : k = 0 := by omega
      subst hk0
      have : Subsingleton (Multiplicative (ZMod 2)) := hlen
      have h01 : Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd (1 : ZMod 2) :=
        Subsingleton.elim _ _
      have : (0 : ZMod 2) = 1 := Multiplicative.ofAdd.injective h01
      exact zero_ne_one this
    · rw [eq_top_iff]
      intro g _
      have hz2 : Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1 := by
        have hv : (Multiplicative.toAdd g).val < 2 := ZMod.val_lt _
        interval_cases h : (Multiplicative.toAdd g).val
        · left; exact (ZMod.val_eq_zero _).mp h
        · right
          apply ZMod.val_injective 2
          rw [h, ZMod.val_one]
      rcases hz2 with h0 | h1
      · have hg1 : g = 1 := Multiplicative.toAdd.injective h0
        rw [hg1]
        exact Subgroup.one_mem _
      · have hgt : g = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective h1
        rw [hgt]
        exact Subgroup.subset_normalClosure rfl
  · -- QGroup T.carrier = (T × T) ⋊ C₂
    intro T hgen
    let J := T.carrier
    let K : Subgroup (QGroup J) := (⊤ : Subgroup (J × J)).map SemidirectProduct.inl
    let I : Subgroup (QGroup J) :=
      (Subgroup.prod (⊤ : Subgroup J) (⊥ : Subgroup J)).map SemidirectProduct.inl
    have hK_norm : K.Normal := by
      have hker : K = (SemidirectProduct.rightHom (N := J × J) (G := Multiplicative (ZMod 2))
          (φ := swapAct J)).ker := by
        ext ⟨p, c⟩
        simp only [K, Subgroup.mem_map, Subgroup.mem_top, true_and, MonoidHom.mem_ker]
        constructor
        · rintro ⟨q, hq⟩
          have := congrArg SemidirectProduct.right hq
          simpa using this.symm
        · intro hc
          change c = 1 at hc
          subst hc
          exact ⟨p, rfl⟩
      rw [hker]
      exact MonoidHom.normal_ker _
    have hI_le_K : I ≤ K := Subgroup.map_mono le_top
    have hI_norm_K : (I.subgroupOf K).Normal := by
      constructor
      rintro ⟨x, hxK⟩ hxI ⟨y, hyK⟩
      rcases hxI with ⟨⟨a, b⟩, ⟨_, hb⟩, rfl⟩
      rcases hyK with ⟨⟨u, v⟩, _, rfl⟩
      have hb1 : b = 1 := hb
      subst hb1
      refine ⟨(u * a * u⁻¹, 1), ⟨trivial, rfl⟩, ?_⟩
      apply SemidirectProduct.ext <;> simp
    have hI_sub : IsSubnormal I :=
      IsSubnormal.step hI_le_K (IsSubnormal.step le_top IsSubnormal.top (by
        constructor
        rintro ⟨x, _⟩ hx ⟨y, _⟩
        exact hK_norm.conj_mem x hx y)) hI_norm_K
    have hswap_conj : ∀ a : J,
        (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2)) : QGroup J) *
          SemidirectProduct.inl (a, (1 : J)) *
          (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2)))⁻¹ =
          SemidirectProduct.inl ((1 : J), a) := by
      intro a
      rw [sdp_conj_inl]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [swapAct, h10]
    have hcore : normalCore I = ⊥ := by
      rw [normalCore, sSup_eq_bot]
      rintro N ⟨hNI, hNnorm⟩
      rw [eq_bot_iff]
      intro g hgN
      rw [Subgroup.mem_bot]
      rcases hNI hgN with ⟨⟨a, b⟩, ⟨_, hb⟩, rfl⟩
      have hb1 : b = 1 := hb
      subst hb1
      let s : QGroup J := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))
      have hconjN : s * SemidirectProduct.inl (a, (1 : J)) * s⁻¹ ∈ N :=
        hNnorm.conj_mem _ hgN s
      rw [hswap_conj a] at hconjN
      rcases hNI hconjN with ⟨⟨u, v⟩, ⟨_, hv⟩, heq⟩
      have hv1 : v = 1 := hv
      subst hv1
      have hprod := congrArg SemidirectProduct.left heq
      have ha1 : a = 1 := (Prod.mk.inj hprod).2.symm
      subst ha1
      rfl
    have hnc : Subgroup.normalClosure
        ({SemidirectProduct.inl (T.involution, (1 : J))} : Set (QGroup J)) = K := by
      let L : Subgroup (QGroup J) :=
        Subgroup.normalClosure ({SemidirectProduct.inl (T.involution, (1 : J))} : Set (QGroup J))
      have hL_norm : L.Normal := Subgroup.normalClosure_normal
      apply le_antisymm
      · refine Subgroup.normalClosure_le_normal ?_
        rintro _ rfl
        exact ⟨(T.involution, 1), trivial, rfl⟩
      · let inc1 : J →* QGroup J := SemidirectProduct.inl.comp (MonoidHom.inl J J)
        have hinc1_le : ∀ a : J, SemidirectProduct.inl (a, (1 : J)) ∈ L := by
          let M1 : Subgroup J := L.comap inc1
          have hM1_norm : M1.Normal := by
            constructor
            intro a ha g
            change SemidirectProduct.inl (g * a * g⁻¹, (1 : J)) ∈ L
            have hconj := hL_norm.conj_mem _ ha (SemidirectProduct.inl (g, (1 : J)))
            have heq : (SemidirectProduct.inl (g, (1 : J)) : QGroup J) *
                SemidirectProduct.inl (a, (1 : J)) *
                (SemidirectProduct.inl (g, (1 : J)))⁻¹ =
                SemidirectProduct.inl (g * a * g⁻¹, (1 : J)) := by
              rw [← map_inv, ← map_mul, ← map_mul]
              simp
            rw [← heq]
            exact hconj
          have hM1_top : M1 = ⊤ := by
            rw [eq_top_iff, ← hgen]
            refine Subgroup.normalClosure_le_normal ?_
            rintro _ rfl
            exact Subgroup.subset_normalClosure rfl
          intro a
          have ha : a ∈ M1 := by rw [hM1_top]; trivial
          exact ha
        have hinc2_le : ∀ b : J, SemidirectProduct.inl ((1 : J), b) ∈ L := by
          intro b
          let s : QGroup J := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))
          have hconj := hL_norm.conj_mem _ (hinc1_le b) s
          rwa [hswap_conj b] at hconj
        rintro _ ⟨⟨a, b⟩, _, rfl⟩
        have hmul : (SemidirectProduct.inl (a, b) : QGroup J) =
            SemidirectProduct.inl (a, (1 : J)) * SemidirectProduct.inl ((1 : J), b) := by
          apply SemidirectProduct.ext <;> simp
        rw [hmul]
        exact L.mul_mem (hinc1_le a) (hinc2_le b)
    exact ⟨hI_sub, hcore, hnc⟩

/-! ### Theorem #15: Subnormal Character Obstruction in `WreathG W b c` (P2 §2.3) -/

/-- P2 Proposition 2.4: in `WreathG W b c` (`W` finite solvable, `b, c` distinct primes `> |W|`,
`1 ≠ x ∈ Δ ≤ W`), there is an explicit `U`-kernel element `u : WreathU W b c` (embedded as
`g_v = inl (inl u)`) such that every subnormal line induction agrees on `x` and `g_v * x`, while
`permChar Δ` separates them, putting `permChar Δ` outside the `ℂ`-linear span of all subnormal
1-dimensional character inductions. -/
theorem thm_8_3_subnormal_character_obstruction :
    ∀ {W : Type*} [Group W] [Fintype W] [DecidableEq W] [Group.IsSolvable W]
      (b c : ℕ) [Fact (Nat.Prime b)] [Fact (Nat.Prime c)],
      b ≠ c → Fintype.card W < b → Fintype.card W < c →
      ∀ (Δ : Subgroup W) (x : W), x ∈ Δ → x ≠ 1 →
      letI : NeZero b := ⟨(Fact.out : Nat.Prime b).ne_zero⟩
      letI : NeZero c := ⟨(Fact.out : Nat.Prime c).ne_zero⟩
      (∃ u : WreathU W b c,
        let g_v : WreathG W b c :=
          SemidirectProduct.inl (SemidirectProduct.inl u : WreathUV W b c)
        u ≠ 1 ∧
        (∀ (J : Subgroup (WreathG W b c)) (χ : J →* ℂˣ),
          IsSubnormal J →
          indChar J χ (SemidirectProduct.inr x) =
            indChar J χ (g_v * SemidirectProduct.inr x)) ∧
        permChar (Δ.map (SemidirectProduct.inr : W →* WreathG W b c)) (SemidirectProduct.inr x) ≠
          permChar (Δ.map (SemidirectProduct.inr : W →* WreathG W b c))
            (g_v * SemidirectProduct.inr x)) ∧
      permChar (Δ.map (SemidirectProduct.inr : W →* WreathG W b c)) ∉
        Submodule.span ℂ
          { f : WreathG W b c → ℂ |
              ∃ (J : Subgroup (WreathG W b c)) (χ : J →* ℂˣ),
                IsSubnormal J ∧ f = indChar J χ } := by
  intro W _ _ _ hsolW b c hb hc hbc hWb hWc Δ x hxΔ hx1
  classical
  have hb_prime : Nat.Prime b := hb.out
  have hc_prime : Nat.Prime c := hc.out
  have : NeZero b := ⟨hb_prime.ne_zero⟩
  have : NeZero c := ⟨hc_prime.ne_zero⟩
  let G := WreathG W b c
  let gx : G := SemidirectProduct.inr x
  have : Group.IsSolvable G := (thm_8_1_wreath_no_subnormal_delta b c).1 hsolW
  let m : ℕ := orderOf x
  have hm_pos : 0 < m := orderOf_pos x
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    exact hx1 (orderOf_eq_one_iff.mp hm1)
  have hm_le : m ≤ Fintype.card W := Nat.le_of_dvd Fintype.card_pos orderOf_dvd_card
  have hm_ne_b : (m : ZMod b) ≠ 0 := by
    intro h0
    have hdvd : b ∣ m := (ZMod.natCast_eq_zero_iff m b).mp h0
    have := Nat.le_of_dvd hm_pos hdvd; omega
  have hm_ne_c : (m : ZMod c) ≠ 0 := by
    intro h0
    have hdvd : c ∣ m := (ZMod.natCast_eq_zero_iff m c).mp h0
    have := Nat.le_of_dvd hm_pos hdvd; omega
  have hb_ne_c : (b : ZMod c) ≠ 0 := by
    intro h0
    have hdvd : c ∣ b := (ZMod.natCast_eq_zero_iff b c).mp h0
    rcases hb_prime.eq_one_or_self_of_dvd c hdvd with h1 | heq
    · exact hc_prime.ne_one h1
    · exact hbc heq.symm
  let σV : Equiv.Perm W := Equiv.mulLeft x
  have hσV_pow : ∀ (n : ℕ) (y : W), (σV ^ n) y = x ^ n * y := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ihn => intro y; rw [pow_succ', Equiv.Perm.mul_apply, ihn, pow_succ', mul_assoc]; rfl
  have hσV_ord : σV ^ m = 1 := by
    apply Equiv.ext; intro y
    rw [hσV_pow m y, pow_orderOf_eq_one, one_mul]; rfl
  let e1W : W → ZMod b := fun y => if y = 1 then 1 else 0
  let v₀ : WreathV W b := Multiplicative.ofAdd (orbitDiff σV e1W)
  have hv₀_ne1 : v₀ ≠ 1 := by
    intro h1
    have h0 := congrFun (congrArg Multiplicative.toAdd h1) (1 : W)
    change (if x⁻¹ * 1 = 1 then (1 : ZMod b) else 0) - (if (1 : W) = 1 then 1 else 0) = 0 at h0
    simp [hx1] at h0
  let vk (k : Fin m) : WreathV W b := ((wActV W b x) ^ (k : ℕ)) v₀
  have hvk_ne1 : ∀ k : Fin m, vk k ≠ 1 := by
    intro k h1
    have : v₀ = 1 := ((wActV W b x) ^ (k : ℕ)).injective (by simpa [vk] using h1)
    exact hv₀_ne1 this
  have hvk_avg0 : ∀ k : Fin m, orbitAvg σV m (Multiplicative.toAdd (vk k)) = 0 := by
    intro k
    have hvk_eq : Multiplicative.toAdd (vk k) =
        orbitDiff σV (fun y => e1W ((x ^ (k : ℕ))⁻¹ * y)) := by
      have hstep : ∀ n : ℕ, Multiplicative.toAdd (((wActV W b x) ^ n) v₀) =
          orbitDiff σV (fun y => e1W ((x ^ n)⁻¹ * y)) := by
        intro n
        induction n with
        | zero => funext y; simp [v₀, orbitDiff, σV]
        | succ n ihn =>
          funext y
          have hpow : ((wActV W b x) ^ (n + 1)) v₀ = (wActV W b x) (((wActV W b x) ^ n) v₀) := by
            rw [pow_succ']; rfl
          rw [hpow]
          change Multiplicative.toAdd (((wActV W b x) ^ n) v₀) (x⁻¹ * y) = _
          rw [ihn]
          change e1W ((x ^ n)⁻¹ * (x⁻¹ * (x⁻¹ * y))) - e1W ((x ^ n)⁻¹ * (x⁻¹ * y)) =
            e1W ((x ^ (n + 1))⁻¹ * (x⁻¹ * y)) - e1W ((x ^ (n + 1))⁻¹ * y)
          have hpow_inv : (x ^ (n + 1))⁻¹ = (x ^ n)⁻¹ * x⁻¹ := by
            rw [pow_succ', mul_inv_rev]
          rw [hpow_inv, mul_assoc, mul_assoc]
      exact hstep k.1
    rw [hvk_eq]
    exact orbitAvg_orbitDiff σV hm_pos hσV_ord _
  let eV (z : WreathV W b) : WreathV W b → ZMod c := fun y => if y = z then 1 else 0
  let uAdd : WreathV W b → ZMod c :=
    fun y => eV 1 y - (m : ZMod c)⁻¹ * ∑ k : Fin m, eV (vk k) y
  let u : WreathU W b c := Multiplicative.ofAdd uAdd
  let g_v : G := SemidirectProduct.inl (SemidirectProduct.inl u : WreathUV W b c)
  have hu_ne1 : u ≠ 1 := by
    intro h1
    have h0 : uAdd 1 = 0 := congrFun (congrArg Multiplicative.toAdd h1) 1
    have hsum0 : ∑ k : Fin m, eV (vk k) 1 = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [eV, (hvk_ne1 k).symm]
    dsimp only [uAdd] at h0
    rw [hsum0] at h0
    simp [eV] at h0
  let σU : Equiv.Perm (WreathV W b) := (wActV W b x).toEquiv
  have hσU_ord : σU ^ m = 1 := by
    have hpow : ∀ n : ℕ, σU ^ n = ((wActV W b x) ^ n).toEquiv := by
      intro n
      induction n with
      | zero => rfl
      | succ n ihn =>
        apply Equiv.ext; intro y
        rw [pow_succ', Equiv.Perm.mul_apply, ihn, pow_succ']; rfl
    rw [hpow m, ← map_pow, pow_orderOf_eq_one, map_one]; rfl
  have hu_fixed : orbitDiff σU uAdd = 0 := by
    funext y
    change (eV 1 (σU⁻¹ y) - (m : ZMod c)⁻¹ * ∑ k : Fin m, eV (vk k) (σU⁻¹ y)) -
      (eV 1 y - (m : ZMod c)⁻¹ * ∑ k : Fin m, eV (vk k) y) = 0
    have h1 : eV 1 (σU⁻¹ y) = eV 1 y := by
      have hiff : σU.symm y = 1 ↔ y = 1 := by
        constructor
        · intro h; calc y = σU (σU.symm y) := (σU.apply_symm_apply y).symm
            _ = σU 1 := by rw [h]
            _ = 1 := map_one (wActV W b x)
        · intro h; subst h; exact map_one (wActV W b x)⁻¹
      change eV 1 (σU.symm y) = eV 1 y
      by_cases hy : y = 1
      · subst hy
        have hsy : σU.symm 1 = 1 := map_one (wActV W b x)⁻¹
        simp [eV, hsy]
      · have hne : σU.symm y ≠ 1 := fun h => hy (hiff.mp h)
        simp [eV, hy, hne]
    have hsum : ∑ k : Fin m, eV (vk k) (σU⁻¹ y) = ∑ k : Fin m, eV (vk k) y := by
      have hvk_rot : ∀ k : Fin m, vk (finRotate m k) = σU (vk k) := by
        intro k
        simp only [vk, finRotate_val hm_pos k]
        by_cases hlast : (k : ℕ) + 1 = m
        · simp only [hlast, ↓reduceIte, pow_zero]
          change v₀ = ((wActV W b x) * (wActV W b x) ^ (k : ℕ)) v₀
          rw [← pow_succ', hlast, ← map_pow, pow_orderOf_eq_one, map_one]; rfl
        · simp only [hlast, ↓reduceIte, pow_succ']; rfl
      have hterm : ∀ k : Fin m, eV (vk k) (σU⁻¹ y) = eV (vk (finRotate m k)) y := by
        intro k
        rw [hvk_rot k]
        have hiff : σU.symm y = vk k ↔ y = σU (vk k) := by
          constructor
          · intro h; rw [← h, σU.apply_symm_apply]
          · intro h; rw [h, σU.symm_apply_apply]
        change eV (vk k) (σU.symm y) = eV (σU (vk k)) y
        by_cases hy : y = σU (vk k)
        · subst hy
          have hsy : σU.symm (σU (vk k)) = vk k := σU.symm_apply_apply _
          simp [eV, hsy]
        · have hne : σU.symm y ≠ vk k := fun h => hy (hiff.mp h)
          simp [eV, hy, hne]
      rw [Finset.sum_congr rfl (fun k _ => hterm k)]
      exact Equiv.sum_comp (finRotate m) (fun k => eV (vk k) y)
    rw [h1, hsum, sub_self]
  -- Step 3: Minimal subnormal subgroup S containing gx
  let subSet : Set (Subgroup G) := { K : Subgroup G | IsSubnormal K ∧ gx ∈ K }
  have hfin_sub : subSet.Finite := Set.toFinite subSet
  let S : Subgroup G := hfin_sub.toFinset.inf id
  have hS_sub : IsSubnormal S := by
    have hinf_sub : ∀ s : Finset (Subgroup G), (∀ K ∈ s, IsSubnormal K) →
        IsSubnormal (s.inf id) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact IsSubnormal.top
      | @insert K s hK ih =>
        intro hall
        rw [Finset.inf_insert]
        exact isSubnormal_inf (hall K (Finset.mem_insert_self _ _))
          (ih fun L hL => hall L (Finset.mem_insert_of_mem hL))
    exact hinf_sub hfin_sub.toFinset (fun K hK => (hfin_sub.mem_toFinset.mp hK).1)
  have hgx_S : gx ∈ S := by
    have hinf_mem : ∀ s : Finset (Subgroup G), (∀ K ∈ s, gx ∈ K) → gx ∈ s.inf id := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; trivial
      | @insert K s hK ih =>
        intro hall
        rw [Finset.inf_insert]
        exact ⟨hall K (Finset.mem_insert_self _ _), ih fun L hL => hall L (Finset.mem_insert_of_mem hL)⟩
    exact hinf_mem hfin_sub.toFinset (fun K hK => (hfin_sub.mem_toFinset.mp hK).2)
  have hS_min : ∀ K : Subgroup G, IsSubnormal K → gx ∈ K → S ≤ K := by
    intro K hK hgxK
    exact Finset.inf_le (hfin_sub.mem_toFinset.mpr ⟨hK, hgxK⟩)
  -- Step 4: Show g_v ∈ (commutator S).map S.subtype
  have hgv_commS : g_v ∈ (commutator S).map S.subtype := by
    obtain ⟨r, hr⟩ := subnormal_iter_comm_mem hS_sub
    have hvk_S : ∀ k : Fin m,
        (SemidirectProduct.inl (SemidirectProduct.inr (vk k) : WreathUV W b c) : G) ∈ S := by
      intro k
      obtain ⟨h, _, hh_iter⟩ :=
        orbitDiff_iter_surj_on_ker_avg σV hm_pos hσV_ord hm_ne_b r (Multiplicative.toAdd (vk k))
          (hvk_avg0 k)
      have hiter_V : ∀ (n : ℕ) (f : W → ZMod b),
          (fun z => gx * z * gx⁻¹ * z⁻¹)^[n]
            (SemidirectProduct.inl (SemidirectProduct.inr (Multiplicative.ofAdd f) : WreathUV W b c) : G) =
          SemidirectProduct.inl (SemidirectProduct.inr
            (Multiplicative.ofAdd ((orbitDiff σV)^[n] f)) : WreathUV W b c) := by
        intro n
        induction n with
        | zero => intro f; rfl
        | succ n ihn =>
          intro f
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihn f]
          rw [sdp_comm_inr_inl]
          congr 1
          have hw : wActUV W b c x
              (SemidirectProduct.inr (Multiplicative.ofAdd ((orbitDiff σV)^[n] f))) =
              SemidirectProduct.inr (wActV W b x (Multiplicative.ofAdd ((orbitDiff σV)^[n] f))) := by
            apply SemidirectProduct.ext
            · change wActU W b c x 1 = 1; exact map_one _
            · rfl
          rw [hw, ← map_inv, ← map_mul]
          congr 1
          apply Multiplicative.toAdd.injective; funext y
          simp [wActV, orbitDiff, σV, sub_eq_add_neg]
      have hmem := hr gx hgx_S
        (SemidirectProduct.inl (SemidirectProduct.inr (Multiplicative.ofAdd h) : WreathUV W b c))
      rw [hiter_V r h, hh_iter, ofAdd_toAdd] at hmem
      exact hmem
    have hdiff_comm : ∀ k : Fin m,
        (SemidirectProduct.inl (SemidirectProduct.inl
          (Multiplicative.ofAdd (eV 1 - eV (vk k))) : WreathUV W b c) : G) ∈
        (commutator S).map S.subtype := by
      intro k
      let gv_k : G := SemidirectProduct.inl (SemidirectProduct.inr (vk k) : WreathUV W b c)
      have hgv_k_S : gv_k ∈ S := hvk_S k
      let τ : Equiv.Perm (WreathV W b) := Equiv.mulLeft (vk k)
      have hτ_pow : ∀ (n : ℕ) (y : WreathV W b), (τ ^ n) y = (vk k) ^ n * y := by
        intro n
        induction n with
        | zero => intro y; simp
        | succ n ihn => intro y; rw [pow_succ', Equiv.Perm.mul_apply, ihn, pow_succ', mul_assoc]; rfl
      have hτ_ord : τ ^ b = 1 := by
        apply Equiv.ext; intro y
        have hvkb : (vk k) ^ b = 1 := by
          apply Multiplicative.toAdd.injective; funext w
          rw [toAdd_pow]
          simp [nsmul_eq_mul]
        rw [hτ_pow b y, hvkb, one_mul]; rfl
      have hiter_U : ∀ (n : ℕ) (f : WreathV W b → ZMod c),
          (fun z => gv_k * z * gv_k⁻¹ * z⁻¹)^[n]
            (SemidirectProduct.inl (SemidirectProduct.inl (Multiplicative.ofAdd f) : WreathUV W b c) : G) =
          SemidirectProduct.inl (SemidirectProduct.inl
            (Multiplicative.ofAdd ((orbitDiff τ)^[n] f)) : WreathUV W b c) := by
        intro n
        induction n with
        | zero => intro f; rfl
        | succ n ihn =>
          intro f
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihn f]
          have hpull : gv_k * SemidirectProduct.inl (SemidirectProduct.inl (Multiplicative.ofAdd ((orbitDiff τ)^[n] f)) : WreathUV W b c) *
              gv_k⁻¹ * (SemidirectProduct.inl (SemidirectProduct.inl (Multiplicative.ofAdd ((orbitDiff τ)^[n] f)) : WreathUV W b c))⁻¹ =
              SemidirectProduct.inl
                ((SemidirectProduct.inr (vk k) : WreathUV W b c) *
                  SemidirectProduct.inl (Multiplicative.ofAdd ((orbitDiff τ)^[n] f)) *
                  (SemidirectProduct.inr (vk k))⁻¹ *
                  (SemidirectProduct.inl (Multiplicative.ofAdd ((orbitDiff τ)^[n] f)))⁻¹) := by
            simp only [gv_k, map_mul, map_inv]
          rw [hpull, sdp_comm_inr_inl]
          congr 2
          apply Multiplicative.toAdd.injective; funext y
          simp [uvAct, orbitDiff, τ, sub_eq_add_neg]
      have htarget_eq : eV 1 - eV (vk k) = orbitDiff τ (-(eV 1)) := by
        funext y
        change eV 1 y - eV (vk k) y = -(eV 1 ((vk k)⁻¹ * y)) - -(eV 1 y)
        by_cases hy : y = vk k
        · subst hy
          simp [eV]
          ring
        · have hne : (vk k)⁻¹ * y ≠ 1 := fun h => hy (inv_mul_eq_one.mp h).symm
          simp [eV, hy, hne]
      have havg0 : orbitAvg τ b (eV 1 - eV (vk k)) = 0 := by
        rw [htarget_eq]
        exact orbitAvg_orbitDiff τ hb_prime.pos hτ_ord _
      obtain ⟨h, _, hh_iter⟩ :=
        orbitDiff_iter_surj_on_ker_avg τ hb_prime.pos hτ_ord hb_ne_c (r + 1) (eV 1 - eV (vk k)) havg0
      let z_r : G := (fun z => gv_k * z * gv_k⁻¹ * z⁻¹)^[r]
        (SemidirectProduct.inl (SemidirectProduct.inl (Multiplicative.ofAdd h) : WreathUV W b c) : G)
      have hz_r_S : z_r ∈ S := hr gv_k hgv_k_S _
      let elem_comm : S :=
        (⟨gv_k, hgv_k_S⟩ : S) * ⟨z_r, hz_r_S⟩ * (⟨gv_k, hgv_k_S⟩ : S)⁻¹ * (⟨z_r, hz_r_S⟩ : S)⁻¹
      have hcomm_in : elem_comm ∈ commutator S :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top (⟨gv_k, hgv_k_S⟩ : S))
          (Subgroup.mem_top (⟨z_r, hz_r_S⟩ : S))
      refine ⟨elem_comm, hcomm_in, ?_⟩
      change gv_k * z_r * gv_k⁻¹ * z_r⁻¹ = _
      have hstep1 : gv_k * z_r * gv_k⁻¹ * z_r⁻¹ =
          (fun z => gv_k * z * gv_k⁻¹ * z⁻¹)^[r + 1]
            (SemidirectProduct.inl (SemidirectProduct.inl (Multiplicative.ofAdd h) : WreathUV W b c) : G) :=
        (Function.iterate_succ_apply' (fun z => gv_k * z * gv_k⁻¹ * z⁻¹) r _).symm
      rw [hstep1, hiter_U (r + 1) h, hh_iter]
    let inclU : WreathU W b c →* G :=
      (SemidirectProduct.inl (N := WreathUV W b c) (G := W) (φ := wActUV W b c)).comp
        (SemidirectProduct.inl (N := WreathU W b c) (G := WreathV W b) (φ := uvAct W b c))
    let C_U : Subgroup (WreathU W b c) := ((commutator S).map S.subtype).comap inclU
    have hsum_mem : (∏ k : Fin m, Multiplicative.ofAdd (eV 1 - eV (vk k))) ∈ C_U :=
      Subgroup.prod_mem C_U fun k _ => hdiff_comm k
    let invM : ℕ := ((m : ZMod c)⁻¹).val
    have hpow_mem : (∏ k : Fin m, Multiplicative.ofAdd (eV 1 - eV (vk k))) ^ invM ∈ C_U :=
      C_U.pow_mem hsum_mem invM
    have hu_eq : (∏ k : Fin m, Multiplicative.ofAdd (eV 1 - eV (vk k))) ^ invM = u := by
      apply Multiplicative.toAdd.injective
      funext y
      have hlhs : Multiplicative.toAdd
          ((∏ k : Fin m, Multiplicative.ofAdd (eV 1 - eV (vk k))) ^ invM) y =
          (m : ZMod c)⁻¹ * ∑ k : Fin m, (eV 1 y - eV (vk k) y) := by
        rw [toAdd_pow, toAdd_prod]
        change (invM • ∑ k : Fin m, (eV 1 - eV (vk k))) y = _
        simp only [Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, nsmul_eq_mul, invM,
          ZMod.natCast_zmod_val]
      rw [hlhs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hm_ne_c, one_mul]
      rfl
    rw [hu_eq] at hpow_mem
    exact hpow_mem
  have hgv_S : g_v ∈ S := by
    rcases hgv_commS with ⟨a, _, ha⟩
    exact ha ▸ a.2
  -- Step 5: For any subnormal J ≤ G, g_v * gx ∈ J → S ≤ J
  have hS_le_of_gv_gx : ∀ J : Subgroup G, IsSubnormal J → g_v * gx ∈ J → S ≤ J := by
    intro J hJ hmem
    by_contra hnotle
    let K : Subgroup S := J.subgroupOf S
    have hK_sub : IsSubnormal K := isSubnormal_subgroupOf hJ S
    have hK_ne_top : K ≠ ⊤ := by
      intro htop
      apply hnotle
      intro a haS
      have : (⟨a, haS⟩ : S) ∈ K := by rw [htop]; trivial
      exact this
    obtain ⟨M, hKM, hMne, hMnorm⟩ := exists_proper_normal_of_subnormal_ne_top hK_sub hK_ne_top
    have : Group.IsSolvable S := inferInstance
    have : Group.IsSolvable (S ⧸ M) := inferInstance
    have hQ_nt : Nontrivial (S ⧸ M) := by
      obtain ⟨s, hs⟩ : ∃ s : S, s ∉ M := by
        by_contra hall; push Not at hall
        exact hMne (eq_top_iff.mpr fun a _ => hall a)
      exact ⟨⟨QuotientGroup.mk s, 1, fun h => hs ((QuotientGroup.eq_one_iff s).mp h)⟩⟩
    have hcomm_ne_top : commutator (S ⧸ M) ≠ ⊤ := by
      intro htop
      obtain ⟨k, hk⟩ := (inferInstance : Group.IsSolvable (S ⧸ M)).solvable
      have hall_top : ∀ n : ℕ, derivedSeries (S ⧸ M) n = ⊤ := by
        intro n
        induction n with
        | zero => exact derivedSeries_zero _
        | succ n ihn =>
          rw [derivedSeries_succ, ihn]
          exact htop
      rw [hall_top k] at hk
      obtain ⟨q, hq⟩ := exists_ne (1 : S ⧸ M)
      have : q ∈ (⊥ : Subgroup (S ⧸ M)) := by rw [← hk]; trivial
      exact hq (Subgroup.mem_bot.mp this)
    let M' : Subgroup S := (commutator (S ⧸ M)).comap (QuotientGroup.mk' M)
    have hM'_norm : M'.Normal := (Subgroup.commutator_normal _ _).comap _
    have hM'_ne_top : M' ≠ ⊤ := by
      intro htop
      apply hcomm_ne_top
      rw [eq_top_iff]
      intro q _
      obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
      have hs : s ∈ M' := by rw [htop]; trivial
      exact hs
    have hcommS_le_M' : commutator S ≤ M' := by
      rw [← derivedSeries_one, ← Subgroup.map_le_iff_le_comap, ← derivedSeries_one]
      exact map_derivedSeries_le_derivedSeries (QuotientGroup.mk' M) 1
    have hK_le_M' : K ≤ M' := by
      intro a haK
      have haM : a ∈ M := hKM haK
      change QuotientGroup.mk (s := M) a ∈ commutator (S ⧸ M)
      rw [(QuotientGroup.eq_one_iff a).mpr haM]
      exact Subgroup.one_mem _
    have hgv_M' : (⟨g_v, hgv_S⟩ : S) ∈ M' := by
      rcases hgv_commS with ⟨a, ha_comm, ha_val⟩
      have heq : (⟨g_v, hgv_S⟩ : S) = a := Subtype.ext ha_val.symm
      rw [heq]
      exact hcommS_le_M' ha_comm
    have hgvgx_M' : (⟨g_v * gx, S.mul_mem hgv_S hgx_S⟩ : S) ∈ M' := hK_le_M' hmem
    have hgx_M' : (⟨gx, hgx_S⟩ : S) ∈ M' := by
      have heq : (⟨gx, hgx_S⟩ : S) = (⟨g_v, hgv_S⟩ : S)⁻¹ * ⟨g_v * gx, S.mul_mem hgv_S hgx_S⟩ := by
        apply Subtype.ext
        change gx = g_v⁻¹ * (g_v * gx)
        rw [inv_mul_cancel_left]
      rw [heq]
      exact M'.mul_mem (M'.inv_mem hgv_M') hgvgx_M'
    have hS_le_M'map : S ≤ M'.map S.subtype :=
      hS_min (M'.map S.subtype) (isSubnormal_map_subtype hS_sub hM'_norm) ⟨⟨gx, hgx_S⟩, hgx_M', rfl⟩
    apply hM'_ne_top
    rw [eq_top_iff]
    intro s _
    rcases hS_le_M'map s.2 with ⟨a, haM', ha_val⟩
    have : s = a := Subtype.ext ha_val.symm
    exact this ▸ haM'
  -- Step 6: Ind_J^G χ agrees on gx and g_v * gx for every subnormal J and χ : J →* ℂˣ
  have hind_eq : ∀ (J : Subgroup G) (χ : J →* ℂˣ), IsSubnormal J →
      indChar J χ gx = indChar J χ (g_v * gx) := by
    intro J χ hJ
    unfold indChar
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    let Jt : Subgroup G := J.map (MulAut.conj t).toMonoidHom
    have hJt_sub : IsSubnormal Jt := isSubnormal_conj hJ t
    have hmem_iff : ∀ g : G, t⁻¹ * g * t ∈ J ↔ g ∈ Jt := by
      intro g
      constructor
      · intro h
        refine ⟨t⁻¹ * g * t, h, ?_⟩
        change t * (t⁻¹ * g * t) * t⁻¹ = g
        calc t * (t⁻¹ * g * t) * t⁻¹
            = (t * t⁻¹) * g * (t * t⁻¹) := by simp only [mul_assoc]
          _ = g := by rw [mul_inv_cancel, one_mul, mul_one]
      · rintro ⟨a, ha, rfl⟩
        rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        have heq : t⁻¹ * (t * a * t⁻¹) * t = a := by
          calc t⁻¹ * (t * a * t⁻¹) * t
              = (t⁻¹ * t) * a * (t⁻¹ * t) := by simp only [mul_assoc]
            _ = a := by rw [inv_mul_cancel, one_mul, mul_one]
        rwa [heq]
    by_cases h1 : t⁻¹ * gx * t ∈ J
    · have hS_Jt : S ≤ Jt := hS_min Jt hJt_sub ((hmem_iff gx).mp h1)
      have hgv_Jt : g_v ∈ Jt := hS_Jt hgv_S
      have h2 : t⁻¹ * (g_v * gx) * t ∈ J := (hmem_iff (g_v * gx)).mpr (Jt.mul_mem hgv_Jt ((hmem_iff gx).mp h1))
      simp only [h1, h2, ↓reduceDIte]
      have hgv_conj_comm : (⟨t⁻¹ * g_v * t, (hmem_iff g_v).mpr hgv_Jt⟩ : J) ∈ commutator J := by
        let conjInv : S →* J :=
          { toFun := fun s => ⟨t⁻¹ * s.1 * t, (hmem_iff s.1).mpr (hS_Jt s.2)⟩
            map_one' := by
              apply Subtype.ext
              change t⁻¹ * 1 * t = 1
              rw [mul_one, inv_mul_cancel]
            map_mul' := fun s₁ s₂ => by
              apply Subtype.ext
              change t⁻¹ * (s₁.1 * s₂.1) * t = (t⁻¹ * s₁.1 * t) * (t⁻¹ * s₂.1 * t)
              simp only [mul_assoc, mul_inv_cancel_left] }
        rcases hgv_commS with ⟨a, ha_comm, ha_val⟩
        have hmem_map : conjInv a ∈ (commutator S).map conjInv := ⟨a, ha_comm, rfl⟩
        have hle : (commutator S).map conjInv ≤ commutator J := by
          rw [← derivedSeries_one, ← derivedSeries_one]
          exact map_derivedSeries_le_derivedSeries conjInv 1
        have heq : conjInv a = ⟨t⁻¹ * g_v * t, (hmem_iff g_v).mpr hgv_Jt⟩ := by
          apply Subtype.ext
          change t⁻¹ * a.1 * t = t⁻¹ * g_v * t
          have ha_eq : a.1 = g_v := ha_val
          rw [ha_eq]
        rw [← heq]
        exact hle hmem_map
      have hχ_kill : χ ⟨t⁻¹ * g_v * t, (hmem_iff g_v).mpr hgv_Jt⟩ = 1 := by
        have hcomm_le : commutator J ≤ χ.ker := by
          change ⁅(⊤ : Subgroup J), ⊤⁆ ≤ χ.ker
          rw [Subgroup.commutator_le]
          intro a _ b _
          rw [MonoidHom.mem_ker, map_commutatorElement]
          simp [commutatorElement_def]
        exact hcomm_le hgv_conj_comm
      have hsplit : (⟨t⁻¹ * (g_v * gx) * t, h2⟩ : J) =
          ⟨t⁻¹ * g_v * t, (hmem_iff g_v).mpr hgv_Jt⟩ * ⟨t⁻¹ * gx * t, h1⟩ := by
        apply Subtype.ext
        change t⁻¹ * (g_v * gx) * t = (t⁻¹ * g_v * t) * (t⁻¹ * gx * t)
        symm
        calc (t⁻¹ * g_v * t) * (t⁻¹ * gx * t)
            = t⁻¹ * g_v * (t * t⁻¹) * gx * t := by simp only [mul_assoc]
          _ = t⁻¹ * (g_v * gx) * t := by rw [mul_inv_cancel, mul_one]; simp only [mul_assoc]
      rw [hsplit, map_mul, hχ_kill, one_mul]
    · have h2 : t⁻¹ * (g_v * gx) * t ∉ J := by
        intro h2
        have hS_Jt : S ≤ Jt := hS_le_of_gv_gx Jt hJt_sub ((hmem_iff (g_v * gx)).mp h2)
        exact h1 ((hmem_iff gx).mpr (hS_Jt hgx_S))
      simp [h1, h2]
  -- Step 7: permChar (Δ.map inr) separates gx from g_v * gx
  have hperm_ne :
      permChar (Δ.map (SemidirectProduct.inr : W →* G)) gx ≠
      permChar (Δ.map (SemidirectProduct.inr : W →* G)) (g_v * gx) := by
    let H : Subgroup G := Δ.map (SemidirectProduct.inr : W →* G)
    have hnone : ∀ t : G, t⁻¹ * (g_v * gx) * t ∉ H := by
      rintro ⟨⟨u_t, v_t⟩, w_t⟩ ⟨y, _, hy⟩
      have hmul : (g_v * gx) * (⟨⟨u_t, v_t⟩, w_t⟩ : G) = ⟨⟨u_t, v_t⟩, w_t⟩ * SemidirectProduct.inr y := by
        have h1 : (⟨⟨u_t, v_t⟩, w_t⟩ : G)⁻¹ * (g_v * gx) * ⟨⟨u_t, v_t⟩, w_t⟩ =
            SemidirectProduct.inr y := hy.symm
        calc (g_v * gx) * (⟨⟨u_t, v_t⟩, w_t⟩ : G)
            = ⟨⟨u_t, v_t⟩, w_t⟩ * ((⟨⟨u_t, v_t⟩, w_t⟩ : G)⁻¹ * (g_v * gx) * ⟨⟨u_t, v_t⟩, w_t⟩) := by
              group
          _ = ⟨⟨u_t, v_t⟩, w_t⟩ * SemidirectProduct.inr y := by rw [h1]
      have hU_eq : u * wActU W b c x u_t = u_t := by
        have hL := congrArg (fun z : G => z.left.left) hmul
        have hlhs : ((g_v * gx) * (⟨⟨u_t, v_t⟩, w_t⟩ : G)).left.left = u * wActU W b c x u_t := by
          have hgvgx : g_v * gx = ⟨SemidirectProduct.inl u, x⟩ := by
            apply SemidirectProduct.ext
            · change (SemidirectProduct.inl u : WreathUV W b c) * wActUV W b c 1 1 = SemidirectProduct.inl u
              simp
            · change 1 * x = x; exact one_mul x
          rw [hgvgx]
          change ((SemidirectProduct.inl u : WreathUV W b c) * wActUV W b c x ⟨u_t, v_t⟩).left =
            u * wActU W b c x u_t
          change u * uvAct W b c 1 (wActU W b c x u_t) = u * wActU W b c x u_t
          simp
        have hrhs : ((⟨⟨u_t, v_t⟩, w_t⟩ : G) * SemidirectProduct.inr y).left.left = u_t := by
          change ((⟨u_t, v_t⟩ : WreathUV W b c) * wActUV W b c w_t 1).left = u_t
          simp
        rw [hlhs, hrhs] at hL
        exact hL
      have hu_diff : uAdd = orbitDiff σU (-(Multiplicative.toAdd u_t)) := by
        funext z
        have hz := congrFun (congrArg Multiplicative.toAdd hU_eq) z
        change uAdd z + Multiplicative.toAdd u_t (σU⁻¹ z) = Multiplicative.toAdd u_t z at hz
        change uAdd z = -(Multiplicative.toAdd u_t (σU⁻¹ z)) - -(Multiplicative.toAdd u_t z)
        linear_combination hz
      have havg_zero : orbitAvg σU m uAdd = 0 := by
        rw [hu_diff]
        exact orbitAvg_orbitDiff σU hm_pos hσU_ord _
      have havg_self : orbitAvg σU m uAdd = uAdd :=
        orbitAvg_eq_self_of_orbitDiff_eq_zero σU hm_ne_c uAdd hu_fixed
      rw [havg_self] at havg_zero
      exact hu_ne1 (Multiplicative.toAdd.injective havg_zero)
    have hperm_zero : permChar H (g_v * gx) = 0 := by
      unfold permChar indChar
      have hsum0 : (∑ t : G, if h : t⁻¹ * (g_v * gx) * t ∈ H then
          (((1 : H →* ℂˣ) ⟨t⁻¹ * (g_v * gx) * t, h⟩ : ℂˣ) : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun t _ => by simp [hnone t]
      rw [hsum0, mul_zero]
    have hperm_pos : permChar H gx ≠ 0 := by
      unfold permChar indChar
      have hH_ne0 : (Nat.card H : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.card_pos (α := H)).ne'
      apply mul_ne_zero (inv_ne_zero hH_ne0)
      have hcast : (∑ t : G, if h : t⁻¹ * gx * t ∈ H then
          (((1 : H →* ℂˣ) ⟨t⁻¹ * gx * t, h⟩ : ℂˣ) : ℂ) else 0) =
          (((Finset.univ.filter fun t : G => t⁻¹ * gx * t ∈ H).card : ℕ) : ℂ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : t⁻¹ * gx * t ∈ H <;> simp [ht]
      rw [hcast]
      have h1_mem : (1 : G) ∈ Finset.univ.filter fun t : G => t⁻¹ * gx * t ∈ H := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, inv_one, one_mul, mul_one]
        exact ⟨x, hxΔ, rfl⟩
      have hpos : 0 < (Finset.univ.filter fun t : G => t⁻¹ * gx * t ∈ H).card :=
        Finset.card_pos.mpr ⟨1, h1_mem⟩
      exact_mod_cast hpos.ne'
    rw [hperm_zero]
    exact hperm_pos
  -- Step 8: Linear functional Φ f = f gx - f (g_v * gx) separates permChar from the span
  refine ⟨⟨u, hu_ne1, hind_eq, hperm_ne⟩, ?_⟩
  intro hmem_span
  let Φ : (G → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => f gx - f (g_v * gx)
      map_add' := fun f₁ f₂ => by simp; ring
      map_smul' := fun c f => by simp [mul_sub] }
  have hle_ker : Submodule.span ℂ
      { f : G → ℂ | ∃ (J : Subgroup G) (χ : J →* ℂˣ), IsSubnormal J ∧ f = indChar J χ } ≤
      LinearMap.ker Φ := by
    rw [Submodule.span_le]
    rintro f ⟨J, χ, hJ, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact sub_eq_zero.mpr (hind_eq J χ hJ)
  have h0 : Φ (permChar (Δ.map (SemidirectProduct.inr : W →* G))) = 0 := hle_ker hmem_span
  exact hperm_ne (sub_eq_zero.mp h0)

end PermanentAutomorphy
