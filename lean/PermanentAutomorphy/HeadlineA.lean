-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PermanentAutomorphy.Sections25

public section

/-!
# Conditional Headline Deductions (Theorems A and B)

Multi-step conditional deductions for Theorems A and B (P1 §§1.1, 4–5), chaining the
unconditional core engines (`lem_2_1`, `lem_3_2`, `lem_3_3`, `lem_4_1`, `thm_5_1`, `lem_5_1`,
`lem_5_4`) with the separated external literature steps in `ThmAInput` and `ThmBInput`.
-/

namespace PermanentAutomorphy

theorem thm_A_permanent_potential_automorphy_totally_real (inp : ThmAInput) :
    (∀ (U : inp.FieldType), (inp.IsTotallyReal U ∨ inp.IsCM U) → inp.ContainsFB U →
      ∀ (E : inp.CurveType) (m : ℕ), 1 ≤ m → inp.HasStrongSym E m U) ∧
    (∀ (U : inp.FieldType), (inp.IsTotallyReal U ∨ inp.IsCM U) →
      ∀ (E : inp.CurveType), inp.jInv E ∉ inp.excJ →
        ∀ (m : ℕ), 1 ≤ m → inp.HasStrongSym E m U) := by
  have hS_eq : inp.tempS1 = inp.tempS2 :=
    lem_2_1_weil_string_recovery_and_archimedean.{0, 0}.2.1 inp.tempS1 inp.tempS2
      inp.tempS1_zero inp.tempS2_zero inp.temp_support_eq
  have hsylow := lem_3_2_sylow2_odd_corefree_solvable inp.symDeg_ge inp.sylowH
  have hleg := lem_3_3_legendre_auxiliary_curve.1 inp.auxPrimeR inp.legendreLam
    inp.auxPrimeR_prime inp.auxPrimeR_odd inp.legendre_val1.1 inp.legendre_val1.2
  have : Fact (Nat.Prime inp.excPrime) := inp.excPrime_prime
  have hp2 : inp.excPrime ≠ 2 := by have := inp.excPrime_ge; omega
  have hsl2_persist :
      sl2InGL2 (ZMod inp.excPrime) ≤ conjProdSubgroup inp.resImg inp.realConj :=
    lem_4_1_real_conjugation_sl2_persistence.{0, 0}.2.2.1 inp.excPrime hp2 inp.resImg inp.realConj
      inp.resImg_has_sl2 inp.realConj_mem inp.realConj_sq inp.realConj_det
  have hsl2_perf :
      ⁅sl2InGL2 (ZMod inp.excPrime), sl2InGL2 (ZMod inp.excPrime)⁆ =
        sl2InGL2 (ZMod inp.excPrime) :=
    lem_4_1_real_conjugation_sl2_persistence.{0, 0}.2.2.2 inp.excPrime inp.excPrime_ge
  have hnonexc_real : ∀ (E : inp.CurveType), inp.jInv E ∉ inp.excJ →
      ∀ (U : inp.FieldType), inp.IsTotallyReal U →
      ∀ (m : ℕ), 1 ≤ m → inp.HasStrongSym E m U := by
    intro E hE U hU m hm
    rcases inp.flhs_exceptional_dichotomy E hE with ⟨p, hp, hres⟩
    have hmod := inp.flhs_nonexceptional_modularity E p hp hres U hU
    exact inp.nt_sym_power_real hS_eq E U hU hmod m hm
  have hnonexc_all : ∀ (U : inp.FieldType), (inp.IsTotallyReal U ∨ inp.IsCM U) →
      ∀ (E : inp.CurveType), inp.jInv E ∉ inp.excJ →
      ∀ (m : ℕ), 1 ≤ m → inp.HasStrongSym E m U := by
    intro U hU E hE m hm
    rcases hU with hreal | hcm
    · exact hnonexc_real E hE U hreal m hm
    · exact inp.cm_quadratic_base_change E U m hcm hm
        (hnonexc_real E hE (inp.maxTotallyReal U) (inp.maxTotallyReal_real U hcm) m hm)
  refine ⟨?_, hnonexc_all⟩
  intro U hU hFB E m hm
  by_cases hE : inp.jInv E ∈ inp.excJ
  · have hreal_exc : ∀ (V : inp.FieldType), inp.IsTotallyReal V → inp.ContainsFB V →
        inp.HasStrongSym E m V := by
      intro V hV hVFB
      have hmod := inp.exc_lifting_and_descent hsylow.1 hsylow.2.1 hsylow.2.2.1
        hsl2_persist hsl2_perf hleg E hE V hV hVFB
      exact inp.nt_sym_power_real hS_eq E V hV hmod m hm
    rcases hU with hreal | hcm
    · exact hreal_exc U hreal hFB
    · exact inp.cm_quadratic_base_change E U m hcm hm
        (hreal_exc (inp.maxTotallyReal U) (inp.maxTotallyReal_real U hcm)
          (inp.containsFB_of_cm U hcm hFB))
  · exact hnonexc_all U hU E hE m hm

theorem thm_B_uniform_even_rank_symplectic_lifting (inp : ThmBInput) :
    ∀ (U : inp.Overfield) (r : inp.SympLift U), inp.PolarizedAutomorphic U r := by
  let _ := inp.instField
  let _ := inp.instFintype
  let _ := inp.instDecEq
  let _ := inp.auxPrimeQ_prime
  have hsp := thm_5_1_symplectic_persistence_transvections_perfect
    (m := inp.halfRankPred + 1) (Nat.succ_pos _) (k := inp.coeffField)
    inp.char_ne_two inp.card_gt_three
  have hsp_pair :
      spInGL (inp.halfRankPred + 1) inp.coeffField ≤
        conjProdSubgroup inp.resImg (sympInvolution (inp.halfRankPred + 1) inp.coeffField) ∧
      ⁅spInGL (inp.halfRankPred + 1) inp.coeffField,
        spInGL (inp.halfRankPred + 1) inp.coeffField⁆ =
        spInGL (inp.halfRankPred + 1) inp.coeffField :=
    ⟨hsp.2.2.1 inp.resImg inp.resImg_has_sp inp.inv_mem, hsp.2.2.2.1⟩
  have hsym := lem_5_1_sym_power_irreducible_and_alternating
    (k := inp.halfRankPred) (q := inp.auxPrimeQ) inp.auxPrimeQ_large (K := ZMod inp.auxPrimeQ)
  have hsylow := lem_3_2_sylow2_odd_corefree_solvable inp.symDeg_ge inp.sylowH
  intro U r
  have h1 : inp.OrdWitnessAtQ U := inp.step1_ord_witness_at_q ⟨hsym.2.1, hsym.2.2.1⟩ U
  have h2 : inp.CalabiYauAut U := inp.step2_calabi_yau_lift U h1
  have hjord := lem_5_4_unipotent_block_and_unit_twist.1 (K := ℚ)
    (2 * (inp.halfRankPred + 1)) (inp.ramIdx U) (by omega) (inp.ramIdx_ne U)
  have h3 : inp.SteinbergOrdAtP U := inp.step3_steinberg_ord_at_p U h2 ⟨hjord.1, hjord.2.1⟩
  have h4 : inp.PolarizedAutOverCM U r := inp.step4_lift_over_cm hsp_pair U r h3
  exact inp.step5_solvable_descent hsylow.1 hsylow.2.2.1 U r h4

end PermanentAutomorphy
