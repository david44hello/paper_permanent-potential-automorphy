-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PermanentAutomorphy.Core
import Mathlib.FieldTheory.Finite.GaloisField

public section

/-!
# Interface Inhabitation Witnesses

Concrete, complete inhabitation proofs demonstrating that every multi-step typed
external-theorem interface (`ThmAInput` through `CorHInput`) and their combined 8-tuple
are logically consistent and non-vacuously inhabited.
-/

namespace PermanentAutomorphy

private def witnessRealConj5 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5) where
  val := ![![(1 : ZMod 5), 0], ![0, -1]]
  inv := ![![(1 : ZMod 5), 0], ![0, -1]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide

private noncomputable def witnessThmA : ThmAInput where
  FieldType := PUnit
  IsTotallyReal := fun _ => True
  IsCM := fun _ => True
  maxTotallyReal := fun U => U
  maxTotallyReal_real := fun _ _ => trivial
  ContainsFB := fun _ => True
  containsFB_of_cm := fun _ _ _ => trivial
  CurveType := PUnit
  jInv := fun _ => 0
  excJ := {0}
  ResOutsideSmall := fun _ _ => True
  IsModular := fun _ _ => True
  HasStrongSym := fun _ _ _ => True
  symDeg := 5
  symDeg_ge := le_rfl
  sylowH := Classical.arbitrary _
  excPrime := 5
  excPrime_prime := ⟨by decide⟩
  excPrime_ge := le_rfl
  resImg := ⊤
  resImg_has_sl2 := le_top
  realConj := witnessRealConj5
  realConj_mem := trivial
  realConj_sq := by
    rw [sq]
    ext i j
    change (witnessRealConj5.1 * witnessRealConj5.1) i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) i j
    fin_cases i <;> fin_cases j <;> decide
  realConj_det := by
    rw [Matrix.det_fin_two]
    decide
  auxPrimeR := 3
  auxPrimeR_prime := by decide
  auxPrimeR_odd := by decide
  legendreLam := 3
  legendre_val1 := by decide
  tempS1 := 0
  tempS2 := 0
  tempS1_zero := by simp
  tempS2_zero := by simp
  temp_support_eq := rfl
  flhs_exceptional_dichotomy := fun _ _ => ⟨3, by decide, trivial⟩
  flhs_nonexceptional_modularity := fun _ _ _ _ _ _ => trivial
  exc_lifting_and_descent := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
  nt_sym_power_real := fun _ _ _ _ _ _ _ => trivial
  cm_quadratic_base_change := fun _ _ _ _ _ _ => trivial

private noncomputable def witnessThmB : ThmBInput where
  Overfield := PUnit
  SympLift := fun _ => PUnit
  OrdWitnessAtQ := fun _ => True
  CalabiYauAut := fun _ => True
  SteinbergOrdAtP := fun _ => True
  PolarizedAutOverCM := fun _ _ => True
  PolarizedAutomorphic := fun _ _ => True
  halfRankPred := 0
  coeffField := ZMod 7
  instField := @ZMod.instField 7 ⟨by decide⟩
  instFintype := inferInstance
  instDecEq := inferInstance
  char_ne_two := by
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    rw [ZMod.ringChar_zmod_n]
    decide
  card_gt_three := by decide
  resImg := ⊤
  resImg_has_sp := le_top
  inv_mem := trivial
  auxPrimeQ := 11
  auxPrimeQ_prime := ⟨by decide⟩
  auxPrimeQ_large := by decide
  ramIdx := fun _ => 1
  ramIdx_ne := fun _ => one_ne_zero
  symDeg := 5
  symDeg_ge := le_rfl
  sylowH := Classical.arbitrary _
  step1_ord_witness_at_q := fun _ _ => trivial
  step2_calabi_yau_lift := fun _ _ => trivial
  step3_steinberg_ord_at_p := fun _ _ _ => trivial
  step4_lift_over_cm := fun _ _ _ _ => trivial
  step5_solvable_descent := fun _ _ _ _ _ => trivial

private noncomputable def witnessThmC : ThmCInput where
  CMField := PUnit
  chosenPrimes := {3, 5}
  ramPrimes := fun _ => ∅
  ramBound := 0
  symBound := 2
  chosenPrimes_large := by decide
  chosen_prime := fun q hq => by
    fin_cases hq <;> exact ⟨by decide⟩
  quadField := fun q hq =>
    letI : Fact (Nat.Prime q) := by fin_cases hq <;> exact ⟨by decide⟩
    GaloisField q 2
  instQuadField := fun q hq =>
    letI : Fact (Nat.Prime q) := by fin_cases hq <;> exact ⟨by decide⟩
    inferInstance
  instQuadFintype := fun q hq =>
    letI : Fact (Nat.Prime q) := by fin_cases hq <;> exact ⟨by decide⟩
    Fintype.ofFinite (GaloisField q 2)
  instQuadAlg := fun q hq =>
    letI : Fact (Nat.Prime q) := by fin_cases hq <;> exact ⟨by decide⟩
    inferInstance
  quadCard := fun q hq => by
    have : Fact (Nat.Prime q) := by fin_cases hq <;> exact ⟨by decide⟩
    simpa [← Nat.card_eq_fintype_card] using GaloisField.card q 2 (by decide)
  brauerDF := 1
  brauerDL := 2
  brauerI := 1
  brauerI_pos := Nat.one_pos
  brauer_div := dvd_rfl
  brauer_inter := dvd_rfl
  symDeg := 5
  symDeg_ge := le_rfl
  sylowH := Classical.arbitrary _
  BaseWitnessAut := fun _ _ _ _ => True
  MiddleAut := fun _ _ _ _ => True
  TargetAutUpstairs := fun _ _ => True
  StrongRealization := fun _ _ => True
  step1_first_witness := fun _ _ _ _ _ _ _ _ _ => trivial
  step2_first_switch_at_p := fun _ _ _ _ _ _ _ _ _ _ => trivial
  step3_second_switch_at_q := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
  step4_untwist_and_descent := fun _ _ _ _ _ _ _ _ => trivial

private noncomputable def witnessThmD : ThmDInput where
  dimBound := 1
  primeA := 3
  primeB := 5
  primeA_prime := by decide
  primeB_prime := by decide
  primeA_odd := by decide
  primeB_odd := by decide
  primeA_ne_B := by decide
  primeA_gt := by decide
  primeB_gt := by decide
  stageDeg := fun _ => 10
  stageDeg_ge5 := fun _ => by decide
  stageDeg_large := fun _ => by decide
  stageSylow := fun _ => Classical.arbitrary _
  avoidNorm := fun _ => ⊤
  avoidNorm_normal := fun _ => inferInstance
  avoid_no_an := fun S _ ⟨H, φ, hsurj⟩ => by
    have hsub : Subsingleton ((∀ _ : S, Equiv.Perm (Fin 10)) ⧸ (⊤ : Subgroup _)) := by
      refine ⟨fun a b => ?_⟩
      induction a using QuotientGroup.induction_on with | H x =>
      induction b using QuotientGroup.induction_on with | H y =>
      rw [QuotientGroup.eq]
      trivial
    have hsubH : Subsingleton H := ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
    have hsubA : Subsingleton (alternatingGroup (Fin 10)) := by
      refine ⟨fun a b => ?_⟩
      rcases hsurj a with ⟨x, rfl⟩
      rcases hsurj b with ⟨y, rfl⟩
      rw [Subsingleton.elim x y]
    have hne : (⟨Equiv.swap (0 : Fin 10) 1 * Equiv.swap (0 : Fin 10) 2, by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
          Equiv.Perm.sign_swap (by decide)]
      decide⟩ : alternatingGroup (Fin 10)) ≠ 1 := by
      intro h
      have h0 : (Equiv.swap (0 : Fin 10) 1 * Equiv.swap (0 : Fin 10) 2) 0 = (0 : Fin 10) := by
        simpa using congrArg (fun σ : alternatingGroup (Fin 10) => σ.1 0) h
      revert h0
      decide
    exact hne (Subsingleton.elim _ _)
  finCoeffField := ZMod 2
  instCoeffField := @ZMod.instField 2 ⟨by decide⟩
  instCoeffFintype := inferInstance
  instCoeffDecEq := inferInstance
  stagePrimes := fun j => Finset.range (j + 2)
  stagePrimes_large := fun j => by simp
  CMOverfield := fun _ => PUnit
  ramPrimes := fun _ _ => ∅
  FiniteLevelDisjoint := fun _ => True
  CMLevelStrong := fun _ _ => True
  disjoint_from_sylow_sup := fun _ _ _ => trivial
  cm_level_from_pair := fun _ _ _ => trivial

private noncomputable def witnessThmE : ThmEInput where
  W := Multiplicative (ZMod 2)
  instGroupW := inferInstance
  instFintypeW := inferInstance
  instDecEqW := inferInstance
  solvW := inferInstance
  primeB := 3
  primeC := 5
  primeB_prime := ⟨by decide⟩
  primeC_prime := ⟨by decide⟩
  primeB_ne_C := by decide
  primeB_gt := by decide
  primeC_gt := by decide
  delta := ⊤
  xElem := Multiplicative.ofAdd (1 : ZMod 2)
  xElem_mem := trivial
  xElem_ne_one := by decide
  stepPrimes := []
  tower := jTowerBase
  primeChain := JPrimeChain.base
  baseField := ℚ
  instFieldBase := inferInstance
  ambientField := ℚ
  instFieldAmb := inferInstance
  instAlgAmb := Algebra.id ℚ
  fieldZ := ⊥
  fieldLStar := ⊥
  fieldLStar_fd := by
    change FiniteDimensional ℚ (⊥ : IntermediateField ℚ ℚ)
    infer_instance
  fieldLStar_galois := by
    change IsGalois ℚ (⊥ : IntermediateField ℚ ℚ)
    have hbot : (⊥ : IntermediateField ℚ ℚ) = ⊤ :=
      le_antisymm le_top (fun x _ => IntermediateField.algebraMap_mem _ x)
    rw [hbot]
    exact IsGalois.of_algEquiv (IntermediateField.topEquiv.symm)
  HasRealizationOn := fun _ => True
  realization_on_base_and_tower := fun _ _ => trivial

private def witnessThmF : ThmFInput where
  NativeCusp := PUnit
  HeckeLine := PUnit
  symDeg := 1
  IsDualNormTwist := fun _ _ => False
  HasFuncEqAndStripBounds := fun _ _ => True
  IsEntireAndExteriorUnit := fun _ _ => True
  HasTwoSimpleCompletedPoles := fun _ _ => True
  blockCount := 1
  multProfile := fun _ => 1
  poleOrderOne := by simp
  BlockIsSingleCusp := True
  BlockEntireAndExteriorUnit := True
  rs_func_eq := fun _ _ => trivial
  rs_entire_nondual := fun _ _ _ _ => trivial
  rs_two_poles_dual := fun _ _ _ _ => trivial
  block_cuspidality := fun _ _ => trivial
  block_entire_unit := fun _ => trivial

private noncomputable def witnessThmG : ThmGInput where
  resDeg := 1
  instNeZeroF := ⟨one_ne_zero⟩
  dimR := 1
  returnOp := 1
  baseField := ℚ
  instFieldBase := inferInstance
  ambientField := ℚ
  instFieldAmb := inferInstance
  instAlgAmb := Algebra.id ℚ
  towerT := ⊥
  galR := ⊥
  galR_fd := by
    change FiniteDimensional ℚ (⊥ : IntermediateField ℚ ℚ)
    infer_instance
  galR_galois := by
    change IsGalois ℚ (⊥ : IntermediateField ℚ ℚ)
    have hbot : (⊥ : IntermediateField ℚ ℚ) = ⊤ :=
      le_antisymm le_top (fun x _ => IntermediateField.algebraMap_mem _ x)
    rw [hbot]
    exact IsGalois.of_algEquiv (IntermediateField.topEquiv.symm)
  interX := ⊥
  interX_ge := le_rfl
  interX_le := le_sup_left
  groupS := PUnit
  groupJt := PUnit
  groupJ := PUnit
  instGroupS := inferInstance
  instGroupJt := inferInstance
  instGroupJ := inferInstance
  projPi := 1
  projQ := 1
  projQ_surj := fun _ => ⟨PUnit.unit, rfl⟩
  kerQ_central := fun _ _ _ => rfl
  weightDim := 1
  weightDim_pos := le_rfl
  repRho := 1
  repRhoT := 1
  centralChar := 1
  rhoT_central := fun _ => by simp
  proj_agree := fun _ _ _ => ⟨1, by simp⟩
  InducingTermComplete := fun _ => True
  IsElementary := fun _ => True
  elem_solvable := fun _ _ => inferInstance
  MeromorphicFuncEqExteriorUnit := True
  inducing_term_step := fun _ _ _ _ _ _ _ => trivial
  brauer_signed_assembly := fun _ => trivial

private noncomputable def witnessCorH : CorHInput where
  eta := (1 : ℝ) / 200
  eta_ne := by norm_num
  eta_small := by norm_num
  torusG := Multiplicative (ZMod 2)
  instGroupG := inferInstance
  degD := 1
  degD_pos := Nat.one_pos
  realT := 0
  logNorm := fun _ => 0
  logNorm_mul := fun _ _ => by ring
  heckeChi :=
    { toFun := fun g =>
        if Multiplicative.toAdd g = 0 then 1 else Units.mk0 (-1 : ℂ) (by norm_num)
      map_one' := by
        have h0 : Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 := rfl
        simp [h0]
      map_mul' := fun a b => by
        have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
          fin_cases z
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hz2 (Multiplicative.toAdd a) with ha | ha <;>
          rcases hz2 (Multiplicative.toAdd b) with hb | hb
        · simp [toAdd_mul, ha, hb]
        · simp [toAdd_mul, ha, hb]
        · simp [toAdd_mul, ha, hb]
        · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
          simp [toAdd_mul, ha, hb, h2]
          ext; norm_num }
  hecke_not_finite_norm := by
    rintro ⟨ψ, hψ1, hψeq⟩
    have h1 := hψeq (Multiplicative.ofAdd (1 : ZMod 2))
    have hψone : ψ (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := by
      simpa using hψ1 (Multiplicative.ofAdd (1 : ZMod 2))
    simp [hψone] at h1
    norm_num at h1
  LogDerivRegularAtOne := fun _ _ => True
  PrimeSumCancellation := fun _ _ => True
  JointSemicircleLaw := True
  thmG_log_deriv := fun _ _ _ => trivial
  wiener_ikehara := fun _ _ _ _ => trivial
  orthogonality_to_joint_law := fun _ _ _ => trivial

theorem nv_all_individual_inputs :
    Nonempty ThmAInput ∧ Nonempty ThmBInput ∧ Nonempty ThmCInput ∧ Nonempty ThmDInput ∧
    Nonempty ThmEInput ∧ Nonempty ThmFInput ∧ Nonempty ThmGInput ∧ Nonempty CorHInput :=
  ⟨⟨witnessThmA⟩, ⟨witnessThmB⟩, ⟨witnessThmC⟩, ⟨witnessThmD⟩,
   ⟨witnessThmE⟩, ⟨witnessThmF⟩, ⟨witnessThmG⟩, ⟨witnessCorH⟩⟩

theorem nv_joint_all_inputs :
    Nonempty (ThmAInput × ThmBInput × ThmCInput × ThmDInput ×
      ThmEInput × ThmFInput × ThmGInput × CorHInput) :=
  ⟨(witnessThmA, witnessThmB, witnessThmC, witnessThmD,
    witnessThmE, witnessThmF, witnessThmG, witnessCorH)⟩

end PermanentAutomorphy
