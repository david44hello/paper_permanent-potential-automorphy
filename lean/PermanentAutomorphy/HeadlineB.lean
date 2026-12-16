-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PermanentAutomorphy.Sections25
public import PermanentAutomorphy.Sections69

public section

/-!
# Conditional Headline Deductions (Theorems C–G and Corollary H)

Multi-step conditional deductions for Theorems C, D, E, F, G, and Corollary H (P1 §§1.2, 6–7 and P2 §§1–4),
chaining the unconditional core engines (`lem_3_2`, `lem_6_1_6_3`, `thm_7_1`, `lem_7_1`,
`thm_8_1`, `thm_8_1_8_2`, `thm_8_3`, `lem_8_4_8_5`, `thm_9_1_9_2`, `thm_9_3`) with the
separated external literature steps in `ThmCInput` through `CorHInput`.
-/

namespace PermanentAutomorphy

theorem thm_C_two_prime_stability_cm_fields (inp : ThmCInput) :
    ∀ (U : inp.CMField), (inp.chosenPrimes ∩ inp.ramPrimes U).card ≤ inp.ramBound →
      ∀ m : ℕ, 1 ≤ m → m ≤ inp.symBound → inp.StrongRealization U m := by
  have hbrauer : 2 ∣ (inp.brauerDL / inp.brauerI) :=
    lem_6_1_6_3_brauer_parity_and_quad_centralizer.{0, 0}.1
      inp.brauerDF inp.brauerDL inp.brauerI inp.brauerI_pos inp.brauer_div inp.brauer_inter
  have hsylow := lem_3_2_sylow2_odd_corefree_solvable inp.symDeg_ge inp.sylowH
  intro U hram m hm1 hmm0
  rcases lem_6_1_6_3_brauer_parity_and_quad_centralizer.{0, 0}.2.2.1
      inp.chosenPrimes (inp.ramPrimes U) inp.ramBound inp.chosenPrimes_large hram with
    ⟨p, hp, q, hq, hpq⟩
  have hqP : q ∈ inp.chosenPrimes := (Finset.mem_sdiff.mp hq).1
  let _ := inp.chosen_prime q hqP
  let _ := inp.instQuadField q hqP
  let _ := inp.instQuadFintype q hqP
  let _ := inp.instQuadAlg q hqP
  have hquad := lem_6_1_6_3_brauer_parity_and_quad_centralizer.{0, 0}.2.1
    q (K := inp.quadField q hqP) (inp.quadCard q hqP)
  have h1 := inp.step1_first_witness U p q hp hq hpq m hm1 hmm0
  have h2 := inp.step2_first_switch_at_p U p q hp hq hpq m hm1 hmm0 h1
  have h3 := inp.step3_second_switch_at_q U p q hp hq hpq hquad m hm1 hmm0 h2
  exact inp.step4_untwist_and_descent hbrauer hsylow.1 hsylow.2.2.1 U m hm1 hmm0 h3

theorem thm_D_universal_totally_real_tower (inp : ThmDInput) :
    (∀ S : Finset ℕ, inp.FiniteLevelDisjoint S) ∧
    (∀ (j : ℕ) (U : inp.CMOverfield j),
      (inp.stagePrimes j ∩ inp.ramPrimes j U).card ≤ j → inp.CMLevelStrong j U) := by
  constructor
  · intro S
    let _ := inp.instCoeffField
    let _ := inp.instCoeffFintype
    let _ := inp.instCoeffDecEq
    have hnosec : ∀ j : S, NoSection (alternatingGroup (Fin (inp.stageDeg j.1)))
        (Matrix.GeneralLinearGroup (Fin inp.dimBound) inp.finCoeffField) := fun j =>
      thm_7_1_an_section_exclusion_gld.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.1
        inp.dimBound inp.primeA inp.primeB (inp.stageDeg j.1)
        inp.primeA_prime inp.primeB_prime inp.primeA_odd inp.primeB_odd inp.primeA_ne_B
        inp.primeA_gt inp.primeB_gt (inp.stageDeg_large j.1)
    have : (inp.avoidNorm S).Normal := inp.avoidNorm_normal S
    have hsup := lem_7_1_sylow_compositum_disjoint
      (fun j : S => inp.stageDeg j.1)
      (fun j => inp.stageDeg_ge5 j.1)
      (fun j => inp.stageSylow j.1)
      (inp.avoidNorm S)
      (inp.avoid_no_an S)
    exact inp.disjoint_from_sylow_sup S hnosec hsup
  · intro j U hram
    exact inp.cm_level_from_pair j U
      (lem_6_1_6_3_brauer_parity_and_quad_centralizer.{0, 0}.2.2.1
        (inp.stagePrimes j) (inp.ramPrimes j U) j (inp.stagePrimes_large j) hram)

private lemma jPrimeChain_props {ps : List ℕ} {T : JTower} (hch : JPrimeChain ps T) :
    HasExactFittingHeight T.carrier (ps.length + 1) ∧
    T.height = ps.length + 1 ∧
    Subgroup.normalClosure ({T.involution} : Set T.carrier) = ⊤ := by
  induction hch with
  | base =>
    exact ⟨thm_8_1_8_2_fitting_height_jh_and_q.2.1.1, rfl,
      thm_8_1_8_2_fitting_height_jh_and_q.2.1.2⟩
  | @step ps T p hp _ hcard2 hcardp ih =>
    have : Fact (Nat.Prime p) := hp
    have hstep := thm_8_1_8_2_fitting_height_jh_and_q.1 T p hcard2 hcardp
      (ih.2.1 ▸ ih.1) ih.2.2
    refine ⟨?_, ?_, hstep.2⟩
    · simpa [ih.2.1] using hstep.1
    · change T.height + 1 = ps.length + 1 + 1
      omega

theorem thm_E_nonnormal_solvable_obstructions (inp : ThmEInput) :
    (letI := inp.instGroupW; letI := inp.instFintypeW; letI := inp.instDecEqW;
      letI := inp.primeB_prime; letI := inp.primeC_prime;
      letI : NeZero inp.primeB := ⟨inp.primeB_prime.out.ne_zero⟩;
      letI : NeZero inp.primeC := ⟨inp.primeC_prime.out.ne_zero⟩;
      Group.IsSolvable (WreathG inp.W inp.primeB inp.primeC) ∧
      (∀ D : Subgroup inp.W,
        IsSubnormal (D.map (SemidirectProduct.inr : inp.W →* WreathG inp.W inp.primeB inp.primeC)) →
        D = ⊥) ∧
      permChar (inp.delta.map SemidirectProduct.inr) ∉
        Submodule.span ℂ
          { f : WreathG inp.W inp.primeB inp.primeC → ℂ |
              ∃ (J : Subgroup (WreathG inp.W inp.primeB inp.primeC)) (χ : J →* ℂˣ),
                IsSubnormal J ∧ f = indChar J χ }) ∧
    (HasExactFittingHeight inp.tower.carrier (inp.stepPrimes.length + 1) ∧
      let I : Subgroup (QGroup inp.tower.carrier) :=
        (Subgroup.prod (⊤ : Subgroup inp.tower.carrier) (⊥ : Subgroup inp.tower.carrier)).map
          SemidirectProduct.inl
      IsSubnormal I ∧ normalCore I = ⊥) ∧
    (letI := inp.instFieldBase; letI := inp.instFieldAmb; letI := inp.instAlgAmb;
      ∀ Y : IntermediateField inp.baseField inp.ambientField,
        inp.fieldZ ≤ Y → Y ≤ inp.fieldZ ⊔ inp.fieldLStar → inp.HasRealizationOn Y) := by
  refine ⟨?_, ?_, ?_⟩
  · let _ := inp.instGroupW
    let _ := inp.instFintypeW
    let _ := inp.instDecEqW
    have := inp.solvW
    have := inp.primeB_prime
    have := inp.primeC_prime
    have hw := thm_8_1_wreath_no_subnormal_delta (W := inp.W) inp.primeB inp.primeC
    have hch := thm_8_3_subnormal_character_obstruction (W := inp.W) inp.primeB inp.primeC
      inp.primeB_ne_C inp.primeB_gt inp.primeC_gt inp.delta inp.xElem inp.xElem_mem inp.xElem_ne_one
    exact ⟨hw.1 inp.solvW, hw.2 inp.primeB_prime.out inp.primeB_gt, hch.2⟩
  · have hjp := jPrimeChain_props inp.primeChain
    have hq := thm_8_1_8_2_fitting_height_jh_and_q.2.2 inp.tower hjp.2.2
    exact ⟨hjp.1, hq.1, hq.2.1⟩
  · let _ := inp.instFieldBase
    let _ := inp.instFieldAmb
    let _ := inp.instAlgAmb
    have := inp.fieldLStar_fd
    have := inp.fieldLStar_galois
    intro Y hZY hYL
    have hdecomp := lem_8_4_8_5_block_transitivity_and_interval.{0, 0, 0, 0}.2
      inp.fieldZ inp.fieldLStar Y hZY hYL
    rw [hdecomp]
    exact inp.realization_on_base_and_tower (inp.fieldLStar ⊓ Y) inf_le_left

theorem thm_F_completed_native_rankin_selberg (inp : ThmFInput) :
    (∀ (Θ : inp.NativeCusp) (ξ : inp.HeckeLine),
      inp.HasFuncEqAndStripBounds Θ ξ ∧
      (¬ inp.IsDualNormTwist Θ ξ → inp.IsEntireAndExteriorUnit Θ ξ) ∧
      (inp.IsDualNormTwist Θ ξ → inp.HasTwoSimpleCompletedPoles Θ ξ)) ∧
    inp.BlockIsSingleCusp ∧
    inp.BlockEntireAndExteriorUnit := by
  have hblock : inp.BlockIsSingleCusp :=
    inp.block_cuspidality
      (thm_9_1_9_2_clebsch_gordan_brauer_cycle.{0, 0, 0, 0}.1.1 inp.symDeg)
      (thm_9_1_9_2_clebsch_gordan_brauer_cycle.{0, 0, 0, 0}.1.2.2 inp.multProfile inp.poleOrderOne)
  refine ⟨fun Θ ξ => ?_, hblock, inp.block_entire_unit hblock⟩
  have hfe := inp.rs_func_eq Θ ξ
  exact ⟨hfe, inp.rs_entire_nondual Θ ξ hfe, inp.rs_two_poles_dual Θ ξ hfe⟩

theorem thm_G_descended_completed_functional_equations (inp : ThmGInput) :
    inp.interX = inp.towerT ⊔ (inp.galR ⊓ inp.interX) ∧
    inp.MeromorphicFuncEqExteriorUnit := by
  let _ := inp.instFieldBase
  let _ := inp.instFieldAmb
  let _ := inp.instAlgAmb
  have := inp.galR_fd
  have := inp.galR_galois
  have hdecomp := lem_8_4_8_5_block_transitivity_and_interval.{0, 0, 0, 0}.2
    inp.towerT inp.galR inp.interX inp.interX_ge inp.interX_le
  let _ := inp.instNeZeroF
  have hdet := thm_9_1_9_2_clebsch_gordan_brauer_cycle.{0, 0, 0, 0}.2.2
    (f := inp.resDeg) inp.returnOp
  refine ⟨hdecomp, inp.brauer_signed_assembly fun E hE lam hlam => ?_⟩
  let _ := inp.instGroupS
  let _ := inp.instGroupJt
  let _ := inp.instGroupJ
  have hbrauer := thm_9_1_9_2_clebsch_gordan_brauer_cycle.{0, 0, 0, 0}.2.1
    inp.projPi inp.projQ inp.projQ_surj inp.kerQ_central inp.weightDim_pos
    inp.repRho inp.repRhoT inp.centralChar inp.rhoT_central inp.proj_agree E lam hlam
  exact inp.inducing_term_step hdecomp hdet E hE lam hlam hbrauer

theorem cor_H_joint_sato_tate_profinite_classes (inp : CorHInput) :
    inp.JointSemicircleLaw ∧
    (∀ x₁ x₂ x₃ : ℝ, |x₁| ≤ 2 → |x₂| ≤ 2 → |x₃| ≤ 2 →
      0 < 1 + inp.eta * chebC 4 x₁ * chebC 4 x₂ * chebC 4 x₃) ∧
    perturbedTripleMoment inp.eta 0 0 0 = 1 ∧
    (∀ m₁ m₂ m₃ : ℕ, IsAllowedTriple m₁ m₂ m₃ → (m₁, m₂, m₃) ≠ (0, 0, 0) →
      perturbedTripleMoment inp.eta m₁ m₂ m₃ = 0) ∧
    perturbedTripleMoment inp.eta 4 4 4 ≠ 0 := by
  let _ := inp.instGroupG
  have hcancel : ∀ m₁ m₂ : ℕ, (m₁, m₂) ≠ (0, 0) → inp.PrimeSumCancellation m₁ m₂ :=
    fun m₁ m₂ hne => inp.wiener_ikehara m₁ m₂ hne (inp.thmG_log_deriv m₁ m₂ hne)
  have horth := thm_9_3_chebyshev_orthonormality_and_counterexample.{0}.1.2
  have hnot_pow : ¬ ∀ g : inp.torusG, (inp.heckeChi g : ℂ) ^ inp.degD =
      Complex.exp (Complex.I * ((inp.realT : ℂ) * (inp.logNorm g : ℂ))) :=
    fun hpow => inp.hecke_not_finite_norm
      (thm_9_3_chebyshev_orthonormality_and_counterexample.{0}.2.2
        inp.heckeChi inp.logNorm inp.logNorm_mul inp.degD inp.realT inp.degD_pos hpow)
  have hlaw := inp.orthogonality_to_joint_law hcancel horth hnot_pow
  have hpos : ∀ x₁ x₂ x₃ : ℝ, |x₁| ≤ 2 → |x₂| ≤ 2 → |x₃| ≤ 2 →
      0 < 1 + inp.eta * chebC 4 x₁ * chebC 4 x₂ * chebC 4 x₃ :=
    fun x₁ x₂ x₃ hx₁ hx₂ hx₃ =>
      thm_9_3_chebyshev_orthonormality_and_counterexample.{0}.2.1.2.1
        inp.eta x₁ x₂ x₃ inp.eta_small hx₁ hx₂ hx₃
  have hmom := thm_9_3_chebyshev_orthonormality_and_counterexample.{0}.2.1.2.2.2 inp.eta
  exact ⟨hlaw, hpos, hmom.1, hmom.2.1, by rw [hmom.2.2]; exact inp.eta_ne⟩

end PermanentAutomorphy
