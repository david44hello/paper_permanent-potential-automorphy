-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PermanentAutomorphy.Core
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic

public section

/-!
# Unconditional Core Engines (§§2–3)

Complete proofs of `lem_2_1_weil_string_recovery_and_archimedean`,
`lem_2_2_cyclic_descent_and_tempered_sym_power`,
`lem_3_1_monodromy_sn_generation_and_pencil`,
`lem_3_2_sylow2_odd_corefree_solvable`, and
`lem_3_3_legendre_auxiliary_curve`.
-/

namespace PermanentAutomorphy

open scoped BigOperators Polynomial

/-! ### Helper Lemmas for Lemma 2.1 -/

private lemma block_center_zero_of_halfInt {τ : Type*} (b : UGBlock τ)
    (h : ∀ x ∈ b.supportMult, IsHalfInt x.2) : b.center = 0 := by
  have h0 : (b.unitaryType, b.center + ((b.len : ℝ) - 1) / 2 - (0 : ℕ)) ∈ b.supportMult := by
    unfold UGBlock.supportMult
    exact Multiset.mem_map.mpr ⟨0, Multiset.mem_range.mpr b.len_pos, rfl⟩
  rcases h _ h0 with ⟨k, hk⟩
  simp only [Nat.cast_zero, sub_zero] at hk
  have h2 : 2 * b.center = ((k - ((b.len : ℤ) - 1) : ℤ) : ℝ) := by
    push_cast
    linarith
  have hlt : |((k - ((b.len : ℤ) - 1) : ℤ) : ℝ)| < 1 := by
    rw [← h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [b.center_bound]
  have hint : |k - ((b.len : ℤ) - 1)| < 1 := by
    exact_mod_cast hlt
  have hzero : k - ((b.len : ℤ) - 1) = 0 := by
    have ⟨h1, h2⟩ := abs_lt.mp hint
    omega
  have h2z : 2 * b.center = 0 := by
    rw [h2, hzero]
    simp
  linarith

private lemma ugBlock_ext {τ : Type*} {b₁ b₂ : UGBlock τ}
    (ht : b₁.unitaryType = b₂.unitaryType) (hl : b₁.len = b₂.len) (hc : b₁.center = b₂.center) :
    b₁ = b₂ := by
  cases b₁; cases b₂
  simp only at ht hl hc
  subst ht; subst hl; subst hc
  rfl

private lemma mem_supportMult_le_top {τ : Type*} {b : UGBlock τ} (hb : b.center = 0)
    {x : τ × ℝ} (hx : x ∈ b.supportMult) :
    x.1 = b.unitaryType ∧ x.2 ≤ ((b.len : ℝ) - 1) / 2 := by
  unfold UGBlock.supportMult at hx
  rcases Multiset.mem_map.mp hx with ⟨j, hj, rfl⟩
  refine ⟨rfl, ?_⟩
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

private lemma top_mem_supportMult {τ : Type*} {b : UGBlock τ} (hb : b.center = 0) :
    (b.unitaryType, ((b.len : ℝ) - 1) / 2) ∈ b.supportMult := by
  unfold UGBlock.supportMult
  refine Multiset.mem_map.mpr ⟨0, Multiset.mem_range.mpr b.len_pos, ?_⟩
  simp [hb]

private lemma totalSupport_cons {τ : Type*} (b : UGBlock τ) (S : Multiset (UGBlock τ)) :
    totalSupport (b ::ₘ S) = b.supportMult + totalSupport S := by
  simp [totalSupport]

private lemma mem_totalSupport_iff {τ : Type*} {S : Multiset (UGBlock τ)} {x : τ × ℝ} :
    x ∈ totalSupport S ↔ ∃ b ∈ S, x ∈ b.supportMult := by
  simp [totalSupport]

private lemma totalSupport_injective_tempered {τ : Type*} :
    ∀ (n : ℕ) (S₁ S₂ : Multiset (UGBlock τ)),
      Multiset.card S₁ = n →
      (∀ b ∈ S₁, b.center = 0) → (∀ b ∈ S₂, b.center = 0) →
      totalSupport S₁ = totalSupport S₂ → S₁ = S₂ := by
  intro n
  induction n with
  | zero =>
    intro S₁ S₂ hcard _ h2 hsupp
    have hS1 : S₁ = 0 := Multiset.card_eq_zero.mp hcard
    subst hS1
    by_contra hne
    rcases Multiset.exists_mem_of_ne_zero (Ne.symm hne) with ⟨b, hb⟩
    have hmem : (b.unitaryType, ((b.len : ℝ) - 1) / 2) ∈ totalSupport S₂ :=
      mem_totalSupport_iff.mpr ⟨b, hb, top_mem_supportMult (h2 b hb)⟩
    rw [← hsupp] at hmem
    simp [totalSupport] at hmem
  | succ k ih =>
    intro S₁ S₂ hcard h1 h2 hsupp
    classical
    have hne1 : S₁.toFinset.Nonempty := by
      rcases Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Multiset.card S₁) with ⟨b, hb⟩
      exact ⟨b, Multiset.mem_toFinset.mpr hb⟩
    rcases Finset.exists_max_image S₁.toFinset UGBlock.len hne1 with ⟨b₁, hb₁_fin, hb₁_max⟩
    have hb₁ : b₁ ∈ S₁ := Multiset.mem_toFinset.mp hb₁_fin
    have htop1 : (b₁.unitaryType, ((b₁.len : ℝ) - 1) / 2) ∈ totalSupport S₂ := by
      rw [← hsupp]
      exact mem_totalSupport_iff.mpr ⟨b₁, hb₁, top_mem_supportMult (h1 b₁ hb₁)⟩
    rcases mem_totalSupport_iff.mp htop1 with ⟨b₂, hb₂, hmem₂⟩
    have ⟨hteq, hle12⟩ := mem_supportMult_le_top (h2 b₂ hb₂) hmem₂
    have hlen_le : b₁.len ≤ b₂.len := by
      have : (b₁.len : ℝ) ≤ (b₂.len : ℝ) := by linarith
      exact_mod_cast this
    have htop2 : (b₂.unitaryType, ((b₂.len : ℝ) - 1) / 2) ∈ totalSupport S₁ := by
      rw [hsupp]
      exact mem_totalSupport_iff.mpr ⟨b₂, hb₂, top_mem_supportMult (h2 b₂ hb₂)⟩
    rcases mem_totalSupport_iff.mp htop2 with ⟨b₃, hb₃, hmem₃⟩
    have ⟨_, hle23⟩ := mem_supportMult_le_top (h1 b₃ hb₃) hmem₃
    have hlen_le23 : b₂.len ≤ b₃.len := by
      have : (b₂.len : ℝ) ≤ (b₃.len : ℝ) := by linarith
      exact_mod_cast this
    have hlen_le31 : b₃.len ≤ b₁.len := hb₁_max b₃ (Multiset.mem_toFinset.mpr hb₃)
    have hlen_eq : b₁.len = b₂.len := le_antisymm hlen_le (le_trans hlen_le23 hlen_le31)
    have hb_eq : b₁ = b₂ :=
      ugBlock_ext hteq hlen_eq ((h1 b₁ hb₁).trans (h2 b₂ hb₂).symm)
    subst hb_eq
    rcases Multiset.exists_cons_of_mem hb₁ with ⟨S₁', rfl⟩
    rcases Multiset.exists_cons_of_mem hb₂ with ⟨S₂', rfl⟩
    have hcard' : Multiset.card S₁' = k := by
      simpa using hcard
    have hsupp' : totalSupport S₁' = totalSupport S₂' := by
      rw [totalSupport_cons, totalSupport_cons] at hsupp
      exact add_left_cancel hsupp
    have hrec := ih S₁' S₂' hcard'
      (fun b hb => h1 b (Multiset.mem_cons_of_mem hb))
      (fun b hb => h2 b (Multiset.mem_cons_of_mem hb))
      hsupp'
    rw [hrec]

theorem lem_2_1_weil_string_recovery_and_archimedean :
    (∀ {τ : Type*} (b : UGBlock τ), (∀ x ∈ b.supportMult, IsHalfInt x.2) → b.center = 0) ∧
    (∀ {τ : Type*} (S₁ S₂ : Multiset (UGBlock τ)),
      (∀ b ∈ S₁, b.center = 0) → (∀ b ∈ S₂, b.center = 0) →
      totalSupport S₁ = totalSupport S₂ → S₁ = S₂) ∧
    (∃ (b0 b1 b2 : RawBlock Unit),
      b0.len = 2 ∧ b0.center = 0 ∧ b1.len = 1 ∧ b1.center = (1 : ℝ) / 2 ∧
      b2.len = 1 ∧ b2.center = -((1 : ℝ) / 2) ∧
      b0.rawSupport = b1.rawSupport + b2.rawSupport) ∧
    (∀ (u v : ℤ) (m : ℕ), v < u →
      StrictAnti (fun i : Fin (m + 1) => ((m : ℤ) - (i : ℤ)) * u + (i : ℤ) * v) ∧
      Odd ((u - v + 1) + (u + v)) ∧
      (-1 : ℚ) ^ ((u - v + 1) + (u + v)) = -1) := by
  refine ⟨fun b h => block_center_zero_of_halfInt b h,
    fun S₁ S₂ h1 h2 hs => totalSupport_injective_tempered (Multiset.card S₁) S₁ S₂ rfl h1 h2 hs,
    ?_, ?_⟩
  · refine ⟨⟨(), 2, by omega, 0⟩, ⟨(), 1, by omega, (1 : ℝ) / 2⟩,
      ⟨(), 1, by omega, -((1 : ℝ) / 2)⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    unfold RawBlock.rawSupport
    have hr2 : Multiset.range 2 = ({0, 1} : Multiset ℕ) := by decide
    have hr1 : Multiset.range 1 = ({0} : Multiset ℕ) := by decide
    rw [hr2, hr1]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.singleton_add]
    have h1 : (((), (0 : ℝ) + ((2 : ℕ) - 1) / 2 - (0 : ℕ)) : Unit × ℝ) =
        ((), (1 : ℝ) / 2 + ((1 : ℕ) - 1) / 2 - (0 : ℕ)) :=
      Prod.ext rfl (by norm_num)
    have h2 : (((), (0 : ℝ) + ((2 : ℕ) - 1) / 2 - (1 : ℕ)) : Unit × ℝ) =
        ((), -((1 : ℝ) / 2) + ((1 : ℕ) - 1) / 2 - (0 : ℕ)) :=
      Prod.ext rfl (by norm_num)
    rw [h1, h2]
  · intro u v m huv
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      have hij' : (i : ℤ) < (j : ℤ) := Int.ofNat_lt.mpr hij
      nlinarith
    · exact ⟨u, by ring⟩
    · have hexp : (u - v + 1) + (u + v) = 2 * u + 1 := by ring
      rw [hexp, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), zpow_mul]
      norm_num

/-! ### Proof of Lemma 2.2 -/

theorem lem_2_2_cyclic_descent_and_tempered_sym_power :
    (∀ {G K n : Type*} [Group G] [Field K] [Fintype n] [DecidableEq n] [Nonempty n]
      (N : Subgroup G) [N.Normal] (ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup n K),
      (∀ x ∈ N, ρ₁ x = ρ₂ x) →
      (∀ g : G, ∃ c : Kˣ, (ρ₂ g : Matrix n n K) = (c : K) • (ρ₁ g : Matrix n n K)) →
      ∃ χ : G ⧸ N →* Kˣ, ∀ g : G,
        (ρ₂ g : Matrix n n K) = (χ (QuotientGroup.mk g) : K) • (ρ₁ g : Matrix n n K)) ∧
    (∀ b : ℝ, (∀ m : ℕ, 0 < m → |(m : ℝ) * b| < (1 : ℝ) / 2) → b = 0) := by
  constructor
  · intro G K n _ _ _ _ hne N _ ρ₁ ρ₂ hN hratio
    have huniq : ∀ (g : G) (c₁ c₂ : Kˣ),
        (c₁ : K) • (ρ₁ g : Matrix n n K) = (c₂ : K) • (ρ₁ g : Matrix n n K) → c₁ = c₂ := by
      intro g c₁ c₂ heq
      have hmul : ((c₁ : K) • (ρ₁ g : Matrix n n K)) * (ρ₁ g).inv =
          ((c₂ : K) • (ρ₁ g : Matrix n n K)) * (ρ₁ g).inv :=
        congrArg (· * (ρ₁ g).inv) heq
      rw [Matrix.smul_mul, Matrix.smul_mul] at hmul
      have hv : (ρ₁ g : Matrix n n K) * (ρ₁ g).inv = 1 := (ρ₁ g).val_inv
      rw [hv] at hmul
      rcases hne with ⟨i₀⟩
      have hent := congrArg (fun M : Matrix n n K => M i₀ i₀) hmul
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hent
      exact Units.ext hent
    choose c hc using hratio
    have hc_mul : ∀ g₁ g₂ : G, c (g₁ * g₂) = c g₁ * c g₂ := by
      intro g₁ g₂
      apply huniq (g₁ * g₂)
      rw [← hc (g₁ * g₂), map_mul, map_mul]
      change (ρ₂ g₁ : Matrix n n K) * (ρ₂ g₂ : Matrix n n K) =
        ((c g₁ * c g₂ : Kˣ) : K) • ((ρ₁ g₁ : Matrix n n K) * (ρ₁ g₂ : Matrix n n K))
      rw [hc g₁, hc g₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.val_mul]
    have hc_one : c 1 = 1 := by
      apply huniq 1
      rw [← hc 1, map_one, map_one]
      simp
    let cHom : G →* Kˣ :=
      { toFun := c
        map_one' := hc_one
        map_mul' := hc_mul }
    have hker : N ≤ cHom.ker := by
      intro x hx
      rw [MonoidHom.mem_ker]
      apply huniq x
      change (c x : K) • (ρ₁ x : Matrix n n K) = (1 : Kˣ) • (ρ₁ x : Matrix n n K)
      rw [← hc x, hN x hx]
      simp
    refine ⟨QuotientGroup.lift N cHom hker, fun g => ?_⟩
    exact hc g
  · intro b hb
    by_contra hne
    have hpos : 0 < |b| := abs_pos.mpr hne
    rcases exists_nat_gt ((1 : ℝ) / (2 * |b|)) with ⟨m, hm⟩
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      have : (0 : ℝ) < (1 : ℝ) / (2 * |b|) := by positivity
      linarith
    have hlt := hb m hm_pos
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hlt
    have hmul : (1 : ℝ) / 2 < (m : ℝ) * |b| := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * |b|)).mp hm
      linarith
    linarith

/-! ### Proof of Lemma 3.1 -/

theorem lem_3_1_monodromy_sn_generation_and_pencil :
    (∀ {a : ℕ} (H : Subgroup (Equiv.Perm (Fin a))),
      (∀ i j k l : Fin a, i ≠ j → k ≠ l → ∃ σ ∈ H, σ i = k ∧ σ j = l) →
      (∃ u v : Fin a, u ≠ v ∧ Equiv.swap u v ∈ H) →
      H = ⊤) ∧
    (∀ {K : Type*} [Field K] [CharZero K] (r : K) (q s₀ : K[X]),
      q.eval r ≠ 0 → s₀.eval r ≠ 0 →
      let s₁ : K[X] := (Polynomial.X - Polynomial.C r) ^ 2 * q
      s₁.eval r = 0 ∧ (Polynomial.derivative s₁).eval r = 0 ∧
        (Polynomial.derivative (Polynomial.derivative s₁)).eval r = 2 * q.eval r ∧
        (Polynomial.derivative (Polynomial.derivative s₁)).eval r ≠ 0 ∧
        ∀ t : K, (s₁ + Polynomial.C t * s₀).eval r = t * s₀.eval r) ∧
    (∀ g a : ℕ, 2 * g + 4 < a → 2 * (g : ℤ) - 2 < (a : ℤ) - 4) ∧
    (∀ N d : ℕ, 1 ≤ d → d < N → (N - d - 1) + d = N - 1 ∧ N - 1 < N) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a H h2t ⟨u, v, huv, hswap⟩
    have htop : Subgroup.closure {σ : Equiv.Perm (Fin a) | σ.IsSwap} ≤ H := by
      rw [Subgroup.closure_le]
      rintro τ ⟨x, y, hxy, rfl⟩
      rcases h2t u v x y huv hxy with ⟨σ, hσ, hσu, hσv⟩
      have hconj : σ * Equiv.swap u v * σ⁻¹ = Equiv.swap x y := by
        ext z
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        by_cases hzx : z = x
        · subst hzx
          have h1 : σ⁻¹ (σ u) = u := σ.symm_apply_apply u
          rw [← hσu, h1, Equiv.swap_apply_left, hσv]
          simp [Equiv.swap_apply_left, hσu]
        · by_cases hzy : z = y
          · subst hzy
            have h1 : σ⁻¹ (σ v) = v := σ.symm_apply_apply v
            rw [← hσv, h1, Equiv.swap_apply_right, hσu]
            simp [Equiv.swap_apply_right, hσv]
          · have h1 : σ⁻¹ z ≠ u := by
              intro h; apply hzx; rw [← hσu, ← h]; simp
            have h2 : σ⁻¹ z ≠ v := by
              intro h; apply hzy; rw [← hσv, ← h]; simp
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hzx hzy]
            simp
      rw [← hconj]
      exact H.mul_mem (H.mul_mem hσ hswap) (H.inv_mem hσ)
    rw [Equiv.Perm.closure_isSwap] at htop
    exact eq_top_iff.mpr htop
  · intro K _ _ r q s₀ hqr _
    dsimp only
    have hd1 : Polynomial.derivative ((Polynomial.X - Polynomial.C r) ^ 2 * q) =
        2 * (Polynomial.X - Polynomial.C r) * q +
          (Polynomial.X - Polynomial.C r) ^ 2 * Polynomial.derivative q := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C]
      simp only [Nat.cast_ofNat, Polynomial.C_ofNat]
      ring
    have hd2 : Polynomial.derivative (Polynomial.derivative ((Polynomial.X - Polynomial.C r) ^ 2 * q)) =
        2 * q + 2 * (Polynomial.X - Polynomial.C r) * Polynomial.derivative q +
          (2 * (Polynomial.X - Polynomial.C r) * Polynomial.derivative q +
            (Polynomial.X - Polynomial.C r) ^ 2 * Polynomial.derivative (Polynomial.derivative q)) := by
      rw [hd1, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_mul,
        Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_ofNat]
      simp only [Nat.cast_ofNat, Polynomial.C_ofNat]
      ring
    refine ⟨by simp, by rw [hd1]; simp, ?_, ?_, fun t => by simp⟩
    · rw [hd2]
      simp
    · rw [hd2]
      simp [hqr]
  · intro g a hga
    omega
  · intro N d hd1 hdN
    omega

/-! ### Sylow argument in §3.2 -/

theorem lem_3_2_sylow2_odd_corefree_solvable :
    ∀ {a : ℕ}, 5 ≤ a → ∀ (H : Sylow 2 (Equiv.Perm (Fin a))),
      Odd H.toSubgroup.index ∧
      normalCore H.toSubgroup = ⊥ ∧
      Group.IsSolvable H.toSubgroup ∧
      alternatingGroup (Fin a) ⊔ H.toSubgroup = ⊤ := by
  intro a ha H
  have hodd : Odd H.toSubgroup.index := by
    have hndvd : ¬ (2 ∣ H.toSubgroup.index) := H.not_dvd_index
    rw [Nat.odd_iff]
    omega
  have hsolv : Group.IsSolvable H.toSubgroup := by
    have : Group.IsNilpotent H.toSubgroup := H.isPGroup'.isNilpotent
    infer_instance
  have hcore : normalCore H.toSubgroup = ⊥ := by
    unfold normalCore
    rw [sSup_eq_bot]
    intro N ⟨hNH, hNnorm⟩
    have : N.Normal := hNnorm
    have hsimple : IsSimpleGroup (alternatingGroup (Fin a)) :=
      alternatingGroup.isSimpleGroup (α := Fin a) (by simpa using ha)
    let K : Subgroup (alternatingGroup (Fin a)) := N.subgroupOf (alternatingGroup (Fin a))
    have : K.Normal := Subgroup.Normal.subgroupOf hNnorm (alternatingGroup (Fin a))
    have hKcases : K = ⊥ ∨ K = ⊤ := hsimple.eq_bot_or_eq_top_of_normal K
    rcases hKcases with hKbot | hKtop
    · have hinter : N ⊓ alternatingGroup (Fin a) = ⊥ := by
        rw [eq_bot_iff]
        intro x ⟨hxN, hxA⟩
        have hxK : (⟨x, hxA⟩ : alternatingGroup (Fin a)) ∈ K := hxN
        rw [hKbot, Subgroup.mem_bot] at hxK
        exact congrArg Subtype.val hxK
      rw [eq_bot_iff]
      intro σ hσN
      by_contra hσ1
      have hoddσ : Equiv.Perm.sign σ = -1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
        · exfalso
          have hmem : σ ∈ N ⊓ alternatingGroup (Fin a) :=
            ⟨hσN, Equiv.Perm.mem_alternatingGroup.mpr h1⟩
          rw [hinter, Subgroup.mem_bot] at hmem
          exact hσ1 hmem
        · exact hm1
      have hcentral : ∀ g : Equiv.Perm (Fin a), g * σ * g⁻¹ = σ := by
        intro g
        have hconjN : g * σ * g⁻¹ ∈ N := hNnorm.conj_mem σ hσN g
        have hprodN : (g * σ * g⁻¹) * σ⁻¹ ∈ N := N.mul_mem hconjN (N.inv_mem hσN)
        have hprodA : (g * σ * g⁻¹) * σ⁻¹ ∈ alternatingGroup (Fin a) := by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_mul, map_inv, map_inv]
          simp [hoddσ]
        have hmem : (g * σ * g⁻¹) * σ⁻¹ ∈ N ⊓ alternatingGroup (Fin a) := ⟨hprodN, hprodA⟩
        rw [hinter, Subgroup.mem_bot] at hmem
        exact mul_inv_eq_one.mp hmem
      have hex : ∃ x : Fin a, σ x ≠ x := by
        by_contra hall
        push Not at hall
        exact hσ1 (Equiv.ext hall)
      rcases hex with ⟨x, hxx⟩
      have hex_y : ∃ y : Fin a, y ≠ x ∧ y ≠ σ x := by
        have hlt : ({x, σ x} : Finset (Fin a)).card < Fintype.card (Fin a) := by
          calc ({x, σ x} : Finset (Fin a)).card ≤ 2 := Finset.card_le_two
            _ < a := by omega
            _ = Fintype.card (Fin a) := by simp
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨y, _, hy⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        exact ⟨y, hy.1, hy.2⟩
      rcases hex_y with ⟨y, hyx, hyσx⟩
      let τ := Equiv.swap (σ x) y
      have heq := congrArg (fun p : Equiv.Perm (Fin a) => p x) (hcentral τ)
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, τ, Equiv.swap_inv] at heq
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hxx) (Ne.symm hyx), Equiv.swap_apply_left] at heq
      exact hyσx heq
    · exfalso
      let i0 : Fin a := ⟨0, by omega⟩
      let i1 : Fin a := ⟨1, by omega⟩
      let i2 : Fin a := ⟨2, by omega⟩
      let c3 : Equiv.Perm (Fin a) := Equiv.swap i0 i1 * Equiv.swap i1 i2
      have hc3A : c3 ∈ alternatingGroup (Fin a) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul,
          Equiv.Perm.sign_swap (by simp [i0, i1, Fin.ext_iff]),
          Equiv.Perm.sign_swap (by simp [i1, i2, Fin.ext_iff])]
        decide
      have hc3K : (⟨c3, hc3A⟩ : alternatingGroup (Fin a)) ∈ K := by
        rw [hKtop]; trivial
      have hc3H : c3 ∈ H.toSubgroup := hNH hc3K
      have h3 : c3 ^ 3 = 1 := by
        ext z
        simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.coe_mul, Equiv.Perm.coe_one,
          Function.comp_apply, id_eq, c3]
        by_cases h0 : z = i0
        · subst h0
          simp [Equiv.swap_apply_def, i0, i1, i2, Fin.ext_iff]
        · by_cases h1 : z = i1
          · subst h1
            simp [Equiv.swap_apply_def, i0, i1, i2, Fin.ext_iff]
          · by_cases h2 : z = i2
            · subst h2
              simp [Equiv.swap_apply_def, i0, i1, i2, Fin.ext_iff]
            · simp [Equiv.swap_apply_of_ne_of_ne, h0, h1, h2]
      have hne1 : c3 ≠ 1 := by
        intro h
        have h0 := congrArg (fun p : Equiv.Perm (Fin a) => p i0) h
        simp [c3, Equiv.swap_apply_def, i0, i1, i2, Fin.ext_iff] at h0
      rcases H.isPGroup' ⟨c3, hc3H⟩ with ⟨k, hk⟩
      have hpow2 : c3 ^ (2 ^ k) = 1 := congrArg Subtype.val hk
      have hdvd3 : orderOf c3 ∣ 3 := orderOf_dvd_of_pow_eq_one h3
      have hdvd2 : orderOf c3 ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hpow2
      have hcop : Nat.Coprime 3 (2 ^ k) := (by decide : Nat.Coprime 3 2).pow_right k
      have hord1 : orderOf c3 = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvd3 hdvd2
      exact hne1 (orderOf_eq_one_iff.mp hord1)
  have hsup : alternatingGroup (Fin a) ⊔ H.toSubgroup = ⊤ := by
    have hidxA : (alternatingGroup (Fin a)).index = 2 := by
      have hsurj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin a) →* ℤˣ) := by
        intro u
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨1, map_one _⟩
        · exact ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩,
            Equiv.Perm.sign_swap (by simp [Fin.ext_iff])⟩
      have hkerA : alternatingGroup (Fin a) = Equiv.Perm.sign.ker := rfl
      rw [hkerA, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj]
      simp [Nat.card_eq_fintype_card]
    have hdvdA : (alternatingGroup (Fin a) ⊔ H.toSubgroup).index ∣ (alternatingGroup (Fin a)).index :=
      Subgroup.index_dvd_of_le le_sup_left
    have hdvd2 : (alternatingGroup (Fin a) ⊔ H.toSubgroup).index ∣ 2 := by
      rwa [hidxA] at hdvdA
    have hdvdOdd : (alternatingGroup (Fin a) ⊔ H.toSubgroup).index ∣ H.toSubgroup.index :=
      Subgroup.index_dvd_of_le le_sup_right
    have hcop : Nat.Coprime 2 H.toSubgroup.index :=
      Nat.prime_two.coprime_iff_not_dvd.mpr H.not_dvd_index
    have hidx1 : (alternatingGroup (Fin a) ⊔ H.toSubgroup).index = 1 :=
      Nat.eq_one_of_dvd_coprimes hcop hdvd2 hdvdOdd
    exact Subgroup.index_eq_one.mp hidx1
  exact ⟨hodd, hcore, hsolv, hsup⟩

/-! ### Legendre calculation for Lemma 3.2 -/

private lemma card_sq_eq_in_zmod {s : ℕ} [Fact (Nat.Prime s)] (hs2 : s ≠ 2) (a : ZMod s) :
    ((Finset.univ : Finset (ZMod s)).filter (fun y => y ^ 2 = a)).card =
      if a = 0 then 1 else if IsSquare a then 2 else 0 := by
  have : NeZero (2 : ZMod s) := by
    refine ⟨?_⟩
    intro h2
    have hdvd : s ∣ 2 := (ZMod.natCast_eq_zero_iff 2 s).mp (by simpa using h2)
    have hs_prime : Nat.Prime s := Fact.out
    rcases Nat.prime_two.eq_one_or_self_of_dvd s hdvd with h1 | h2'
    · exact hs_prime.ne_one h1
    · exact hs2 h2'
  by_cases ha0 : a = 0
  · subst ha0
    simp only [↓reduceIte]
    have hfilt : (Finset.univ : Finset (ZMod s)).filter (fun y => y ^ 2 = 0) = {0} := by
      ext y
      simp
    rw [hfilt, Finset.card_singleton]
  · simp only [ha0, ↓reduceIte]
    by_cases hsq : IsSquare a
    · simp only [hsq, ↓reduceIte]
      rcases hsq with ⟨r, hr⟩
      have hr0 : r ≠ 0 := by
        intro h0; apply ha0; rw [hr, h0, mul_zero]
      have hne : r ≠ -r := by
        intro h
        have h2r : (2 : ZMod s) * r = 0 := by
          calc (2 : ZMod s) * r = r + r := two_mul r
            _ = r + -r := by nth_rw 2 [h]
            _ = 0 := add_neg_cancel r
        rcases mul_eq_zero.mp h2r with h2 | hr'
        · exact NeZero.ne (2 : ZMod s) h2
        · exact hr0 hr'
      have hfilt : (Finset.univ : Finset (ZMod s)).filter (fun y => y ^ 2 = a) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hfilt, Finset.card_pair hne]
    · simp only [hsq, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ hy
      exact hsq ⟨y, by rw [← sq, hy]⟩

private lemma isSquare_or_neg_isSquare_zmod {s : ℕ} [Fact (Nat.Prime s)]
    (hneg : ¬ IsSquare (-1 : ZMod s)) {a : ZMod s} (ha : a ≠ 0) :
    IsSquare a ↔ ¬ IsSquare (-a) := by
  constructor
  · rintro ⟨r, hr⟩ ⟨t, ht⟩
    apply hneg
    have hr0 : r ≠ 0 := by intro h0; apply ha; rw [hr, h0, mul_zero]
    refine ⟨t * r⁻¹, ?_⟩
    have h1 : (t * r⁻¹) * (t * r⁻¹) = (t * t) * (r * r)⁻¹ := by ring
    rw [h1, ← ht, ← hr]
    field_simp [ha]
  · intro hna
    have hleg_neg : legendreSym s (-1 : ℤ) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      simpa using hneg
    have hcast_a : ((ZMod.val a : ℤ) : ZMod s) = a := by simp
    by_contra hnsq
    have hleg_a_neg : legendreSym s (ZMod.val a : ℤ) = -1 := by
      rw [legendreSym.eq_neg_one_iff, hcast_a]
      exact hnsq
    have hleg_prod : legendreSym s ((-1 : ℤ) * (ZMod.val a : ℤ)) = 1 := by
      rw [legendreSym.mul, hleg_neg, hleg_a_neg]
      norm_num
    have hne_prod : (((-1 : ℤ) * (ZMod.val a : ℤ) : ℤ) : ZMod s) ≠ 0 := by
      rw [Int.cast_mul, Int.cast_neg, Int.cast_one, hcast_a, neg_one_mul]
      exact neg_ne_zero.mpr ha
    have hsq_neg : IsSquare (((-1 : ℤ) * (ZMod.val a : ℤ) : ℤ) : ZMod s) :=
      (legendreSym.eq_one_iff s hne_prod).mp hleg_prod
    apply hna
    simpa [Int.cast_mul, Int.cast_neg, Int.cast_one, hcast_a] using hsq_neg

theorem lem_3_3_legendre_auxiliary_curve :
    (∀ (r : ℕ) (lam : ℤ), Nat.Prime r → r ≠ 2 →
      (r : ℤ) ∣ lam → ¬ ((r : ℤ) ^ 2 ∣ lam) →
      ((r : ℤ) ^ 2 ∣ legendreDelta lam) ∧
      ¬ ((r : ℤ) ^ 3 ∣ legendreDelta lam) ∧
      ¬ ((r : ℤ) ∣ legendreC4 lam)) ∧
    (∀ q : ℕ, Nat.Prime q → q % 4 = 1 → IsSquare (-1 : ZMod q)) ∧
    (∀ (s : ℕ) [Fact (Nat.Prime s)], s % 4 = 3 →
      ¬ IsSquare (-1 : ZMod s) ∧
      ((Finset.univ : Finset (ZMod s × ZMod s)).filter
        (fun p => p.2 ^ 2 = p.1 ^ 3 - p.1)).card = s) ∧
    (∀ (ℓ : ℕ) (s : ℤ), Nat.Prime ℓ → ℓ ≠ 2 →
      ¬ IsSquare (-(s : ZMod ℓ)) → ∀ x : ZMod ℓ, x ^ 2 + (s : ZMod ℓ) ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r lam hr hr2 hdvd hndvd2
    rcases hdvd with ⟨k, rfl⟩
    have hrk : ¬ ((r : ℤ) ∣ k) := by
      intro hk
      rcases hk with ⟨m, rfl⟩
      exact hndvd2 ⟨m, by ring⟩
    have hrp : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
    have hr_not_2 : ¬ ((r : ℤ) ∣ 2) := by
      intro h
      have h2 : r ∣ 2 := Int.ofNat_dvd.mp h
      rcases Nat.prime_two.eq_one_or_self_of_dvd r h2 with h1 | h2'
      · exact hr.ne_one h1
      · exact hr2 h2'
    have hr_not_16 : ¬ ((r : ℤ) ∣ 16) := by
      have h16 : (16 : ℤ) = 2 ^ 4 := by norm_num
      rw [h16]
      intro h
      exact hr_not_2 (hrp.dvd_of_dvd_pow h)
    refine ⟨⟨16 * k ^ 2 * (1 - (r : ℤ) * k) ^ 2, by unfold legendreDelta; ring⟩, ?_, ?_⟩
    · intro h3
      have hfact : legendreDelta ((r : ℤ) * k) =
          (r : ℤ) ^ 2 * (16 * k ^ 2 * (1 - (r : ℤ) * k) ^ 2) := by
        unfold legendreDelta; ring
      rw [hfact] at h3
      have h3' : (r : ℤ) ^ 2 * (r : ℤ) ∣ (r : ℤ) ^ 2 * (16 * k ^ 2 * (1 - (r : ℤ) * k) ^ 2) := by
        simpa [pow_succ] using h3
      have hr0 : (r : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hr.ne_zero)
      have hrdvd : (r : ℤ) ∣ 16 * k ^ 2 * (1 - (r : ℤ) * k) ^ 2 :=
        (mul_dvd_mul_iff_left hr0).mp h3'
      rcases hrp.dvd_or_dvd hrdvd with h16k | h1rk
      · rcases hrp.dvd_or_dvd h16k with h16 | hk2
        · exact hr_not_16 h16
        · exact hrk (hrp.dvd_of_dvd_pow hk2)
      · have h1 : (r : ℤ) ∣ 1 - (r : ℤ) * k := hrp.dvd_of_dvd_pow h1rk
        have h1' : (r : ℤ) ∣ 1 := by
          have := dvd_add h1 (dvd_mul_right (r : ℤ) k)
          simpa using this
        have : r ∣ 1 := Int.ofNat_dvd.mp h1'
        exact hr.ne_one (Nat.eq_one_of_dvd_one this)
    · intro hc4
      unfold legendreC4 at hc4
      rcases hrp.dvd_or_dvd hc4 with h16 | hquad
      · exact hr_not_16 h16
      · have h1 : (r : ℤ) ∣ 1 := by
          have hmul : (r : ℤ) ∣ (r : ℤ) * k * ((r : ℤ) * k - 1) :=
            dvd_mul_of_dvd_left (dvd_mul_right (r : ℤ) k) _
          have hsub := dvd_sub hquad hmul
          have heq : ((r : ℤ) * k) ^ 2 - (r : ℤ) * k + 1 - (r : ℤ) * k * ((r : ℤ) * k - 1) = 1 := by
            ring
          rwa [heq] at hsub
        have : r ∣ 1 := Int.ofNat_dvd.mp h1
        exact hr.ne_one (Nat.eq_one_of_dvd_one this)
  · intro q hq hq4
    have : Fact (Nat.Prime q) := ⟨hq⟩
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  · intro s _ hs4
    have hs_prime : Nat.Prime s := Fact.out
    have hs2 : s ≠ 2 := by omega
    have hnsq : ¬ IsSquare (-1 : ZMod s) := by
      rw [ZMod.exists_sq_eq_neg_one_iff]
      omega
    refine ⟨hnsq, ?_⟩
    let N : ZMod s → ℕ := fun x =>
      ((Finset.univ : Finset (ZMod s)).filter (fun y => y ^ 2 = x ^ 3 - x)).card
    have hcard_eq : ((Finset.univ : Finset (ZMod s × ZMod s)).filter
        (fun p => p.2 ^ 2 = p.1 ^ 3 - p.1)).card = ∑ x : ZMod s, N x := by
      rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
      congr 1
      ext x
      simp only [N, Finset.card_filter]
    have hpair : ∀ x : ZMod s, N x + N (-x) = 2 := by
      intro x
      dsimp only [N]
      rw [card_sq_eq_in_zmod hs2 (x ^ 3 - x), card_sq_eq_in_zmod hs2 ((-x) ^ 3 - (-x))]
      have hneg : (-x) ^ 3 - (-x) = -(x ^ 3 - x) := by ring
      rw [hneg]
      by_cases h0 : x ^ 3 - x = 0
      · simp [h0]
      · have h0' : -(x ^ 3 - x) ≠ 0 := neg_ne_zero.mpr h0
        have hiff := isSquare_or_neg_isSquare_zmod hnsq h0
        by_cases hsx : IsSquare (x ^ 3 - x)
        · have hnsx : ¬ IsSquare (-(x ^ 3 - x)) := hiff.mp hsx
          simp only [h0, h0', hsx, hnsx, ↓reduceIte]
        · have hsneg : IsSquare (-(x ^ 3 - x)) := by
            by_contra h
            exact hsx (hiff.mpr h)
          simp only [h0, h0', hsx, hsneg, ↓reduceIte]
    have hdouble : 2 * ∑ x : ZMod s, N x = 2 * s := by
      calc 2 * ∑ x : ZMod s, N x
          = (∑ x : ZMod s, N x) + (∑ x : ZMod s, N x) := two_mul _
        _ = (∑ x : ZMod s, N x) + (∑ x : ZMod s, N (-x)) := by
            congr 1
            exact (Equiv.sum_comp (Equiv.neg (ZMod s)) N).symm
        _ = ∑ x : ZMod s, (N x + N (-x)) := (Finset.sum_add_distrib).symm
        _ = ∑ _x : ZMod s, 2 := Finset.sum_congr rfl (fun x _ => hpair x)
        _ = 2 * s := by simp [mul_comm]
    rw [hcard_eq]
    omega
  · intro ℓ s _ _ hnsq x hx
    apply hnsq
    refine ⟨x, ?_⟩
    rw [← sq]
    exact (eq_neg_of_add_eq_zero_left hx).symm

end PermanentAutomorphy
