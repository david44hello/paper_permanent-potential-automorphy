-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.RepresentationTheory.Induction.Brauer.Induction
public import TauCeti.RepresentationTheory.Induction.Monomial
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic

public section

/-!
# Central-Character Integral Brauer Induction (P2 Proposition 4.1, Theorem G)

Unconditional formalization via `TauCeti` of the central-character integral Brauer induction
and scalar-kernel cancellation argument of P2 §4.1:

1. `thm_G_brauer_elementary_linear_induction`: over `ℂ`, every finite-group character lies in
   the `ℤ`-linear span of 1-dimensional character inductions `Subgroup.indClassFun D χ` from
   subgroups `D ≤ E` of elementary subgroups `E`.
2. `centralProj_indClassFun_eq_zero_of_ne` and `centralProj_indClassFun_eq_ind_sup`: projecting
   an induced 1-dimensional character `Ind_D^G χ` onto a central character `ω : Z →* ℂˣ` yields
   `0` when `χ` and `ω` disagree on `D ∩ Z`, and `Ind_{D ⊔ Z}^G χ̃` with exact integer
   coefficient `1` when they agree on `D ∩ Z`.
3. `thm_G_central_char_brauer_projection`: every character of a finite group `Jt` with central
   character `ω` on a central subgroup `Z` is an exact `ℤ`-linear combination of 1-dimensional
   inductions from solvable subgroups `Z ≤ H ≤ E ⊔ Z` (`IsElementary E`) restricting to `ω` on `Z`.
4. `thm_G_fiber_product_descent_on_projected_terms`: twisting each projected term by the
   fiber-product scalar ratio cancels `Z` and yields a unique 1-dimensional character on the
   preimage subgroup `(H.map q).comap π ≤ S`.
5. `thm_G_projected_subgroup_isElementary`: for any homomorphism `q : Jt →* J` with kernel `Z`,
   every projected subgroup `H.map q ≤ J` (from `H ≤ E ⊔ q.ker` with `IsElementary E`) satisfies
   `H.map q ≤ E.map q` and `IsElementary (H.map q)`.
6. `thm_G_central_char_brauer_full_descent`: combined algebraic Theorem G package uniting
   central-character Brauer induction, elementarity of `H.map q ≤ J`, and unique fiber-product
   scalar-kernel cancellation to `((H.map q).comap π) →* ℂˣ`.
-/

namespace PermanentAutomorphyTauCeti

open CategoryTheory TauCeti
open scoped BigOperators

/-! ### Step 1: Integral Brauer Induction into 1-Dimensional Characters -/

/-- Over `ℂ`, every finite-group character `V.character` (`V : FDRep ℂ G`) belongs to the
`ℤ`-linear span of induced 1-dimensional characters `Ind_H^G χ` from subgroups `H ≤ E` of
elementary subgroups `E ≤ G`. -/
theorem thm_G_brauer_elementary_linear_induction {G : Type} [Group G] [Finite G]
    (V : FDRep ℂ G) :
    V.character ∈ AddSubgroup.closure
      { f : G → ℂ |
          ∃ (H : Subgroup G) (χ : H →* ℂˣ),
            (∃ E : Subgroup G, IsElementary E ∧ H ≤ E) ∧
            f = Subgroup.indClassFun H fun h => (χ h : ℂ) } := by
  have hmem := ClassFunction.character_mem_indCharacterSpanInt_isElementary V
  refine (ClassFunction.indCharacterSpanInt_le_iff.mpr fun E hE n ρ hρ => ?_) hmem
  have : Group.IsNilpotent E := hE.isNilpotent
  have : Representation.IsIrreducible (FDRep.of ρ).ρ := by
    simpa only [FDRep.of_ρ'] using hρ
  have : Simple (FDRep.of ρ) := FDRep.simple_of_isIrreducible _
  obtain ⟨D, χ, hχ⟩ := (FDRep.of ρ).exists_character_eq_indClassFun_of_isNilpotent
  obtain ⟨H, hHE, rfl⟩ : ∃ H ≤ E, H.subgroupOf E = D :=
    ⟨D.map E.subtype, Subgroup.map_subtype_le D,
      Subgroup.comap_map_eq_self_of_injective E.subtype_injective D⟩
  let ψ : H →* ℂˣ := χ.comp (Subgroup.subgroupOfEquivOfLe hHE).symm.toMonoidHom
  have hind : ((Subgroup.indClassFunction E (ClassFunction.ofCharacter ρ) :
      ClassFunction ℂ G) : G → ℂ) = Subgroup.indClassFun H fun h => (ψ h : ℂ) := by
    have hρχ : ((ClassFunction.ofCharacter ρ : ClassFunction ℂ E) : E → ℂ) =
        (FDRep.of ρ).character := funext fun g => by simp
    have hInd : ((Subgroup.indClassFunction E (ClassFunction.ofCharacter ρ) :
        ClassFunction ℂ G) : G → ℂ) = Subgroup.indClassFun E (ClassFunction.ofCharacter ρ) :=
      funext (Subgroup.indClassFunction_apply E (ClassFunction.ofCharacter ρ))
    rw [hInd, hρχ, hχ]
    convert Subgroup.indClassFun_indClassFun_subgroupOf H hHE
      (ClassFunction.mem_iff.mp (MonoidHom.comp_mem_classFunction ψ Units.val)) using 1
    simp [ψ]
  rw [hind]
  exact AddSubgroup.subset_closure ⟨H, ψ, ⟨E, hE, hHE⟩, rfl⟩

/-! ### Step 2: Central-Character Projector `P_ω` on a Central Subgroup `Z` -/

/-- Additive central-character projection operator
`(P_ω f)(g) = |Z|⁻¹ ∑_{z ∈ Z} (ω z)⁻¹ f(z g)` onto the `ω`-isotypic component of a central
subgroup `Z ≤ G`. -/
noncomputable def centralProj {G : Type} [Group G] [Finite G]
    (Z : Subgroup G) (ω : Z →* ℂˣ) : (G → ℂ) →+ (G → ℂ) where
  toFun f g :=
    letI := Fintype.ofFinite Z
    ((Nat.card Z : ℂ)⁻¹) * ∑ z : Z, (((ω z)⁻¹ : ℂˣ) : ℂ) * f (z.1 * g)
  map_zero' := by
    funext g
    simp
  map_add' f₁ f₂ := by
    funext g
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Any function transforming by `ω` under left translation by `Z` is fixed by `centralProj Z ω`. -/
theorem centralProj_fixed_of_centralChar {G : Type} [Group G] [Finite G]
    (Z : Subgroup G) (ω : Z →* ℂˣ) (f : G → ℂ)
    (hf : ∀ (z : Z) (g : G), f (z.1 * g) = (ω z : ℂ) * f g) :
    centralProj Z ω f = f := by
  let _ := Fintype.ofFinite Z
  funext g
  unfold centralProj
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hterm : ∀ z : Z, (((ω z)⁻¹ : ℂˣ) : ℂ) * f (z.1 * g) = f g := by
    intro z
    rw [hf z g, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]

/-- Auxiliary cardinality identity `|D ⊔ Z| * |D ⊓ Z| = |D| * |Z|` for a central subgroup `Z`. -/
private lemma natCard_sup_mul_inf_of_central {G : Type} [Group G] [Finite G]
    (D Z : Subgroup G) (hZ : ∀ z ∈ Z, ∀ g : G, z * g = g * z) :
    Nat.card (D ⊔ Z : Subgroup G) * Nat.card (D ⊓ Z : Subgroup G) = Nat.card D * Nat.card Z := by
  let φ : D × Z →* (D ⊔ Z : Subgroup G) :=
    { toFun := fun p => ⟨p.1.1 * p.2.1,
        Subgroup.mul_mem _ (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩
      map_one' := by ext; simp
      map_mul' := fun p q => by
        ext
        change (p.1.1 * q.1.1) * (p.2.1 * q.2.1) = (p.1.1 * p.2.1) * (q.1.1 * q.2.1)
        have hc : q.1.1 * p.2.1 = p.2.1 * q.1.1 := (hZ p.2.1 p.2.2 q.1.1).symm
        calc (p.1.1 * q.1.1) * (p.2.1 * q.2.1)
            = p.1.1 * (q.1.1 * p.2.1) * q.2.1 := by group
          _ = p.1.1 * (p.2.1 * q.1.1) * q.2.1 := by rw [hc]
          _ = (p.1.1 * p.2.1) * (q.1.1 * q.2.1) := by group }
  have hsurj : Function.Surjective φ := by
    intro ⟨x, hx⟩
    let S : Subgroup G :=
      { carrier := { g | ∃ d ∈ D, ∃ z ∈ Z, g = d * z }
        one_mem' := ⟨1, D.one_mem, 1, Z.one_mem, (mul_one 1).symm⟩
        mul_mem' := by
          rintro _ _ ⟨d₁, hd₁, z₁, hz₁, rfl⟩ ⟨d₂, hd₂, z₂, hz₂, rfl⟩
          refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, z₁ * z₂, Z.mul_mem hz₁ hz₂, ?_⟩
          have hc : z₁ * d₂ = d₂ * z₁ := hZ z₁ hz₁ d₂
          calc (d₁ * z₁) * (d₂ * z₂) = d₁ * (z₁ * d₂) * z₂ := by group
            _ = d₁ * (d₂ * z₁) * z₂ := by rw [hc]
            _ = (d₁ * d₂) * (z₁ * z₂) := by group
        inv_mem' := by
          rintro _ ⟨d, hd, z, hz, rfl⟩
          refine ⟨d⁻¹, D.inv_mem hd, z⁻¹, Z.inv_mem hz, ?_⟩
          rw [mul_inv_rev]
          exact hZ z⁻¹ (Z.inv_mem hz) d⁻¹ }
    have hle : D ⊔ Z ≤ S := sup_le
      (fun d hd => ⟨d, hd, 1, Z.one_mem, (mul_one d).symm⟩)
      (fun z hz => ⟨1, D.one_mem, z, hz, (one_mul z).symm⟩)
    rcases hle hx with ⟨d, hd, z, hz, hdz⟩
    exact ⟨(⟨d, hd⟩, ⟨z, hz⟩), Subtype.ext hdz.symm⟩
  have hker : Nat.card φ.ker = Nat.card (D ⊓ Z : Subgroup G) := by
    refine Nat.card_congr
      { toFun := fun ⟨⟨d, z⟩, hmem⟩ =>
          ⟨d.1, d.2, by
            have h1 : d.1 * z.1 = 1 := congrArg Subtype.val hmem
            have hd_eq : d.1 = z.1⁻¹ := eq_inv_of_mul_eq_one_left h1
            rw [hd_eq]; exact Z.inv_mem z.2⟩
        invFun := fun ⟨x, hxD, hxZ⟩ =>
          ⟨(⟨x, hxD⟩, ⟨x⁻¹, Z.inv_mem hxZ⟩), by
            change φ (⟨x, hxD⟩, ⟨x⁻¹, Z.inv_mem hxZ⟩) = 1
            ext; exact mul_inv_cancel x⟩
        left_inv := fun ⟨⟨d, z⟩, hmem⟩ => by
          ext
          · rfl
          · have h1 : d.1 * z.1 = 1 := congrArg Subtype.val hmem
            exact (eq_inv_of_mul_eq_one_right h1).symm
        right_inv := fun ⟨x, _, _⟩ => rfl }
  have hrange : Nat.card φ.range = Nat.card (D ⊔ Z : Subgroup G) := by
    rw [MonoidHom.range_eq_top.mpr hsurj]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  have hcard_mul := Subgroup.card_mul_index φ.ker
  have hidx : φ.ker.index = Nat.card φ.range := by
    rw [Subgroup.index_ker]
  rw [hidx, hker, hrange, Nat.card_prod] at hcard_mul
  linarith

/-- If `χ : D →* ℂˣ` disagrees with `ω : Z →* ℂˣ` on some element of `D ⊓ Z`, then
`centralProj Z ω (Ind_D^G χ) = 0`. -/
theorem centralProj_indClassFun_eq_zero_of_ne {G : Type} [Group G] [Finite G]
    (Z : Subgroup G) (hZ : ∀ z ∈ Z, ∀ g : G, z * g = g * z) (ω : Z →* ℂˣ)
    (D : Subgroup G) (χ : D →* ℂˣ)
    (hne : ∃ z : Z, ∃ hz : z.1 ∈ D, χ ⟨z.1, hz⟩ ≠ ω z) :
    centralProj Z ω (Subgroup.indClassFun D fun d => (χ d : ℂ)) = 0 := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite Z
  rcases hne with ⟨z₀, hz₀D, hz₀ne⟩
  funext g
  unfold centralProj
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
  have hind : ∀ x : G, Subgroup.indClassFun D (fun d => (χ d : ℂ)) x =
      ((Nat.card D : ℂ)⁻¹) *
        ∑ t : G, if h : t⁻¹ * x * t ∈ D then (χ ⟨t⁻¹ * x * t, h⟩ : ℂ) else 0 := fun x =>
    Subgroup.indClassFun_eq_natCard_inv_mul_sum D
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
      (MonoidHom.comp_mem_classFunction χ Units.val) x
  simp_rw [hind]
  have hpull : ∑ z : Z, (((ω z)⁻¹ : ℂˣ) : ℂ) *
      (((Nat.card D : ℂ)⁻¹) *
        ∑ t : G, if h : t⁻¹ * (z.1 * g) * t ∈ D then (χ ⟨t⁻¹ * (z.1 * g) * t, h⟩ : ℂ) else 0) =
      ((Nat.card D : ℂ)⁻¹) *
        ∑ z : Z, (((ω z)⁻¹ : ℂˣ) : ℂ) *
          ∑ t : G, if h : t⁻¹ * (z.1 * g) * t ∈ D then (χ ⟨t⁻¹ * (z.1 * g) * t, h⟩ : ℂ) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _; ring
  rw [hpull, ← mul_assoc]
  have hswap : ∑ z : Z, (((ω z)⁻¹ : ℂˣ) : ℂ) *
      ∑ t : G, (if h : t⁻¹ * (z.1 * g) * t ∈ D then (χ ⟨t⁻¹ * (z.1 * g) * t, h⟩ : ℂ) else 0) =
      ∑ t : G, ∑ z : Z, (((ω z)⁻¹ : ℂˣ) : ℂ) *
        (if h : z.1 * (t⁻¹ * g * t) ∈ D then (χ ⟨z.1 * (t⁻¹ * g * t), h⟩ : ℂ) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t _
    apply Finset.sum_congr rfl; intro z _
    have hc : t⁻¹ * (z.1 * g) * t = z.1 * (t⁻¹ * g * t) := by
      have hzt : t⁻¹ * z.1 = z.1 * t⁻¹ := (hZ z.1 z.2 t⁻¹).symm
      calc t⁻¹ * (z.1 * g) * t = (t⁻¹ * z.1) * g * t := by group
        _ = (z.1 * t⁻¹) * g * t := by rw [hzt]
        _ = z.1 * (t⁻¹ * g * t) := by group
    simp_rw [hc]
  rw [hswap]
  have hinner : ∀ t : G, ∑ z : Z, (((ω z)⁻¹ : ℂˣ) : ℂ) *
      (if h : z.1 * (t⁻¹ * g * t) ∈ D then (χ ⟨z.1 * (t⁻¹ * g * t), h⟩ : ℂ) else 0) = 0 := by
    intro t
    let u := t⁻¹ * g * t
    let S : ℂ := ∑ z : Z, (((ω z)⁻¹ : ℂˣ) : ℂ) *
      (if h : z.1 * u ∈ D then (χ ⟨z.1 * u, h⟩ : ℂ) else 0)
    have hshift : S = ((((ω z₀)⁻¹ : ℂˣ) : ℂ) * (χ ⟨z₀.1, hz₀D⟩ : ℂ)) * S := by
      calc S = ∑ z : Z, (((ω (z₀ * z))⁻¹ : ℂˣ) : ℂ) *
            (if h : (z₀ * z).1 * u ∈ D then (χ ⟨(z₀ * z).1 * u, h⟩ : ℂ) else 0) :=
            (Equiv.sum_comp (Equiv.mulLeft z₀) _).symm
        _ = ∑ z : Z, ((((ω z₀)⁻¹ : ℂˣ) : ℂ) * (χ ⟨z₀.1, hz₀D⟩ : ℂ)) *
            ((((ω z)⁻¹ : ℂˣ) : ℂ) *
              (if h : z.1 * u ∈ D then (χ ⟨z.1 * u, h⟩ : ℂ) else 0)) := by
            apply Finset.sum_congr rfl; intro z _
            by_cases hzu : z.1 * u ∈ D
            · have hzzu : (z₀ * z).1 * u ∈ D := by
                change z₀.1 * z.1 * u ∈ D
                rw [mul_assoc]; exact D.mul_mem hz₀D hzu
              simp only [hzu, hzzu, ↓reduceDIte, map_mul, mul_inv_rev, Units.val_mul]
              have hχmul : χ ⟨(z₀ * z).1 * u, hzzu⟩ = χ ⟨z₀.1, hz₀D⟩ * χ ⟨z.1 * u, hzu⟩ := by
                rw [← map_mul]; congr 1; apply Subtype.ext; change z₀.1 * z.1 * u = z₀.1 * (z.1 * u)
                rw [mul_assoc]
              rw [hχmul, Units.val_mul]
              ring
            · have hzzu : (z₀ * z).1 * u ∉ D := by
                intro hmem; apply hzu
                have h1 : z₀.1⁻¹ * ((z₀ * z).1 * u) ∈ D := D.mul_mem (D.inv_mem hz₀D) hmem
                simpa [mul_assoc] using h1
              simp only [hzu, hzzu, ↓reduceDIte, mul_zero]
        _ = ((((ω z₀)⁻¹ : ℂˣ) : ℂ) * (χ ⟨z₀.1, hz₀D⟩ : ℂ)) * S := by
            rw [← Finset.mul_sum]
    have hfac_ne : ((((ω z₀)⁻¹ : ℂˣ) : ℂ) * (χ ⟨z₀.1, hz₀D⟩ : ℂ)) - 1 ≠ 0 := by
      intro h0
      apply hz₀ne
      have h1 : (((ω z₀)⁻¹ * χ ⟨z₀.1, hz₀D⟩ : ℂˣ) : ℂ) = (1 : ℂˣ) := by
        simpa [Units.val_mul] using sub_eq_zero.mp h0
      have h2 : (ω z₀)⁻¹ * χ ⟨z₀.1, hz₀D⟩ = 1 := Units.ext h1
      exact (inv_mul_eq_one.mp h2).symm
    have hmul0 : (((((ω z₀)⁻¹ : ℂˣ) : ℂ) * (χ ⟨z₀.1, hz₀D⟩ : ℂ)) - 1) * S = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp hmul0).resolve_left hfac_ne
  rw [Finset.sum_eq_zero (fun t _ => hinner t), mul_zero]

/-- If `χ : D →* ℂˣ` agrees with `ω : Z →* ℂˣ` on `D ⊓ Z`, then `χ` and `ω` glue uniquely to a
1-dimensional character `χ̃ : (D ⊔ Z) →* ℂˣ`, and `centralProj Z ω (Ind_D^G χ) = Ind_{D ⊔ Z}^G χ̃`
with exact integer coefficient `1`. -/
theorem centralProj_indClassFun_eq_ind_sup {G : Type} [Group G] [Finite G]
    (Z : Subgroup G) (hZ : ∀ z ∈ Z, ∀ g : G, z * g = g * z) (ω : Z →* ℂˣ)
    (D : Subgroup G) (χ : D →* ℂˣ)
    (hagree : ∀ (z : Z) (hz : z.1 ∈ D), χ ⟨z.1, hz⟩ = ω z) :
    ∃! χtilde : (D ⊔ Z : Subgroup G) →* ℂˣ,
      (∀ d : D, χtilde ⟨d.1, Subgroup.mem_sup_left d.2⟩ = χ d) ∧
      (∀ z : Z, χtilde ⟨z.1, Subgroup.mem_sup_right z.2⟩ = ω z) ∧
      centralProj Z ω (Subgroup.indClassFun D fun d => (χ d : ℂ)) =
        Subgroup.indClassFun (D ⊔ Z : Subgroup G) fun x => (χtilde x : ℂ) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite Z
  -- Every `x ∈ D ⊔ Z` factors as `d * z` (`d ∈ D, z ∈ Z`).
  have hfac : ∀ x : (D ⊔ Z : Subgroup G), ∃ (d : D) (z : Z), x.1 = d.1 * z.1 := by
    let S : Subgroup G :=
      { carrier := { g | ∃ d ∈ D, ∃ z ∈ Z, g = d * z }
        one_mem' := ⟨1, D.one_mem, 1, Z.one_mem, (mul_one 1).symm⟩
        mul_mem' := by
          rintro _ _ ⟨d₁, hd₁, z₁, hz₁, rfl⟩ ⟨d₂, hd₂, z₂, hz₂, rfl⟩
          refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, z₁ * z₂, Z.mul_mem hz₁ hz₂, ?_⟩
          have hc : z₁ * d₂ = d₂ * z₁ := hZ z₁ hz₁ d₂
          calc (d₁ * z₁) * (d₂ * z₂) = d₁ * (z₁ * d₂) * z₂ := by group
            _ = d₁ * (d₂ * z₁) * z₂ := by rw [hc]
            _ = (d₁ * d₂) * (z₁ * z₂) := by group
        inv_mem' := by
          rintro _ ⟨d, hd, z, hz, rfl⟩
          refine ⟨d⁻¹, D.inv_mem hd, z⁻¹, Z.inv_mem hz, ?_⟩
          rw [mul_inv_rev]
          exact hZ z⁻¹ (Z.inv_mem hz) d⁻¹ }
    have hle : D ⊔ Z ≤ S := sup_le
      (fun d hd => ⟨d, hd, 1, Z.one_mem, (mul_one d).symm⟩)
      (fun z hz => ⟨1, D.one_mem, z, hz, (one_mul z).symm⟩)
    intro x
    rcases hle x.2 with ⟨d, hd, z, hz, hdz⟩
    exact ⟨⟨d, hd⟩, ⟨z, hz⟩, hdz⟩
  have hwd : ∀ (d₁ d₂ : D) (z₁ z₂ : Z), d₁.1 * z₁.1 = d₂.1 * z₂.1 → χ d₁ * ω z₁ = χ d₂ * ω z₂ := by
    intro d₁ d₂ z₁ z₂ heq
    have hdz : d₂.1⁻¹ * d₁.1 = z₂.1 * z₁.1⁻¹ := by
      calc d₂.1⁻¹ * d₁.1 = d₂.1⁻¹ * (d₁.1 * z₁.1) * z₁.1⁻¹ := by group
        _ = d₂.1⁻¹ * (d₂.1 * z₂.1) * z₁.1⁻¹ := by rw [heq]
        _ = z₂.1 * z₁.1⁻¹ := by group
    have hmemD : (z₂ * z₁⁻¹).1 ∈ D := by
      change z₂.1 * z₁.1⁻¹ ∈ D
      rw [← hdz]
      exact D.mul_mem (D.inv_mem d₂.2) d₁.2
    have ha := hagree (z₂ * z₁⁻¹) hmemD
    have hchi : χ ⟨(z₂ * z₁⁻¹).1, hmemD⟩ = (χ d₂)⁻¹ * χ d₁ := by
      rw [← map_inv, ← map_mul]
      congr 1; apply Subtype.ext; exact hdz.symm
    rw [hchi, map_mul, map_inv] at ha
    calc χ d₁ * ω z₁ = χ d₂ * ((χ d₂)⁻¹ * χ d₁) * ω z₁ := by group
      _ = χ d₂ * (ω z₂ * (ω z₁)⁻¹) * ω z₁ := by rw [ha]
      _ = χ d₂ * ω z₂ := by group
  choose fd fz hfdz using hfac
  let χtilde : (D ⊔ Z : Subgroup G) →* ℂˣ :=
    { toFun := fun x => χ (fd x) * ω (fz x)
      map_one' := by
        have h1 : (fd 1).1 * (fz 1).1 = (1 : D).1 * (1 : Z).1 := by
          simpa using (hfdz 1).symm
        simpa using hwd (fd 1) 1 (fz 1) 1 h1
      map_mul' := fun x y => by
        have hxy : (fd (x * y)).1 * (fz (x * y)).1 =
            (fd x * fd y).1 * (fz x * fz y).1 := by
          change (fd (x * y)).1 * (fz (x * y)).1 =
            ((fd x).1 * (fd y).1) * ((fz x).1 * (fz y).1)
          rw [← hfdz (x * y)]
          change x.1 * y.1 = _
          rw [hfdz x, hfdz y]
          have hc : (fz x).1 * (fd y).1 = (fd y).1 * (fz x).1 := hZ _ (fz x).2 _
          calc ((fd x).1 * (fz x).1) * ((fd y).1 * (fz y).1)
              = (fd x).1 * ((fz x).1 * (fd y).1) * (fz y).1 := by group
            _ = (fd x).1 * ((fd y).1 * (fz x).1) * (fz y).1 := by rw [hc]
            _ = ((fd x).1 * (fd y).1) * ((fz x).1 * (fz y).1) := by group
        have h := hwd (fd (x * y)) (fd x * fd y) (fz (x * y)) (fz x * fz y) hxy
        rw [map_mul, map_mul] at h
        rw [h]
        exact mul_mul_mul_comm _ _ _ _ }
  have hχD : ∀ d : D, χtilde ⟨d.1, Subgroup.mem_sup_left d.2⟩ = χ d := by
    intro d
    have h1 : (fd ⟨d.1, Subgroup.mem_sup_left d.2⟩).1 * (fz ⟨d.1, Subgroup.mem_sup_left d.2⟩).1 =
        d.1 * (1 : Z).1 := by
      simpa using (hfdz ⟨d.1, Subgroup.mem_sup_left d.2⟩).symm
    simpa [χtilde] using hwd _ d _ 1 h1
  have hχZ : ∀ z : Z, χtilde ⟨z.1, Subgroup.mem_sup_right z.2⟩ = ω z := by
    intro z
    have h1 : (fd ⟨z.1, Subgroup.mem_sup_right z.2⟩).1 * (fz ⟨z.1, Subgroup.mem_sup_right z.2⟩).1 =
        (1 : D).1 * z.1 := by
      simpa using (hfdz ⟨z.1, Subgroup.mem_sup_right z.2⟩).symm
    simpa [χtilde] using hwd _ 1 _ z h1
  refine ⟨χtilde, ⟨hχD, hχZ, ?_⟩, ?_⟩
  · -- Prove `centralProj Z ω (Ind_D^G χ) = Ind_{D ⊔ Z}^G χtilde` with exact coefficient 1!
    funext g
    unfold centralProj
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hindD : ∀ x : G, Subgroup.indClassFun D (fun d => (χ d : ℂ)) x =
        ((Nat.card D : ℂ)⁻¹) *
          ∑ t : G, if h : t⁻¹ * x * t ∈ D then (χ ⟨t⁻¹ * x * t, h⟩ : ℂ) else 0 := fun x =>
      Subgroup.indClassFun_eq_natCard_inv_mul_sum D
        (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
        (MonoidHom.comp_mem_classFunction χ Units.val) x
    have hindDZ : Subgroup.indClassFun (D ⊔ Z : Subgroup G) (fun x => (χtilde x : ℂ)) g =
        ((Nat.card (D ⊔ Z : Subgroup G) : ℂ)⁻¹) *
          ∑ t : G, if h : t⁻¹ * g * t ∈ D ⊔ Z then (χtilde ⟨t⁻¹ * g * t, h⟩ : ℂ) else 0 :=
      Subgroup.indClassFun_eq_natCard_inv_mul_sum (D ⊔ Z : Subgroup G)
        (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
        (MonoidHom.comp_mem_classFunction χtilde Units.val) g
    simp_rw [hindD]
    have hpull : ∑ z : Z, (((ω z)⁻¹ : ℂˣ) : ℂ) *
        (((Nat.card D : ℂ)⁻¹) *
          ∑ t : G, if h : t⁻¹ * (z.1 * g) * t ∈ D then (χ ⟨t⁻¹ * (z.1 * g) * t, h⟩ : ℂ) else 0) =
        ((Nat.card D : ℂ)⁻¹) *
          ∑ z : Z, (((ω z)⁻¹ : ℂˣ) : ℂ) *
            ∑ t : G, if h : t⁻¹ * (z.1 * g) * t ∈ D then (χ ⟨t⁻¹ * (z.1 * g) * t, h⟩ : ℂ) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro z _; ring
    rw [hpull, hindDZ, ← mul_assoc]
    have hswap : ∑ z : Z, (((ω z)⁻¹ : ℂˣ) : ℂ) *
        ∑ t : G, (if h : t⁻¹ * (z.1 * g) * t ∈ D then (χ ⟨t⁻¹ * (z.1 * g) * t, h⟩ : ℂ) else 0) =
        ∑ t : G, ∑ z : Z, (((ω z)⁻¹ : ℂˣ) : ℂ) *
          (if h : z.1 * (t⁻¹ * g * t) ∈ D then (χ ⟨z.1 * (t⁻¹ * g * t), h⟩ : ℂ) else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      apply Finset.sum_congr rfl; intro z _
      have hc : t⁻¹ * (z.1 * g) * t = z.1 * (t⁻¹ * g * t) := by
        have hzt : t⁻¹ * z.1 = z.1 * t⁻¹ := (hZ z.1 z.2 t⁻¹).symm
        calc t⁻¹ * (z.1 * g) * t = (t⁻¹ * z.1) * g * t := by group
          _ = (z.1 * t⁻¹) * g * t := by rw [hzt]
          _ = z.1 * (t⁻¹ * g * t) := by group
      simp_rw [hc]
    rw [hswap]
    have hinner : ∀ t : G,
        ∑ z : Z, (((ω z)⁻¹ : ℂˣ) : ℂ) *
          (if h : z.1 * (t⁻¹ * g * t) ∈ D then (χ ⟨z.1 * (t⁻¹ * g * t), h⟩ : ℂ) else 0) =
        (Nat.card (D ⊓ Z : Subgroup G) : ℂ) *
          (if h : t⁻¹ * g * t ∈ D ⊔ Z then (χtilde ⟨t⁻¹ * g * t, h⟩ : ℂ) else 0) := by
      intro t
      let u := t⁻¹ * g * t
      by_cases hu : u ∈ D ⊔ Z
      · have hu' : t⁻¹ * g * t ∈ D ⊔ Z := hu
        simp only [hu', ↓reduceDIte]
        let d₀ := fd ⟨u, hu⟩
        let z₀ := fz ⟨u, hu⟩
        have hdu : u = d₀.1 * z₀.1 := hfdz ⟨u, hu⟩
        have hmem_iff : ∀ z : Z, z.1 * u ∈ D ↔ z.1 * z₀.1 ∈ D := by
          intro z
          rw [hdu, show z.1 * (d₀.1 * z₀.1) = d₀.1 * (z.1 * z₀.1) by
            have := hZ z.1 z.2 d₀.1; calc z.1 * (d₀.1 * z₀.1) = (z.1 * d₀.1) * z₀.1 := by group
              _ = (d₀.1 * z.1) * z₀.1 := by rw [this]
              _ = d₀.1 * (z.1 * z₀.1) := by group]
          exact D.mul_mem_cancel_left d₀.2
        have hval : ∀ (z : Z) (h : z.1 * u ∈ D),
            (((ω z)⁻¹ : ℂˣ) : ℂ) * (χ ⟨z.1 * u, h⟩ : ℂ) = (χtilde ⟨u, hu⟩ : ℂ) := by
          intro z h
          have hzz0D : (z * z₀).1 ∈ D := (hmem_iff z).mp h
          have hχ_eq : χ ⟨z.1 * u, h⟩ = χ d₀ * χ ⟨(z * z₀).1, hzz0D⟩ := by
            rw [← map_mul]; congr 1; apply Subtype.ext
            change z.1 * u = d₀.1 * (z.1 * z₀.1)
            rw [hdu]
            have := hZ z.1 z.2 d₀.1
            calc z.1 * (d₀.1 * z₀.1) = (z.1 * d₀.1) * z₀.1 := by group
              _ = (d₀.1 * z.1) * z₀.1 := by rw [this]
              _ = d₀.1 * (z.1 * z₀.1) := by group
          have htilde_u : χtilde ⟨u, hu⟩ = χ d₀ * ω z₀ := by
            have hmul : (⟨u, hu⟩ : (D ⊔ Z : Subgroup G)) =
                ⟨d₀.1, Subgroup.mem_sup_left d₀.2⟩ * ⟨z₀.1, Subgroup.mem_sup_right z₀.2⟩ :=
              Subtype.ext hdu
            rw [hmul, map_mul, hχD, hχZ]
          rw [hχ_eq, hagree (z * z₀) hzz0D, map_mul, htilde_u, Units.val_mul, Units.val_mul,
            Units.val_mul]
          have hinv : (((ω z)⁻¹ : ℂˣ) : ℂ) * (ω z : ℂ) = 1 := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          calc (((ω z)⁻¹ : ℂˣ) : ℂ) * ((χ d₀ : ℂ) * ((ω z : ℂ) * (ω z₀ : ℂ)))
              = ((((ω z)⁻¹ : ℂˣ) : ℂ) * (ω z : ℂ)) * ((χ d₀ : ℂ) * (ω z₀ : ℂ)) := by ring
            _ = (χ d₀ : ℂ) * (ω z₀ : ℂ) := by rw [hinv, one_mul]
        have hsum : ∑ z : Z, (((ω z)⁻¹ : ℂˣ) : ℂ) *
            (if h : z.1 * u ∈ D then (χ ⟨z.1 * u, h⟩ : ℂ) else 0) =
            ∑ z ∈ Finset.univ.filter (fun z : Z => z.1 * u ∈ D), (χtilde ⟨u, hu⟩ : ℂ) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro z _
          split_ifs with h
          · exact hval z h
          · simp
        rw [hsum, Finset.sum_const, nsmul_eq_mul]
        congr 1
        norm_cast
        -- Bijection `{ z : Z | z * u ∈ D } ≃ (D ⊓ Z)` via `z ↦ z * z₀`.
        have hbij : (Finset.univ.filter (fun z : Z => z.1 * u ∈ D)).card =
            Nat.card (D ⊓ Z : Subgroup G) := by
          rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
          refine Nat.card_congr
            { toFun := fun ⟨z, hz⟩ =>
                ⟨(z * z₀).1, (hmem_iff z).mp (Finset.mem_filter.mp hz).2, (z * z₀).2⟩
              invFun := fun ⟨w, hwD, hwZ⟩ =>
                ⟨⟨w, hwZ⟩ * z₀⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (hmem_iff _).mpr (by simpa [mul_assoc] using hwD)⟩⟩
              left_inv := fun ⟨z, _⟩ => by ext; simp [mul_assoc]
              right_inv := fun ⟨w, _, _⟩ => by ext; simp [mul_assoc] }
        exact hbij
      · have hu' : t⁻¹ * g * t ∉ D ⊔ Z := hu
        simp only [hu', ↓reduceDIte, mul_zero]
        apply Finset.sum_eq_zero
        intro z _
        have hnot : z.1 * (t⁻¹ * g * t) ∉ D := by
          intro hD
          apply hu
          have h1 : z.1⁻¹ * (z.1 * (t⁻¹ * g * t)) ∈ D ⊔ Z :=
            Subgroup.mul_mem _ (Subgroup.mem_sup_right (Z.inv_mem z.2)) (Subgroup.mem_sup_left hD)
          simpa [u, mul_assoc] using h1
        simp only [hnot, ↓reduceDIte, mul_zero]
    simp_rw [hinner, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    have hcard := natCard_sup_mul_inf_of_central D Z hZ
    have hDZ0 : (Nat.card (D ⊔ Z : Subgroup G) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hD0 : (Nat.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hZ0 : (Nat.card Z : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hcardC : (Nat.card (D ⊔ Z : Subgroup G) : ℂ) * (Nat.card (D ⊓ Z : Subgroup G) : ℂ) =
        (Nat.card D : ℂ) * (Nat.card Z : ℂ) := by exact_mod_cast hcard
    field_simp [hDZ0, hD0, hZ0]
    linear_combination hcardC
  · -- Uniqueness of `χtilde`
    rintro ψ ⟨hψD, hψZ, _⟩
    ext x
    have hmul : x = ⟨(fd x).1, Subgroup.mem_sup_left (fd x).2⟩ *
        ⟨(fz x).1, Subgroup.mem_sup_right (fz x).2⟩ := Subtype.ext (hfdz x)
    rw [hmul, map_mul, map_mul, hψD, hψZ, hχD, hχZ]

/-! ### Step 3: Central-Character Integral Brauer Theorem (P2 Proposition 4.1) -/

/-- **Central-character integral Brauer induction (P2 Proposition 4.1).**
Let `Jt` be a finite group, `Z ≤ Jt` a central subgroup, `ω : Z →* ℂˣ` a central character,
and `V : FDRep ℂ Jt` a representation acting by `ω` on `Z`. Then `V.character` is an exact
`ℤ`-linear combination of induced 1-dimensional characters `Ind_H^{Jt} ψ` where `Z ≤ H ≤ E ⊔ Z`
for an elementary subgroup `E ≤ Jt`, `H` is solvable, and `ψ|_Z = ω`. -/
theorem thm_G_central_char_brauer_projection {Jt : Type} [Group Jt] [Finite Jt]
    (Z : Subgroup Jt) (hZ : ∀ z ∈ Z, ∀ g : Jt, z * g = g * z) (ω : Z →* ℂˣ)
    (V : FDRep ℂ Jt)
    (hV : ∀ (z : Z) (g : Jt), V.character (z.1 * g) = (ω z : ℂ) * V.character g) :
    V.character ∈ AddSubgroup.closure
      { f : Jt → ℂ |
          ∃ (H : Subgroup Jt) (hZH : Z ≤ H) (ψ : H →* ℂˣ),
            (∃ E : Subgroup Jt, IsElementary E ∧ H ≤ E ⊔ Z) ∧
            Group.IsSolvable H ∧
            (∀ z : Z, ψ ⟨z.1, hZH z.2⟩ = ω z) ∧
            f = Subgroup.indClassFun H fun h => (ψ h : ℂ) } := by
  let Target : AddSubgroup (Jt → ℂ) := AddSubgroup.closure
    { f : Jt → ℂ |
        ∃ (H : Subgroup Jt) (hZH : Z ≤ H) (ψ : H →* ℂˣ),
          (∃ E : Subgroup Jt, IsElementary E ∧ H ≤ E ⊔ Z) ∧
          Group.IsSolvable H ∧
          (∀ z : Z, ψ ⟨z.1, hZH z.2⟩ = ω z) ∧
          f = Subgroup.indClassFun H fun h => (ψ h : ℂ) }
  have hbrauer := thm_G_brauer_elementary_linear_induction V
  rw [← centralProj_fixed_of_centralChar Z ω V.character hV]
  have hmap : (AddSubgroup.closure
      { f : Jt → ℂ |
          ∃ (D : Subgroup Jt) (χ : D →* ℂˣ),
            (∃ E : Subgroup Jt, IsElementary E ∧ D ≤ E) ∧
            f = Subgroup.indClassFun D fun d => (χ d : ℂ) }).map (centralProj Z ω) ≤ Target := by
    rw [AddSubgroup.map_le_iff_le_comap, AddSubgroup.closure_le]
    rintro f ⟨D, χ, ⟨E, hE, hDE⟩, rfl⟩
    show centralProj Z ω (Subgroup.indClassFun D fun d => (χ d : ℂ)) ∈ Target
    by_cases hagree : ∀ (z : Z) (hz : z.1 ∈ D), χ ⟨z.1, hz⟩ = ω z
    · rcases centralProj_indClassFun_eq_ind_sup Z hZ ω D χ hagree with
        ⟨χtilde, ⟨_, hχZ, hproj⟩, _⟩
      rw [hproj]
      -- `D ⊔ Z` is solvable because `Z` is central (hence normal and abelian) and `(D ⊔ Z) / Z`
      -- is a quotient of `D ≤ E` (nilpotent, hence solvable).
      have hsolv : Group.IsSolvable (D ⊔ Z : Subgroup Jt) := by
        have hEnilp : Group.IsNilpotent E := hE.isNilpotent
        have : Group.IsSolvable E := inferInstance
        have : Group.IsSolvable (D.subgroupOf E) := inferInstance
        have : Group.IsSolvable D :=
          Group.isSolvable_of_surjective
            (f := (Subgroup.subgroupOfEquivOfLe hDE).toMonoidHom)
            (Subgroup.subgroupOfEquivOfLe hDE).surjective
        let _ : CommGroup Z :=
          { mul_comm := fun a b => Subtype.ext (hZ a.1 a.2 b.1) }
        have : Group.IsSolvable Z := inferInstance
        let φ : D × Z →* (D ⊔ Z : Subgroup Jt) :=
          { toFun := fun p => ⟨p.1.1 * p.2.1,
              Subgroup.mul_mem _ (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩
            map_one' := by ext; simp
            map_mul' := fun p q => by
              ext
              change (p.1.1 * q.1.1) * (p.2.1 * q.2.1) = (p.1.1 * p.2.1) * (q.1.1 * q.2.1)
              have hc : q.1.1 * p.2.1 = p.2.1 * q.1.1 := (hZ p.2.1 p.2.2 q.1.1).symm
              calc (p.1.1 * q.1.1) * (p.2.1 * q.2.1)
                  = p.1.1 * (q.1.1 * p.2.1) * q.2.1 := by group
                _ = p.1.1 * (p.2.1 * q.1.1) * q.2.1 := by rw [hc]
                _ = (p.1.1 * p.2.1) * (q.1.1 * q.2.1) := by group }
        have hsurj : Function.Surjective φ := by
          let S : Subgroup Jt :=
            { carrier := { g | ∃ d ∈ D, ∃ z ∈ Z, g = d * z }
              one_mem' := ⟨1, D.one_mem, 1, Z.one_mem, (mul_one 1).symm⟩
              mul_mem' := by
                rintro _ _ ⟨d₁, hd₁, z₁, hz₁, rfl⟩ ⟨d₂, hd₂, z₂, hz₂, rfl⟩
                refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, z₁ * z₂, Z.mul_mem hz₁ hz₂, ?_⟩
                have hc : z₁ * d₂ = d₂ * z₁ := hZ z₁ hz₁ d₂
                calc (d₁ * z₁) * (d₂ * z₂) = d₁ * (z₁ * d₂) * z₂ := by group
                  _ = d₁ * (d₂ * z₁) * z₂ := by rw [hc]
                  _ = (d₁ * d₂) * (z₁ * z₂) := by group
              inv_mem' := by
                rintro _ ⟨d, hd, z, hz, rfl⟩
                refine ⟨d⁻¹, D.inv_mem hd, z⁻¹, Z.inv_mem hz, ?_⟩
                rw [mul_inv_rev]; exact hZ z⁻¹ (Z.inv_mem hz) d⁻¹ }
          have hle : D ⊔ Z ≤ S := sup_le
            (fun d hd => ⟨d, hd, 1, Z.one_mem, (mul_one d).symm⟩)
            (fun z hz => ⟨1, D.one_mem, z, hz, (one_mul z).symm⟩)
          intro ⟨x, hx⟩
          rcases hle hx with ⟨d, hd, z, hz, hdz⟩
          exact ⟨(⟨d, hd⟩, ⟨z, hz⟩), Subtype.ext hdz.symm⟩
        exact Group.isSolvable_of_surjective hsurj
      exact AddSubgroup.subset_closure
        ⟨D ⊔ Z, le_sup_right, χtilde, ⟨E, hE, sup_le_sup_right hDE Z⟩, hsolv, hχZ, rfl⟩
    · push Not at hagree
      rcases hagree with ⟨z, hzD, hne⟩
      rw [centralProj_indClassFun_eq_zero_of_ne Z hZ ω D χ ⟨z, hzD, hne⟩]
      exact Target.zero_mem
  exact hmap ⟨V.character, hbrauer, rfl⟩

/-! ### Step 4: Fiber-Product Scalar-Kernel Cancellation on Each Projected Term (P2 Proposition 4.1) -/

/-- On each projected Brauer term `(H, hZH, ψ)` with `q.ker ≤ H` and `ψ|_{q.ker} = ω`, twisting
by the fiber-product scalar ratio cancels `q.ker` and produces a unique 1-dimensional character
`φ : ((H.map q).comap π) →* ℂˣ` on the exact inverse-image subgroup in `S`. -/
theorem thm_G_fiber_product_descent_on_projected_terms
    {S Jt J : Type} [Group S] [Group Jt] [Group J]
    (π : S →* J) (q : Jt →* J)
    {a : ℕ} (ha : 1 ≤ a)
    (ρ : S →* Matrix.GeneralLinearGroup (Fin a) ℂ)
    (ρt : Jt →* Matrix.GeneralLinearGroup (Fin a) ℂ)
    (ω : q.ker →* ℂˣ)
    (hω : ∀ z : q.ker, (ρt z.1 : Matrix (Fin a) (Fin a) ℂ) = (ω z : ℂ) • 1)
    (hproj : ∀ (s : S) (jt : Jt), π s = q jt →
      ∃ c : ℂˣ, (ρ s : Matrix (Fin a) (Fin a) ℂ) = (c : ℂ) • (ρt jt : Matrix (Fin a) (Fin a) ℂ))
    (H : Subgroup Jt) (hkerH : q.ker ≤ H) (ψ : H →* ℂˣ)
    (hψω : ∀ z : q.ker, ψ ⟨z.1, hkerH z.2⟩ = ω z) :
    ∃! φ : ((H.map q).comap π) →* ℂˣ,
      ∀ (s : (H.map q).comap π) (jt : H), π s.1 = q jt.1 →
        (φ s : ℂ) • (ρt jt.1 : Matrix (Fin a) (Fin a) ℂ) =
          (ψ jt : ℂ) • (ρ s.1 : Matrix (Fin a) (Fin a) ℂ) := by
  have huniq_smul : ∀ (jt : Jt) (c₁ c₂ : ℂˣ),
      (c₁ : ℂ) • (ρt jt : Matrix (Fin a) (Fin a) ℂ) =
        (c₂ : ℂ) • (ρt jt : Matrix (Fin a) (Fin a) ℂ) → c₁ = c₂ := by
    intro jt c₁ c₂ heq
    have hmul := congrArg (· * (ρt jt).inv) heq
    rw [Matrix.smul_mul, Matrix.smul_mul, (ρt jt).val_inv] at hmul
    have hent := congrArg (fun M : Matrix (Fin a) (Fin a) ℂ => M ⟨0, ha⟩ ⟨0, ha⟩) hmul
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hent
    exact Units.ext hent
  have hlift : ∀ s : (H.map q).comap π, ∃ jt : H, π s.1 = q jt.1 := by
    intro s
    rcases s.2 with ⟨x, hxH, hqx⟩
    exact ⟨⟨x, hxH⟩, hqx.symm⟩
  have hex_val : ∀ s : (H.map q).comap π, ∃ u : ℂˣ,
      ∀ jt : H, π s.1 = q jt.1 →
        (u : ℂ) • (ρt jt.1 : Matrix (Fin a) (Fin a) ℂ) =
          (ψ jt : ℂ) • (ρ s.1 : Matrix (Fin a) (Fin a) ℂ) := by
    intro s
    rcases hlift s with ⟨jt₀, hjt₀⟩
    rcases hproj s.1 jt₀.1 hjt₀ with ⟨c₀, hc₀⟩
    refine ⟨ψ jt₀ * c₀, fun jt hjt => ?_⟩
    have hzker : jt.1 * jt₀.1⁻¹ ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ← hjt, ← hjt₀, mul_inv_cancel]
    let z : q.ker := ⟨jt.1 * jt₀.1⁻¹, hzker⟩
    have hjt_eq : jt = ⟨z.1, hkerH z.2⟩ * jt₀ := by
      apply Subtype.ext; change jt.1 = (jt.1 * jt₀.1⁻¹) * jt₀.1; group
    have hjt_val : jt.1 = z.1 * jt₀.1 := congrArg Subtype.val hjt_eq
    have hρt_eq : (ρt jt.1 : Matrix (Fin a) (Fin a) ℂ) =
        (ω z : ℂ) • (ρt jt₀.1 : Matrix (Fin a) (Fin a) ℂ) := by
      rw [hjt_val, map_mul]
      change (ρt z.1).val * (ρt jt₀.1).val = _
      rw [hω z, Matrix.smul_mul, Matrix.one_mul]
    rw [hρt_eq, hjt_eq, map_mul, hψω z, hc₀, Units.val_mul, Units.val_mul,
      smul_smul, smul_smul]
    congr 1
    ring
  choose f hf using hex_val
  let φ : ((H.map q).comap π) →* ℂˣ :=
    { toFun := f
      map_one' := by
        apply huniq_smul 1
        have h1 := hf 1 1 (by simp)
        simpa using h1
      map_mul' := fun s₁ s₂ => by
        rcases hlift s₁ with ⟨jt₁, hjt₁⟩
        rcases hlift s₂ with ⟨jt₂, hjt₂⟩
        have h12 : π (s₁ * s₂).1 = q (jt₁ * jt₂).1 := by
          change π (s₁.1 * s₂.1) = q (jt₁.1 * jt₂.1)
          rw [map_mul, map_mul, hjt₁, hjt₂]
        apply huniq_smul (jt₁ * jt₂).1
        have hlhs := hf (s₁ * s₂) (jt₁ * jt₂) h12
        have h1 := hf s₁ jt₁ hjt₁
        have h2 := hf s₂ jt₂ hjt₂
        rw [hlhs, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, map_mul]
        change ((ψ jt₁ * ψ jt₂ : ℂˣ) : ℂ) • ((ρ s₁.1).val * (ρ s₂.1).val) =
          ((f s₁ * f s₂ : ℂˣ) : ℂ) • ((ρt jt₁.1).val * (ρt jt₂.1).val)
        rw [Units.val_mul, Units.val_mul]
        calc ((ψ jt₁ : ℂ) * (ψ jt₂ : ℂ)) • ((ρ s₁.1).val * (ρ s₂.1).val)
            = ((ψ jt₁ : ℂ) • (ρ s₁.1).val) * ((ψ jt₂ : ℂ) • (ρ s₂.1).val) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          _ = ((f s₁ : ℂ) • (ρt jt₁.1).val) * ((f s₂ : ℂ) • (ρt jt₂.1).val) := by
              rw [← h1, ← h2]
          _ = ((f s₁ : ℂ) * (f s₂ : ℂ)) • ((ρt jt₁.1).val * (ρt jt₂.1).val) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul] }
  refine ⟨φ, hf, fun φ' hφ' => ?_⟩
  ext s
  rcases hlift s with ⟨jt, hjt⟩
  have heq : (φ' s : ℂ) • (ρt jt.1 : Matrix (Fin a) (Fin a) ℂ) =
      (φ s : ℂ) • (ρt jt.1 : Matrix (Fin a) (Fin a) ℂ) := by
    rw [hφ' s jt hjt]
    exact (hf s jt hjt).symm
  exact congrArg Units.val (huniq_smul jt.1 (φ' s) (φ s) heq)

/-! ### Step 5: Elementarity of the Projected Subgroup `q(H) ≤ J` (P2 Proposition 4.1) -/

/-- Homomorphic images of finite `p`-elementary groups are `p`-elementary. -/
theorem isPElementary_of_surjective {G H : Type*} [Group G] [Group H] [Finite G]
    {p : ℕ} [Fact p.Prime] (h : IsPElementary p G) (f : G →* H) (hf : Function.Surjective f) :
    IsPElementary p H := by
  obtain ⟨C, P, hC, hCp, hP, hcomm, hcompl⟩ := isPElementary_def.mp h
  let C' : Subgroup H := C.map f
  let P' : Subgroup H := P.map f
  let fC : C →* C' :=
    { toFun := fun c => ⟨f c.1, ⟨c.1, c.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun a b => Subtype.ext (map_mul f a.1 b.1) }
  have hfC : Function.Surjective fC := by
    rintro ⟨y, c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩
  have hC'cyc : IsCyclic C' := isCyclic_of_surjective (hH := hC) fC hfC
  have hC'dvd : Nat.card C' ∣ Nat.card C := by
    have hcard := Subgroup.card_mul_index fC.ker
    have hidx : fC.ker.index = Nat.card C' := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hfC]
      exact Nat.card_congr Subgroup.topEquiv.toEquiv
    rw [hidx] at hcard
    exact ⟨Nat.card fC.ker, by linarith⟩
  have hC'p : ¬ p ∣ Nat.card C' := fun hdvd => hCp (hdvd.trans hC'dvd)
  have hP' : IsPGroup p P' := hP.map f
  have hcomm' : ∀ c ∈ C', ∀ x ∈ P', Commute c x := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨x, hx, rfl⟩
    exact (hcomm c hc x hx).map f
  have hdisj' : Disjoint C' P' := disjoint_of_not_dvd_natCard_of_isPGroup hC'p hP'
  have hsup' : C' ⊔ P' = ⊤ := by
    rw [← Subgroup.map_sup, hcompl.sup_eq_top, Subgroup.map_top_of_surjective f hf]
  refine isPElementary_def.mpr ⟨C', P', hC'cyc, hC'p, hP', hcomm',
    Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj' ?_⟩
  have hnorm' : C' ≤ Subgroup.normalizer (P' : Set H) :=
    le_trans (fun c hc => Subgroup.mem_centralizer_iff.2 fun y hy => (hcomm' c hc y hy).symm.eq)
      (Subgroup.centralizer_le_normalizer _)
  rw [← Subgroup.coe_mul_of_left_le_normalizer_right C' P' hnorm', hsup', Subgroup.coe_top]

/-- Homomorphic images of finite elementary groups are elementary. -/
theorem isElementary_of_surjective {G H : Type*} [Group G] [Group H] [Finite G]
    (h : IsElementary G) (f : G →* H) (hf : Function.Surjective f) :
    IsElementary H := by
  obtain ⟨p, hp, hG⟩ := isElementary_def.mp h
  have : Fact p.Prime := ⟨hp⟩
  exact isElementary_def.mpr ⟨p, hp, isPElementary_of_surjective hG f hf⟩

/-- **Elementarity of the projected subgroup in `J` (P2 Proposition 4.1).**
For any homomorphism `q : Jt →* J` from a finite group `Jt`, if `E ≤ Jt` is elementary and
`H ≤ E ⊔ q.ker`, then `H.map q ≤ E.map q` and `H.map q` is itself an elementary subgroup of `J`. -/
theorem thm_G_projected_subgroup_isElementary {Jt J : Type} [Group Jt] [Group J] [Finite Jt]
    (q : Jt →* J) (E H : Subgroup Jt) (hE : IsElementary E) (hH : H ≤ E ⊔ q.ker) :
    H.map q ≤ E.map q ∧ IsElementary (H.map q) := by
  have hker_bot : q.ker.map q = ⊥ :=
    eq_bot_iff.mpr fun y ⟨x, hx, hxy⟩ => Subgroup.mem_bot.mpr (hxy ▸ hx)
  have hle : H.map q ≤ E.map q := by
    calc H.map q ≤ (E ⊔ q.ker).map q := Subgroup.map_mono hH
      _ = E.map q ⊔ q.ker.map q := Subgroup.map_sup E q.ker q
      _ = E.map q ⊔ ⊥ := by rw [hker_bot]
      _ = E.map q := sup_bot_eq _
  let qE : E →* E.map q :=
    { toFun := fun e => ⟨q e.1, ⟨e.1, e.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one q)
      map_mul' := fun a b => Subtype.ext (map_mul q a.1 b.1) }
  have hqE : Function.Surjective qE := by
    rintro ⟨y, e, he, rfl⟩
    exact ⟨⟨e, he⟩, rfl⟩
  have hEmap : IsElementary (E.map q) := isElementary_of_surjective hE qE hqE
  have hHmap : IsElementary (H.map q) := by
    obtain ⟨p, hp, hEp⟩ := isElementary_def.mp hEmap
    have : Fact p.Prime := ⟨hp⟩
    exact isElementary_def.mpr ⟨p, hp,
      hEp.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)⟩
  exact ⟨hle, hHmap⟩

/-- **Full Theorem G algebraic descent package (P2 Proposition 4.1).**
For a finite group `Jt` with central kernel `q.ker` of `q : Jt →* J`, any `V : FDRep ℂ Jt` acting
by `ω` on `q.ker` belongs to the `ℤ`-linear span of induced 1-dimensional characters `Ind_H^{Jt} ψ`
over solvable subgroups `q.ker ≤ H ≤ Jt` whose projected image `H.map q ≤ J` is elementary, with
`ψ|_{q.ker} = ω`, and each term descends uniquely via fiber-product scalar-kernel cancellation to a
1-dimensional character `φ : ((H.map q).comap π) →* ℂˣ` on the preimage subgroup in `S`. -/
theorem thm_G_central_char_brauer_full_descent
    {S Jt J : Type} [Group S] [Group Jt] [Group J] [Finite Jt]
    (π : S →* J) (q : Jt →* J)
    (hker_central : ∀ z ∈ q.ker, ∀ g : Jt, z * g = g * z)
    {a : ℕ} (ha : 1 ≤ a)
    (ρ : S →* Matrix.GeneralLinearGroup (Fin a) ℂ)
    (ρt : Jt →* Matrix.GeneralLinearGroup (Fin a) ℂ)
    (ω : q.ker →* ℂˣ)
    (hω : ∀ z : q.ker, (ρt z.1 : Matrix (Fin a) (Fin a) ℂ) = (ω z : ℂ) • 1)
    (hproj : ∀ (s : S) (jt : Jt), π s = q jt →
      ∃ c : ℂˣ, (ρ s : Matrix (Fin a) (Fin a) ℂ) = (c : ℂ) • (ρt jt : Matrix (Fin a) (Fin a) ℂ))
    (V : FDRep ℂ Jt)
    (hV : ∀ (z : q.ker) (g : Jt), V.character (z.1 * g) = (ω z : ℂ) * V.character g) :
    V.character ∈ AddSubgroup.closure
      { f : Jt → ℂ |
          ∃ (H : Subgroup Jt) (hkerH : q.ker ≤ H) (ψ : H →* ℂˣ),
            Group.IsSolvable H ∧
            IsElementary (H.map q) ∧
            (∀ z : q.ker, ψ ⟨z.1, hkerH z.2⟩ = ω z) ∧
            (∃! φ : ((H.map q).comap π) →* ℂˣ,
              ∀ (s : (H.map q).comap π) (jt : H), π s.1 = q jt.1 →
                (φ s : ℂ) • (ρt jt.1 : Matrix (Fin a) (Fin a) ℂ) =
                  (ψ jt : ℂ) • (ρ s.1 : Matrix (Fin a) (Fin a) ℂ)) ∧
            f = Subgroup.indClassFun H fun h => (ψ h : ℂ) } := by
  have hmem := thm_G_central_char_brauer_projection q.ker hker_central ω V hV
  refine AddSubgroup.closure_mono ?_ hmem
  rintro f ⟨H, hkerH, ψ, ⟨E, hE, hHE⟩, hsolv, hψω, rfl⟩
  exact ⟨H, hkerH, ψ, hsolv,
    (thm_G_projected_subgroup_isElementary q E H hE hHE).2,
    hψω,
    thm_G_fiber_product_descent_on_projected_terms π q ha ρ ρt ω hω hproj H hkerH ψ hψω,
    rfl⟩

end PermanentAutomorphyTauCeti
