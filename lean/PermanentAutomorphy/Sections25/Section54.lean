-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PermanentAutomorphy.Core
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

public section

/-!
# Unconditional Core Engine (§5.3)

Complete proof of `lem_5_4_unipotent_block_and_unit_twist`:
1. Scaling a standard nilpotent Jordan block `N_n` by a nonzero natural ramification index `e`
   in characteristic zero preserves `((e : K) • N_n)^n = 0`, `((e : K) • N_n)^(n-1) ≠ 0`, and
   `finrank K (ker ((e : K) • N_n)) = 1`.
2. Any complex root `α` of a finite-order value `ζ` (`α^n = ζ`, `ζ^k = 1`, `n, k > 0`) satisfies
   `α^(n * k) = 1` and `‖α‖ = 1`.
-/

namespace PermanentAutomorphy

open scoped BigOperators

private lemma jordanNilp_pow_apply {K : Type*} [CommRing K] (n : ℕ) :
    ∀ (r : ℕ) (i j : Fin n),
      (jordanNilp n K ^ r) i j = if (i : ℕ) + r = (j : ℕ) then 1 else 0 := by
  intro r
  induction r with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply, add_zero, Fin.ext_iff]
  | succ r ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    have hterm : ∀ t : Fin n,
        (jordanNilp n K ^ r) i t * jordanNilp n K t j =
          if (i : ℕ) + r = (t : ℕ) ∧ (t : ℕ) + 1 = (j : ℕ) then 1 else 0 := by
      intro t
      rw [ih i t]
      simp only [jordanNilp, Matrix.of_apply]
      split_ifs <;> simp_all
    simp_rw [hterm]
    by_cases hij : (i : ℕ) + (r + 1) = (j : ℕ)
    · simp only [hij, ↓reduceIte]
      have hlt : (i : ℕ) + r < n := by omega
      let t₀ : Fin n := ⟨(i : ℕ) + r, hlt⟩
      rw [Finset.sum_eq_single t₀]
      · simp [t₀]; omega
      · intro t _ hne
        have hnot : ¬ ((i : ℕ) + r = (t : ℕ) ∧ (t : ℕ) + 1 = (j : ℕ)) := by
          intro ⟨h1, _⟩
          apply hne
          ext
          exact h1.symm
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ t₀) h
    · simp only [hij, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro t _
      have hnot : ¬ ((i : ℕ) + r = (t : ℕ) ∧ (t : ℕ) + 1 = (j : ℕ)) := by
        intro ⟨h1, h2⟩
        omega
      simp [hnot]

theorem lem_5_4_unipotent_block_and_unit_twist :
    (∀ {K : Type*} [Field K] [CharZero K] (n e : ℕ), 1 ≤ n → e ≠ 0 →
      ((e : K) • jordanNilp n K) ^ n = 0 ∧
      ((e : K) • jordanNilp n K) ^ (n - 1) ≠ 0 ∧
      Module.finrank K (LinearMap.ker (Matrix.toLin' ((e : K) • jordanNilp n K))) = 1) ∧
    (∀ (α ζ : ℂ) (n k : ℕ), 0 < n → 0 < k → α ^ n = ζ → ζ ^ k = 1 →
      α ^ (n * k) = 1 ∧ ‖α‖ = 1) := by
  constructor
  · intro K _ _ n e hn he
    have heK : (e : K) ≠ 0 := Nat.cast_ne_zero.mpr he
    refine ⟨?_, ?_, ?_⟩
    · rw [smul_pow]
      ext i j
      rw [Matrix.smul_apply, jordanNilp_pow_apply n n i j]
      have hne : (i : ℕ) + n ≠ (j : ℕ) := by omega
      simp [hne]
    · intro h0
      rw [smul_pow] at h0
      let i₀ : Fin n := ⟨0, by omega⟩
      let j₀ : Fin n := ⟨n - 1, by omega⟩
      have hent := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i₀ j₀) h0
      rw [Matrix.smul_apply, jordanNilp_pow_apply n (n - 1) i₀ j₀] at hent
      have heq : (i₀ : ℕ) + (n - 1) = (j₀ : ℕ) := by simp [i₀, j₀]
      simp only [heq, ↓reduceIte, Matrix.zero_apply, smul_eq_mul, mul_one] at hent
      exact pow_ne_zero (n - 1) heK hent
    · let e₀ : Fin n → K := Pi.single ⟨0, by omega⟩ 1
      have he₀_ne : e₀ ≠ 0 := by
        intro h
        have h0 := congrArg (fun f : Fin n → K => f ⟨0, by omega⟩) h
        simp [e₀] at h0
      have hker_eq : LinearMap.ker (Matrix.toLin' ((e : K) • jordanNilp n K)) = K ∙ e₀ := by
        ext v
        rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
        constructor
        · intro hv
          refine ⟨v ⟨0, by omega⟩, ?_⟩
          ext i
          by_cases hi : (i : ℕ) = 0
          · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
            rw [hi0]
            simp [e₀]
          · have hprev_lt : (i : ℕ) - 1 < n := by omega
            let ip : Fin n := ⟨(i : ℕ) - 1, hprev_lt⟩
            have hv_ip := congrArg (fun f : Fin n → K => f ip) hv
            change (((e : K) • jordanNilp n K).mulVec v) ip = 0 at hv_ip
            rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at hv_ip
            have hmul : (jordanNilp n K).mulVec v ip = v i := by
              rw [Matrix.mulVec, dotProduct]
              rw [Finset.sum_eq_single i]
              · simp only [jordanNilp, Matrix.of_apply, ip]
                have : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
                simp [this]
              · intro j _ hji
                simp only [jordanNilp, Matrix.of_apply, ip]
                have : (i : ℕ) - 1 + 1 ≠ (j : ℕ) := by
                  intro h
                  apply hji
                  ext
                  omega
                simp [this]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [hmul] at hv_ip
            have hvi : v i = 0 := (mul_eq_zero.mp hv_ip).resolve_left heK
            have hine : i ≠ ⟨0, by omega⟩ := fun h => hi (congrArg Fin.val h)
            simp [e₀, Pi.single_eq_of_ne hine, hvi]
        · rintro ⟨c, rfl⟩
          ext i
          change (((e : K) • jordanNilp n K).mulVec (c • e₀)) i = 0
          rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply,
            smul_eq_mul, smul_eq_mul]
          have h0 : (jordanNilp n K).mulVec e₀ i = 0 := by
            rw [Matrix.mulVec, dotProduct]
            apply Finset.sum_eq_zero
            intro j _
            by_cases hj : j = ⟨0, by omega⟩
            · subst hj
              simp [jordanNilp]
            · simp [e₀, Pi.single_eq_of_ne hj]
          rw [h0, mul_zero, mul_zero]
      rw [hker_eq]
      exact finrank_span_singleton he₀_ne
  · intro α ζ n k hn hk hα hζ
    have hpow : α ^ (n * k) = 1 := by
      rw [pow_mul, hα, hζ]
    refine ⟨hpow, ?_⟩
    have hnorm : ‖α‖ ^ (n * k) = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hnk_pos : 0 < n * k := Nat.mul_pos hn hk
    have hnn : 0 ≤ ‖α‖ := norm_nonneg α
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖α‖ ^ (n * k) < 1 ^ (n * k) :=
        pow_lt_pow_left₀ hlt hnn hnk_pos.ne'
      rw [one_pow, hnorm] at this
      exact lt_irrefl 1 this
    · have : 1 ^ (n * k) < ‖α‖ ^ (n * k) :=
        pow_lt_pow_left₀ hgt zero_le_one hnk_pos.ne'
      rw [one_pow, hnorm] at this
      exact lt_irrefl 1 this

end PermanentAutomorphy
