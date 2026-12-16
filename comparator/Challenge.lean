-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PermanentAutomorphy.Core

public section

/-!
# Comparator Challenge Statements

The signatures cover the universal tower (P1) and joint Sato–Tate (P2) papers.
The comparator checks them against the declarations exported by
`PermanentAutomorphy`.

- Part I (P1 §§2–5): `9` unconditional pure-Mathlib core engines.
- Part II (P1 §§6–7 and P2 §§2–4): `9` unconditional pure-Mathlib core engines.
- Part III: `2` interface inhabitation witnesses (`nv_*`).
- Part IV: `8` multi-step conditional headline deductions covering Theorems A–G and Corollary H.
-/

namespace PermanentAutomorphy

open scoped BigOperators Polynomial

/-! ### Part I: Unconditional Core Engines (P1 §§2–5) -/

/-- P1 Lemma 2.1 and Appendices A.1 and A.3: temperedness forces `b = 0`, semisimplified Weil support uniquely
recovers tempered string multisets, boundary `|b| = 1/2` breaks uniqueness, `Sym^m` exponents
are strictly monotone, and Hilbert arithmetic parity `k + w` is odd (`(-1)^(k+w) = -1`). -/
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
  sorry

/-- P1 Lemma 2.2 and §4.3: Schur scalar-ratio descent produces a quotient 1-dimensional character
`G / N → Kˣ`, and uniform strict half-bound across all positive `Sym^m` forces `b = 0`. -/
theorem lem_2_2_cyclic_descent_and_tempered_sym_power :
    (∀ {G K n : Type*} [Group G] [Field K] [Fintype n] [DecidableEq n] [Nonempty n]
      (N : Subgroup G) [N.Normal] (ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup n K),
      (∀ x ∈ N, ρ₁ x = ρ₂ x) →
      (∀ g : G, ∃ c : Kˣ, (ρ₂ g : Matrix n n K) = (c : K) • (ρ₁ g : Matrix n n K)) →
      ∃ χ : G ⧸ N →* Kˣ, ∀ g : G,
        (ρ₂ g : Matrix n n K) = (χ (QuotientGroup.mk g) : K) • (ρ₁ g : Matrix n n K)) ∧
    (∀ b : ℝ, (∀ m : ℕ, 0 < m → |(m : ℝ) * b| < (1 : ℝ) / 2) → b = 0) := by
  sorry

/-- Lemma 3.1 (§3.1): a 2-transitive subgroup of `S_a` containing a transposition equals `S_a`,
algebraic double-root pencil `s₁ + t s₀` exhibits exact order-2 branching at `r` when
`s₁(X) = (X - r)² q(X)` (`q(r) ≠ 0`, `s₀(r) ≠ 0`), plus numerical Riemann–Roch and Bertini
dimension bounds. -/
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
  sorry

/-- Section 3.2, Eqs. (3.1)–(3.3): for `a ≥ 5` and a Sylow 2-subgroup `H` of `S_a`, `[S_a : H]` is odd,
`H` is core-free (`normalCore H = ⊥`), `H` is solvable, and `A_a ⊔ H = S_a`. -/
theorem lem_3_2_sylow2_odd_corefree_solvable :
    ∀ {a : ℕ}, 5 ≤ a → ∀ (H : Sylow 2 (Equiv.Perm (Fin a))),
      Odd H.toSubgroup.index ∧
      normalCore H.toSubgroup = ⊥ ∧
      Group.IsSolvable H.toSubgroup ∧
      alternatingGroup (Fin a) ⊔ H.toSubgroup = ⊤ := by
  sorry

/-- Section 3.3, Lemma 3.2: Legendre auxiliary curve `y² = x(x - 1)(x - λ)` — multiplicative valuation-2
discriminant and unit `c₄` at `v_r(λ) = 1`, split tangents at `q ≡ 1 (mod 4)`, exact zero-trace
affine point count `s` on `y² = x³ - x` at `s ≡ 3 (mod 4)`, and Frobenius irreducibility when
`-s` is nonsquare mod `ℓ`. -/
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
  sorry

/-- Section 4.1, Eq. (4.1) & Lemma 4.1: conjugation-product inclusion in totally real extensions,
`K`-line stabilizer dichotomy for `N = ⟨(g s g⁻¹)(h s h⁻¹)⟩` in `GL₂(K)` (`char K ≠ 2`),
persistence of `SL₂(𝔽_p)` in `N`, and perfection of `SL₂(𝔽_p)` for `p ≥ 5`. -/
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
  sorry

/-- Section 5.1, Eq. (5.1): for even rank `2m ≥ 2` and a finite field `k` with `char k ≠ 2` and
`|k| > 3`, symplectic transvections belong to and generate `Sp_{2m}(k)`, `Sp_{2m}(k)` persists
in `conjProdSubgroup G (sympInvolution m k)`, `Sp_{2m}(k)` is perfect, and its natural `k`-module
is irreducible. -/
theorem thm_5_1_symplectic_persistence_transvections_perfect :
    ∀ {m : ℕ}, 1 ≤ m →
    ∀ {k : Type*} [Field k] [Fintype k] [DecidableEq k],
      ringChar k ≠ 2 → 3 < Fintype.card k →
      (∀ (v : Fin m ⊕ Fin m → k) (a : k),
        sympTransvection v a ∈ Matrix.symplecticGroup (Fin m) k) ∧
      (Subgroup.closure
        { T : Matrix.GeneralLinearGroup (Fin m ⊕ Fin m) k |
            ∃ (v : Fin m ⊕ Fin m → k) (a : k),
              (T : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) k) = sympTransvection v a } =
        spInGL m k) ∧
      (∀ (G : Subgroup (Matrix.GeneralLinearGroup (Fin m ⊕ Fin m) k)),
        spInGL m k ≤ G → sympInvolution m k ∈ G →
        spInGL m k ≤ conjProdSubgroup G (sympInvolution m k)) ∧
      (⁅spInGL m k, spInGL m k⁆ = spInGL m k) ∧
      (∀ W : Submodule k (Fin m ⊕ Fin m → k),
        (∀ g ∈ spInGL m k, ∀ v ∈ W,
          (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) k).mulVec v ∈ W) →
        W = ⊥ ∨ W = ⊤) := by
  sorry

/-- Section 5.2, Lemma 5.1: for odd degree `d = 2k + 1` (even rank `d + 1 = 2(k + 1)`), prime
`q > 2(d + 2)`, and any field extension `K / 𝔽_q`, `symPowMat d` defines a multiplicative
`SL₂(𝔽_q)`-representation on `K^{d+1}` that is irreducible and preserves the canonical
nondegenerate alternating pairing `symPowPairing d`. -/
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
  sorry

/-- Section 5.3: scaling a single unipotent Jordan block of size `n` by a nonzero ramification
index `e` in characteristic zero preserves its exact nilpotency index `n` and 1-dimensional
kernel, and a complex root of a finite-order value has finite order and unit complex norm. -/
theorem lem_5_4_unipotent_block_and_unit_twist :
    (∀ {K : Type*} [Field K] [CharZero K] (n e : ℕ), 1 ≤ n → e ≠ 0 →
      ((e : K) • jordanNilp n K) ^ n = 0 ∧
      ((e : K) • jordanNilp n K) ^ (n - 1) ≠ 0 ∧
      Module.finrank K (LinearMap.ker (Matrix.toLin' ((e : K) • jordanNilp n K))) = 1) ∧
    (∀ (α ζ : ℂ) (n k : ℕ), 0 < n → 0 < k → α ^ n = ζ → ζ ^ k = 1 →
      α ^ (n * k) = 1 ∧ ‖α‖ = 1) := by
  sorry

/-! ### Part II: Unconditional Core Engines (P1 §§6–7 and P2 §§2–4) -/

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
  sorry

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
  sorry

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
  sorry

/-- P2 §2.1, Eq. (2.1): `WreathG W b c = (U ⋊ V) ⋊ W` is solvable whenever `W` is solvable,
and for prime `b > |W|` no nontrivial subgroup `D ≤ W` is subnormal in `WreathG W b c`. -/
theorem thm_8_1_wreath_no_subnormal_delta :
    ∀ {W : Type*} [Group W] [Fintype W] (b c : ℕ),
      (Group.IsSolvable W → Group.IsSolvable (WreathG W b c)) ∧
      (Nat.Prime b → Fintype.card W < b →
        ∀ D : Subgroup W,
          IsSubnormal (D.map (SemidirectProduct.inr : W →* WreathG W b c)) →
          D = ⊥) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-! ### Part III: Interface Inhabitation Witnesses -/

/-- Individual inhabitation witnesses for all eight typed external-theorem interfaces. -/
theorem nv_all_individual_inputs :
    Nonempty ThmAInput ∧ Nonempty ThmBInput ∧ Nonempty ThmCInput ∧ Nonempty ThmDInput ∧
    Nonempty ThmEInput ∧ Nonempty ThmFInput ∧ Nonempty ThmGInput ∧ Nonempty CorHInput := by
  sorry

/-- Joint inhabitation witness for the combined 8-tuple of all typed external-theorem interfaces. -/
theorem nv_joint_all_inputs :
    Nonempty (ThmAInput × ThmBInput × ThmCInput × ThmDInput ×
      ThmEInput × ThmFInput × ThmGInput × CorHInput) := by
  sorry

/-! ### Part IV: Multi-Step Conditional Headline Deductions (Theorems A–G and Corollary H) -/

/-- Theorem A (P1 §§1.1, 4.1–4.3): permanent strong realizations over every totally real or CM
overfield containing `FB` (by case split on `excJ` and real-vs-CM base change), AND with
`B = ℚ` (no `ContainsFB` assumption) outside `excJ` (Theorem A(1)). -/
theorem thm_A_permanent_potential_automorphy_totally_real (inp : ThmAInput) :
    (∀ (U : inp.FieldType), (inp.IsTotallyReal U ∨ inp.IsCM U) → inp.ContainsFB U →
      ∀ (E : inp.CurveType) (m : ℕ), 1 ≤ m → inp.HasStrongSym E m U) ∧
    (∀ (U : inp.FieldType), (inp.IsTotallyReal U ∨ inp.IsCM U) →
      ∀ (E : inp.CurveType), inp.jInv E ∉ inp.excJ →
        ∀ (m : ℕ), 1 ≤ m → inp.HasStrongSym E m U) := by
  sorry

/-- Theorem B (P1 §§1.1, 5.1–5.3): 5-step lifting and descent chain giving polarized automorphy of
every symplectic lift `r` over every totally real overfield `U ⊇ FB`. -/
theorem thm_B_uniform_even_rank_symplectic_lifting (inp : ThmBInput) :
    ∀ (U : inp.Overfield) (r : inp.SympLift U), inp.PolarizedAutomorphic U r := by
  sorry

/-- Theorem C (P1 §§1.2, 6.1–6.2): dynamic two-prime selection, two-step `[ACC]` switching at `p`
and `q` (with `q² - 1` centralizer and norm surjectivity tied to `q`), and Brauer-parity descent
giving strong realizations through degree `symBound` for every CM overfield `U` with at most
`ramBound` ramified primes in `chosenPrimes`. -/
theorem thm_C_two_prime_stability_cm_fields (inp : ThmCInput) :
    ∀ (U : inp.CMField), (inp.chosenPrimes ∩ inp.ramPrimes U).card ≤ inp.ramBound →
      ∀ m : ℕ, 1 ≤ m → m ≤ inp.symBound → inp.StrongRealization U m := by
  sorry

/-- Theorem D (P1 §§1.2, 7.1–7.2): universal tower — every finite stage subset `S` is linearly
disjoint from `T_d(P)` (via `A_N` section exclusion and Sylow-2 compositum surjection), and
every stage `j` accommodates any further CM extension ramifying over at most `j` primes of
`stagePrimes j`. -/
theorem thm_D_universal_totally_real_tower (inp : ThmDInput) :
    (∀ S : Finset ℕ, inp.FiniteLevelDisjoint S) ∧
    (∀ (j : ℕ) (U : inp.CMOverfield j),
      (inp.stagePrimes j ∩ inp.ramPrimes j U).card ≤ j → inp.CMLevelStrong j U) := by
  sorry

/-- Theorem E (P2 §§2.1–2.4): combines solvability and zero subnormal subgroups of `Δ` in `WreathG`,
exact Fitting height `stepPrimes.length + 1` of `tower` built from `JPrimeChain` (and core-free
subnormal `I` in `QGroup`), the subnormal character span obstruction for `permChar Δ`, and
strong realizations on EVERY intermediate field `Y` with `fieldZ ≤ Y ≤ fieldZ ⊔ fieldLStar`. -/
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
  sorry

/-- Theorem F (P2 §3.2): completed native Rankin–Selberg functional equations and strip bounds for
every `(Θ, ξ)` with the exact dual-twist dichotomy (entire + exterior unit outside dual norm
twists; two simple completed poles in the dual norm twist case), plus single-cusp entirety for
independent multi-coordinate blocks. -/
theorem thm_F_completed_native_rankin_selberg (inp : ThmFInput) :
    (∀ (Θ : inp.NativeCusp) (ξ : inp.HeckeLine),
      inp.HasFuncEqAndStripBounds Θ ξ ∧
      (¬ inp.IsDualNormTwist Θ ξ → inp.IsEntireAndExteriorUnit Θ ξ) ∧
      (inp.IsDualNormTwist Θ ξ → inp.HasTwoSimpleCompletedPoles Θ ξ)) ∧
    inp.BlockIsSingleCusp ∧
    inp.BlockEntireAndExteriorUnit := by
  sorry

/-- Theorem G (P2 §§4.1–4.2 and Appendix B): Galois interval decomposition `X = T ⊔ (R ⊓ X)`, central-character Brauer
line cancellation, cycle return-map determinant match, and signed integral meromorphic
continuation with completed functional equation and closed-exterior units on `Y`. -/
theorem thm_G_descended_completed_functional_equations (inp : ThmGInput) :
    inp.interX = inp.towerT ⊔ (inp.galR ⊓ inp.interX) ∧
    inp.MeromorphicFuncEqExteriorUnit := by
  sorry

/-- Corollary H (P2 §4.3): joint Sato–Tate semicircle law on finite-quotient / continuous class tests
of `Γ = Gal(𝒜/Y)` together with the unconditional sharp positive `1/125` triple-moment
non-implication witness `1 + η C₄(x₁) C₄(x₂) C₄(x₃)`. -/
theorem cor_H_joint_sato_tate_profinite_classes (inp : CorHInput) :
    inp.JointSemicircleLaw ∧
    (∀ x₁ x₂ x₃ : ℝ, |x₁| ≤ 2 → |x₂| ≤ 2 → |x₃| ≤ 2 →
      0 < 1 + inp.eta * chebC 4 x₁ * chebC 4 x₂ * chebC 4 x₃) ∧
    perturbedTripleMoment inp.eta 0 0 0 = 1 ∧
    (∀ m₁ m₂ m₃ : ℕ, IsAllowedTriple m₁ m₂ m₃ → (m₁, m₂, m₃) ≠ (0, 0, 0) →
      perturbedTripleMoment inp.eta m₁ m₂ m₃ = 0) ∧
    perturbedTripleMoment inp.eta 4 4 4 ≠ 0 := by
  sorry

end PermanentAutomorphy
