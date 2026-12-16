# Audit & Reproduction Guide — `PermanentAutomorphyTauCeti` (`lean_tauceti/`)

Portable Lean 4 (`v4.35.0`, `module` mode) `TauCeti` companion for *Joint Sato–Tate Law Proved for Elliptic Curve Pairs in Every CM Frobenius Class*.

## Toolchain & Dependency Pin

- **Lean Toolchain:** `leanprover/lean4:v4.35.0`
- **Package / Library:** `permanent_automorphy_tauceti` / `PermanentAutomorphyTauCeti`
- **Pinned `TauCeti` Revision:** `040e460d13a512f97280ca701265d75f71114490` (`https://github.com/TauCetiProject/TauCeti.git`, recorded in `lakefile.toml` and `lake-manifest.json`)

## How to verify

From inside `lean_tauceti/`:

```bash
lake build PermanentAutomorphyTauCeti
lake env lean PrintAxioms.lean
lake env leanchecker --verbose PermanentAutomorphyTauCeti
```

## Verification Summary

| Check | Result |
|---|---|
| `lake build PermanentAutomorphyTauCeti` | PASS (`0` errors, `0` warnings) |
| `lake env lean PrintAxioms.lean` | PASS (`21/21` exported declarations depend strictly on `[propext, Classical.choice, Quot.sound]`) |
| `lake env leanchecker --verbose PermanentAutomorphyTauCeti` | PASS (replayed `PermanentAutomorphyTauCeti`, `BrauerCentral`, `WienerIkeharaShift`) |
| Forbidden token scan (`sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `unsafe`, `implemented_by`, `extern`, bare `import Mathlib`) | PASS (`0` matches across `4/4` `.lean` files, `1,901` total lines) |
| Module headers (`L1` Apache-2.0, `L2` `module`) | PASS (`4/4` `.lean` files) |

## Scope Classification (`21` Exported Theorems)

- **`19` `UNCONDITIONAL-CORE`:**
  - `BrauerCentral.lean` (`10`): `thm_G_brauer_elementary_linear_induction`, `centralProj_fixed_of_centralChar`, `centralProj_indClassFun_eq_zero_of_ne`, `centralProj_indClassFun_eq_ind_sup`, `thm_G_central_char_brauer_projection`, `thm_G_fiber_product_descent_on_projected_terms`, `isPElementary_of_surjective`, `isElementary_of_surjective`, `thm_G_projected_subgroup_isElementary`, `thm_G_central_char_brauer_full_descent`.
  - `WienerIkeharaShift.lean` (`9`): `lSeriesHasSum_conj_reflect`, `lSeriesHasSum_re`, `lSeriesHasSum_im`, `wienerIkehara_complex_cancellation`, `thm_H_wiener_ikehara_complex_shift_subtract`, `lSeries_continuousOn_halfplane_of_summable_norm`, `euler_higher_power_tail_summable_of_deg_bound`, `abel_partial_summation_prime_cancellation`, `thm_H_log_weighted_to_prime_sum`.
- **`1` `CONDITIONAL-DEDUCTION`:** `cor_H_tauceti_wiener_ikehara` (discharges both `o(N)` log-weighted and `o(N / log N)` unweighted prime-sum cancellation for every nontrivial mode `(m₁, m₂) ≠ (0, 0)` with zero Tauberian assumption from explicit typed `CorHTauCetiInput` data).
- **`1` `CONSISTENCY-WITNESS`:** `nv_corH_tauceti_input` (zero witness establishing structural consistency of `CorHTauCetiInput` only).

## Tracked File SHA-256 Manifest (Excluding `AUDIT.md`)

| File | SHA-256 |
|---|---|
| `README.md` | `d379ffd04c8bad4449c5d88d6ead7af23c2a5f8441305cb16ece62dd57d7e942` |
| `lean_tauceti/.gitignore` | `58f799424d1c04d5ab8529a1eb8daaf236e97a2d037cb1152385059a0da5acc5` |
| `lean_tauceti/CLAIM_MAP.tsv` | `6ba08843113ba9178872107f45bb8d771ad1e27d2e9ef47756e934c8675adde9` |
| `lean_tauceti/LICENSE` | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` |
| `lean_tauceti/PermanentAutomorphyTauCeti.lean` | `2f9af26e610dee43b059dd0c7f1376dac49d7c556551b6aac34e133524b83423` |
| `lean_tauceti/PermanentAutomorphyTauCeti/BrauerCentral.lean` | `c194e16da1117f4cffcd62e58bc667f47e8e2be162d0d834fd9c4e11acb6cb6e` |
| `lean_tauceti/PermanentAutomorphyTauCeti/WienerIkeharaShift.lean` | `3e5fa762868a13ab03ce563c21373ff7195bfd339844af09fa232bd437428d44` |
| `lean_tauceti/PrintAxioms.lean` | `a8711e47b6f71968187beda52105e428092357d9ad08ca4aba2cd9a0dc4604c2` |
| `lean_tauceti/lake-manifest.json` | `80e8f4bec2b496570e2b708d069dbf8124857d7e7b2f3401d44d452b4f7ab021` |
| `lean_tauceti/lakefile.toml` | `c0f6a81b5764615d6711c962f31c25330e135dc52d566e8f3d20a818e186daa8` |
| `lean_tauceti/lean-toolchain` | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
