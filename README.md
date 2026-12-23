# One Universal Tower Makes Elliptic Curves and All Symmetric Powers Permanently Automorphic

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/YJKUC.XAZWL  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25558623  
**Archive (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25290703  
**Preprint (Hexagon):** https://hexagonmath.org/2612.02879  


This repository contains the frozen manuscript (`v2`), public LaTeX source, figures, and shared Lean 4 formalization companions for *One Universal Tower Makes Elliptic Curves and All Symmetric Powers Permanently Automorphic* (`P1`, Theorems A–D) and its companion paper *Joint Sato–Tate Law Proved for Elliptic Curve Pairs in Every CM Frobenius Class* (`P2`, `v1.23`, Theorems E–G and Corollary H; manuscript repo [`david44hello/paper_chebotarev-sato-tate-cm-pairs`](https://github.com/david44hello/paper_chebotarev-sato-tate-cm-pairs), Hexagon [2612.02881](https://hexagonmath.org/2612.02881), Zenodo [doi:10.5281/zenodo.25290717](https://doi.org/10.5281/zenodo.25290717)).

## Summary

For every totally real field $F$, we construct an odd-degree totally real field $B/\mathbb{Q}$ such that every non-CM elliptic curve over $F$ and all of its symmetric powers are cuspidal automorphic with the expected local parameters over every totally real or CM field containing $FB$, with no condition on ramification, degree, Galois group, or disjointness. We extend permanence to arbitrary even-rank symplectic lifts, replace disjointness over CM fields by two unramified primes, and build one infinite odd-degree universal tower $\Omega/\mathbb{Q}$ serving all of these results simultaneously.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/perm_automorphy_v2.pdf` | Frozen `v2` manuscript PDF (27 pages) |
| `paper/perm_automorphy_v2.tex` | Public LaTeX source for `v2` (with `paper/figures/*.pdf`) |
| `lean/` | Shared pure-Mathlib Lean 4 (`v4.35.0`) formalization (18 core statements across `P1` and `P2`, plus typed headline wrappers for Theorems A–D) |
| `comparator/` | Frozen statement definitions and `lake comparator` configuration (`nanoda 0.4.32`) |
| `lean_tauceti/` | Separate `TauCeti`-based Lean 4 companion (19 unconditional core theorems for `P2` Brauer induction and Wiener–Ikehara prime cancellation) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, and repository metadata |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_permanent-potential-automorphy/tree/v1.31/lean (checked with `lake comparator` using `nanoda` 0.4.32). 20 of 28 checked statements are proved unconditionally (18 pure-Mathlib algebraic, group-theoretic, and combinatorial core statements across this paper and its companion covering Lemmas 2.1, 2.2, 3.1, and 3.2, the Sylow-2 construction of Section 3.2, Lemma 4.1, symplectic persistence in Section 5.1, Lemma 5.1, Jordan-block persistence in Section 5.3, Brauer parity and two-prime selection in Section 6, the A_N-section exclusion and Sylow-2 compositum disjointness of Section 7, and 6 companion-paper core theorems, together with 2 interface-consistency witnesses), and 8 (the abstract deduction structure of Theorems A–D in this paper and Theorems E–G and Corollary H in its companion) are proved from explicit typed interface structures encoding cited automorphy-lifting results and the arithmetic-geometric and analytic steps proved by hand, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Automorphy itself, p-adic Hodge theory, Shimura-variety cohomology, analytic local Langlands, and the unconditional statements of Theorems A–D are not formalized as stated.

## Manuscript Crosswalk (`P1` / `P2`)

- **`TauCeti` companion (`lean_tauceti/`):** 19 unconditional core theorems for `P2` (checked in Lean 4 without `lake comparator`).

| Lean Core Declaration | Paper & Frozen Location (`P1 v1.31` / `P2 v1.23`) |
| --- | --- |
| `lem_2_1_weil_string_recovery_and_archimedean` | `P1` Lemma 2.1 (L198–203), App. A.1 (L573–591), App. A.3 (L609–622) |
| `lem_2_2_cyclic_descent_and_tempered_sym_power` | `P1` Lemma 2.2 (L208–217), §4.3 (L344–349), App. A.2 (L593–608) |
| `lem_3_1_monodromy_sn_generation_and_pencil` | `P1` Lemma 3.1 (L239–244), App. B (L623–655) |
| `lem_3_2_sylow2_odd_corefree_solvable` | `P1` §3.2 eq. (3.1)–(3.3) (L245–272) |
| `lem_3_3_legendre_auxiliary_curve` | `P1` Lemma 3.2 (L278–284), App. B (L656–665) |
| `lem_4_1_real_conjugation_sl2_persistence` | `P1` §4.1 & Lemma 4.1 (L289–322) |
| `thm_5_1_symplectic_persistence_transvections_perfect` | `P1` §5.1 (L355–372), App. C.1 (L670–686) |
| `lem_5_1_sym_power_irreducible_and_alternating` | `P1` §5.2 & Lemma 5.1 (L373–389), App. C.2 (L687–702) |
| `lem_5_4_unipotent_block_and_unit_twist` | `P1` §5.3 (L405–417) |
| `lem_6_1_6_3_brauer_parity_and_quad_centralizer` | `P1` §6.1–6.2 (L422–469) |
| `thm_7_1_an_section_exclusion_gld` | `P1` §7.1 (L480–493), App. D.3 (L728–745) |
| `lem_7_1_sylow_compositum_disjoint` | `P1` Lemma 7.1 (L494–507) |
| `thm_8_1_wreath_no_subnormal_delta` | `P2` §2.1 & Lemma 2.1 (L194–215) |
| `thm_8_1_8_2_fitting_height_jh_and_q` | `P2` Lemma 2.2 (L216–225), App. A.1 (L520–529) |
| `thm_8_3_subnormal_character_obstruction` | `P2` Prop. 2.4 (L262–272), App. A.2 (L530–552) |
| `lem_8_4_8_5_block_transitivity_and_interval` | `P2` §2.3–2.4 (L273–303), App. A.3 (L553–573) |
| `thm_9_1_9_2_clebsch_gordan_brauer_cycle` | `P2` §3.2 (L351–362), §4.1 Prop. 4.1 (L367–421), App. B (L574–620) |
| `thm_9_3_chebyshev_orthonormality_and_counterexample` | `P2` §1.3 eq. (1.3) (L175–183), §4.3 (L449–485) |

Main theorem locations: `P1` Theorems A (L83–102, proof L335–350), B (L130–139, proof L405–417), C (L144–153, proof L452–469), D (L154–165, proof L508–534); `P2` Theorems E (L115–126, proof L190–303), F (L137–148, proof L332–362), G (L149–158, proof L422–448), Corollary H (L163–183, proof L449–485).

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 companions, comparator files, and documentation (`lean/`, `comparator/`, `lean_tauceti/`): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), [`lean/LICENSE`](lean/LICENSE), and [`lean_tauceti/LICENSE`](lean_tauceti/LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 09:07:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981298** (`2026-12-23 09:35:11 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
