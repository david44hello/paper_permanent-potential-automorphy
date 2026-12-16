# What to Read — PermanentAutomorphy

The 28 entries in `CLAIM_MAP.tsv` use the TeX source lines of the universal tower paper (P1 v1.31) and the joint Sato–Tate paper (P2 v1.23). The two interface witnesses have no source lines.

The ranges include some surrounding text. Theorem A is stated at P1 83–90. The section-exclusion argument in Appendix D.3 ends at P1 738. The cycle determinant calculation is at P2 582, the end of Appendix B.

1. **`PermanentAutomorphy/Core.lean`**
   - Pure-Mathlib definitions for P1 §§2–7 and P2 §§2–4 (`UGBlock`, `totalSupport`, `normalCore`, `legendreDelta`, `legendreC4`, `conjProdSubgroup`, `sl2InGL2`, `sympForm`, `sympTransvection`, `spInGL`, `sympInvolution`, `symPowMat`, `symPowPairing`, `jordanNilp`, `HasSection`/`NoSection`, `IsSubnormal`, `WreathG`, `AugStep`/`JTower`/`JPrimeChain`, `QGroup`, `HasExactFittingHeight`, `indChar`/`permChar`, `kerToComap`, `chebC`, `cycleShiftMat`, `IsAllowedTriple`, `perturbedTripleMoment`).
   - Separated multi-step typed interfaces (`ThmAInput` through `CorHInput`) explicitly isolating both cited literature results and unformalized arithmetic-geometric or analytic parts of these papers from the formalized core deductions.
2. **`PermanentAutomorphy/ConsistencyWitnesses.lean`**
   - `nv_all_individual_inputs` and `nv_joint_all_inputs`: concrete sample inhabitance proofs for all 8 typed interfaces individually and as a joint 8-tuple (verifying structural consistency only; global arithmetic/analytic realizations are external).
3. **Unconditional Pure-Mathlib Core Engines (`18` theorems):**
   - `PermanentAutomorphy/Sections25/Section23.lean` (`#1–#5`): `lem_2_1`, `lem_2_2`, `lem_3_1`, `lem_3_2`, `lem_3_3`.
   - `PermanentAutomorphy/Sections25/Section4.lean` (`#6`): `lem_4_1_real_conjugation_sl2_persistence`.
   - `PermanentAutomorphy/Sections25/Section51.lean` (`#7`): `thm_5_1_symplectic_persistence_transvections_perfect`.
   - `PermanentAutomorphy/Sections25/Section52.lean` (`#8`): `lem_5_1_sym_power_irreducible_and_alternating`.
   - `PermanentAutomorphy/Sections25/Section54.lean` (`#9`, P1 §5.3): `lem_5_4_unipotent_block_and_unit_twist`.
   - `PermanentAutomorphy/Sections69.lean` (`#10–#18`): `lem_6_1_6_3`, `thm_7_1`, `lem_7_1`, `thm_8_1`, `thm_8_1_8_2`, `thm_8_3`, `lem_8_4_8_5`, `thm_9_1_9_2`, `thm_9_3`.
4. **Multi-Step Conditional Headline Deductions (`8` theorems):**
   - `PermanentAutomorphy/HeadlineA.lean`: Theorems A and B.
   - `PermanentAutomorphy/HeadlineB.lean`: Theorems C, D, E, F, G, and Corollary H. For H, the diagonal argument uses the exclusion at the given degree and real parameter. The paper assumes the exclusion for all such parameters.
5. **Verification & Audit Artifacts:**
   - The [audit](AUDIT.md) gives the file digests and verification results. `PrintAxioms.lean` checks the assumptions of all 28 mapped declarations. The [comparison instructions](../comparator/README.md) describe the standard and paranoid checks and the separate run with NanoDa 0.4.32. Each compares types relative to `Core.lean`. The correspondence with the papers requires reading the definitions and hypotheses.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see `LICENSE`.
