# Verification Audit — PermanentAutomorphy

## Statement manifest (`FROZEN_STATEMENTS_SHA256SUMS`)

- Manifest SHA-256: `a01bff5a96d6e98f51367a4cda658dc31a469bd9a54159c4cd04a4f88699a9ea` (`6/6 OK`)
- `lean/PermanentAutomorphy/Core.lean`: `1ca06120d24de46596a34824c0bdc63279172101a693469e777333bf09939262`
- `comparator/Challenge.lean`: `293a4344acd04844ca6757a2260d76bf5ba055183a5d59e86be82329267eef43`
- `comparator/comparator.json`: `01a8e27661276fc5e4a4702a1f600a2c5f2095d2242baa1bf5dab50c7ca7586e`
- `lean/CLAIM_MAP.tsv`: `32b539f850bea548eaf4f0702c8c1b50301aa3cd891d117d5b71eb69079c492e`
- `lean/lakefile.toml`: `b7925e65fcebeb9bdbcd9b5e723a81e629bd7f6e260d7ed8d8cf8d48ada8d2cb`
- `comparator/lakefile.toml`: `1210b8d9d2c5f135fc4c331cc8f37a8d7ca5cfbbdceb81c7cfe2146c49f9a21c`

## Build, Axiom, and Kernel Verification Receipts

- **Toolchain:** `leanprover/lean4:v4.35.0` (`module` mode across all `.lean` files, Apache-2.0 header line 1 + `module` line 2).
- **Full Library Build (`lake build PermanentAutomorphy`):** `PASS` (`0` errors, `0` warnings, `0` placeholders, `0` forbidden constructs).
- **Axiom audit** (`lake env lean PrintAxioms.lean`) found exactly `propext`, `Classical.choice` and `Quot.sound` for all 28 mapped declarations. The file also displays the types of all eight conditional deductions.

### Comparing the 28 statements

The [comparison guide](../comparator/README.md) gives the commands for three runs. Each compares the declarations against `Challenge.lean` using the definitions in `Core.lean`.

1. The standard configuration uses bundled NanoDa and the default Lean kernel.
2. The `--paranoid` configuration also runs the paranoid Lean kernel, lean4lean, con-leche and con-ron.
3. The external configuration uses standalone NanoDa 0.4.32 and the default Lean kernel.

### Full library replay

Native `leanchecker` accepted the ten modules with declarations. Two further modules only import other modules. Native replay and export exclude two compiler-generated unsafe recursion helpers.

The export contained all 1,175 requested safe declaration names and 57,041 records including dependencies. Its SHA-256 was `2445aa7c0723ba4b616876bab137dfc8ba0e67830d31ea02659cd3f1509feab2`.

Both Lean export kernels accepted the file. lean4lean accepted 57,038 declarations, counting four quotient records as one. Both con-leche and con-ron accepted 57,041 in verified mode. Bundled NanoDa and standalone NanoDa 0.4.32 each checked 59,158 declarations with zero typechecker errors and one pretty-printing error (`Unable to print axioms`). The axiom check above is independent of this printer.

## Scope Summary

- **`18` `UNCONDITIONAL-CORE` theorems:** Proved directly in pure Mathlib with zero custom axioms.
- **`2` `CONSISTENCY-WITNESS` theorems (`nv_all_individual_inputs`, `nv_joint_all_inputs`):** Concrete sample inhabitance proofs for all 8 typed interface structures individually and jointly (structural consistency checks only; global arithmetic/analytic realizations remain external).
- **`8` `CONDITIONAL-DEDUCTION` theorems** (`thm_A` through `cor_H`) use selected core results and explicit hypotheses for cited results and for arithmetic, geometric and analytic steps proved by hand in the two papers.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see `LICENSE`.
