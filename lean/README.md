# PermanentAutomorphy (Lean 4)

This package proves 18 mathematical results in Mathlib and gives two examples showing that the input structures can be inhabited. The deductions for Theorems A–G and Corollary H take cited results and additional arithmetic, geometric and analytic steps as explicit hypotheses. See the [reading guide](WHAT_TO_READ.md) for the scope of each file.

## How to verify

With the pinned Lean toolchain and Mathlib installed, run these commands inside `lean/`.

```sh
lake build PermanentAutomorphy
lake env lean PrintAxioms.lean
```

All 28 declarations in `CLAIM_MAP.tsv` build with zero errors, zero warnings, zero `sorry`, and depend strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Use [the claim map](CLAIM_MAP.tsv) to locate each result in the papers.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see `LICENSE`.
