# Comparing the Lean Statements

`Challenge.lean` states all 28 mapped declarations of `PermanentAutomorphy` relative to the shared definitions in `PermanentAutomorphy/Core.lean`. Each challenge theorem carries a placeholder proof; the library in `lean/` supplies complete proofs. The comparison permits only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), checks definitional declaration-type equality against `Challenge.lean`, and sets `"definition_names": []` because all shared definitions are imported from `PermanentAutomorphy.Core`.

To run the comparison on Linux with Git, elan, and bubblewrap, start at the root of the checked-out repository:

```sh
set -eu
comparison_dir=$(mktemp -d)
git archive HEAD:lean | tar -xf - -C "$comparison_dir"
cp -R comparator/Challenge.lean comparator/comparator.json comparator/lakefile.toml "$comparison_dir/"
cd "$comparison_dir"
lake exe cache get
lake --no-cache comparator --config=comparator.json
lake --no-cache comparator --config=comparator.json --paranoid
```

To run with a standalone external `nanoda` binary (such as `nanoda 0.4.32`) instead of the bundled binary, set `"enable_nanoda": false` and add `"external_kernels": { "nanoda": ["<path-to-nanoda-binary>"] }` in `comparator.json`.

A successful run ends with `Your solution is okay!`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see `../lean/LICENSE`.
