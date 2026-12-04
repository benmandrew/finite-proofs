# CLAUDE.md

Lean 4 proofs for the post "Finite Proofs of Infinite Theorems" (source in `~/projects/writing/site/src/_posts/2026/11-30-finite-proofs-of-infinite-theorems.md`). The post links here at a release tag.

- One file per post section, in post order. Keep definitions identical to the equations the post shows.
- No Mathlib. Core Lean only, so builds stay fast and every definition is visible.
- Section 6 proofs go through `head`, `tail` and the defining equations (`ones_eq`, `alt_eq`, …), never positions. Only `coinduction` itself uses `funext` and induction on the position.
- Run `make` after any change and commit `output/axioms.txt`.
