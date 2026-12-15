# Finite Proofs of Infinite Theorems

Lean proofs for "[Finite Proofs of Infinite Theorems](https://benmandrew.com/articles/finite-proofs-of-infinite-theorems)", in core Lean with no Mathlib. Lean 4.35 has no coinductive types, so `Coinduction.lean` defines a stream by its value at each position.

Run `make` to type-check every file and write `output/axioms.txt`, the axioms each main theorem uses. `lean-toolchain` pins the Lean version.
