# Finite Proofs of Infinite Theorems

The Lean proofs behind "[Finite Proofs of Infinite Theorems](https://benmandrew.com/articles/finite-proofs-of-infinite-theorems)". The definitions match the equations shown in the post, and nothing depends on Mathlib.

| Section | File | Main theorems |
|---|---|---|
| 1. Generalisation | `FiniteProofs/Generalisation.lean` | `add_zero` |
| 2. Induction | `FiniteProofs/Induction.lean` | `zero_add`, `least_closed` |
| 3. Strong induction | `FiniteProofs/StrongInduction.lean` | `strong_induction`, `prime_factorisation` |
| 4. Measure induction | `FiniteProofs/Measure.lean` | `measure_induction`, `length_merge` |
| 5. Functional induction | `FiniteProofs/FunctionalInduction.lean` | `ack_gt`, `ack_gt'` |
| 6. Coinduction | `FiniteProofs/Coinduction.lean` | `coinduction`, `map_ones`, `alt_eq_f` |

Sections 1 and 2 define their own natural numbers, so addition is visibly defined by recursion on its second argument. Later sections use Lean's `Nat`, whose addition follows the same equations. Lean 4.35 has no coinductive data types, so section 6 defines a stream as its value at each position and proves the coinduction principle by induction on the position.

## Running

Install Lean through [elan](https://github.com/leanprover/elan); `lean-toolchain` pins the version. `make` type-checks every file and writes `output/axioms.txt`, which lists the axioms each main theorem depends on. Every theorem uses only Lean's built-in axioms.

## Licence

MIT, see [`LICENSE`](LICENSE).
