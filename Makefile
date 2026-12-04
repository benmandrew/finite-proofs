# Lean proofs for "Finite Proofs of Infinite Theorems".
#
# `make` type-checks every file and writes output/axioms.txt, the axioms each
# main theorem depends on. Commit output/ after a run.

.PHONY: all build clean

all: output/axioms.txt

build:
	lake build

output/axioms.txt: build Axioms.lean
	mkdir -p output
	lake env lean Axioms.lean > $@

clean:
	rm -rf .lake
