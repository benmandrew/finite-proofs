# `make` type-checks every file and writes output/axioms.txt. Commit output/.

.PHONY: all build clean

all: output/axioms.txt

build:
	lake build

output/axioms.txt: build Axioms.lean
	mkdir -p output
	lake env lean Axioms.lean > $@

clean:
	rm -rf .lake
