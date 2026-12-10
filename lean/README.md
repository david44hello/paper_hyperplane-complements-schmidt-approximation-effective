# Hyperplane complements and Schmidt approximation

This Lean library formalizes results used in the 25-page v1.05 paper *Effective Integral Points on Hyperplane Complements and Schmidt Algebraic Approximation*. [Paper archive](https://doi.org/10.5281/zenodo.25072225)

| Printed result | Unconditional claim checked by the standalone Comparator |
| --- | --- |
| Proposition 2.2(3) | Sparse elimination gives an injective parametrization of the pivot hyperplane. Deleting the pivot recovers the free coordinates, so their relative projective height is at most the height of the original point. |
| Theorem 2.3(3) | The set of actual hyperplanes in a fixed number field and dimension with a coefficient vector of bounded projective height is finite. |
| Lemma 3.2 | For sorted local values, the Nochka prefix-weight constraints imply the greedy frame inequality with the precise excess-weight term at the full-span cutoff. |
| Proposition 3.4 | The sum of generalized Vandermonde determinants in the endpoint construction is nonzero. The proof works for every integer base at least two. |
| Proposition 3.5 | Proportional classes with independent representatives spanning the restricted dual force the terminal projective dimension to be at most floor(m/(q−m)). |
| Lemma 4.3 | Every rational polynomial subspace with conjugate-proportional evaluations satisfies both the half-degree and the real-subfield bounds. |
| Lemma 4.3, degree two | An independent rational pair of quadratics with dependent conjugate evaluations exists exactly when 1, the sum of the conjugates, and their product satisfy a nonzero rational relation. |
| Theorem 1.3(2) | For an integer polynomial and a root within unit distance, the value-to-distance estimate holds with the printed factor n²(‖z‖+1)^(n−1) times the coefficient height. |

Supporting results give general position for the displayed endpoint rows, an infinite family of distinct projective points from an infinite set of T-unit parameters, the two possible non-real exponents, and the gain for S-unit denominators.

The isolated **UNREFEREED** companion states the announced Effective Subspace Theorem as an explicit proposition. Supplying this proposition gives one finite collection of proper hyperplanes for a fixed row list, uniformly over admissible place sets, local frames, precision and points above threshold. The unconditional library covers the inputs and proof steps listed in the [claim map](CLAIM_MAP.tsv). The global height estimates and enumeration algorithms in Theorems 1.1–1.4 and Corollary 1.5 require additional formalization.

Run `scripts/check.sh` with pinned Lean and Mathlib v4.35.0 to build and audit the declarations (`PrintAxioms.lean` and `SupportingAxioms.lean`). Run `lake comparator --config=comparator.json` to compare the eight standalone statements and solutions (`RegistryChallenge.lean`, 151 lines, carries eight deliberate statement-side `sorry` placeholders; all proof modules under `Schmidt.lean`, `Schmidt/*`, and `RegistrySolution.lean` have zero `sorry` and zero custom axioms). [Proof guide](WHAT_TO_READ.md) · [Claim map](CLAIM_MAP.tsv) · [Proof notes](AUDIT_NOTES.md)

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
