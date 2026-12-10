# Hyperplane Descent, Endpoint Sharpness, and Schmidt Approximation Engines — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.05 (December 10, 2026)  
**Paper:** *Effective Integral Points on Hyperplane Complements and Schmidt Algebraic Approximation* (25 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.25072224 (v1.05: https://doi.org/10.5281/zenodo.25072225)  
**Hexagon:** https://hexagonmath.org/2612.01143

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of eight unconditional algebraic,
combinatorial, and Diophantine-approximation engines from *Effective Integral Points on Hyperplane
Complements and Schmidt Algebraic Approximation* (`v1.05`):

- **Eight standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 151
  lines, pure Mathlib, zero external hypotheses, `"definition_names": []`, 8 deliberate
  statement-side `sorry` placeholders):**
  1. **`Schmidt.sparse_elimination`** (**Proposition 2.2(3)**): injective normalized pivot
     elimination onto `hyperplane (Fin.cons 1 y)` with coordinate-projection height inequality
     `logHeight u ≤ logHeight (F u)`.
  2. **`Schmidt.finite_bounded_hyperplanes`** (**Theorem 2.3(3)**): Northcott finiteness of the
     collection of hyperplanes over a number field `K` cut out by nonzero vectors of bounded
     relative logarithmic height `≤ B`.
  3. **`Schmidt.nochka_greedy_bound`** (**Lemma 3.2**): rank-sensitive Nochka sorted-weight greedy
     inequality through the full-span cutoff `h`, including the exact excess-weight tail term.
  4. **`Schmidt.endpoint_minor_sum`** (**Proposition 3.4**): noncancellation of the generalized
     Vandermonde determinant sum for every integer base `M ≥ 2` via its unique least exponent.
  5. **`Schmidt.levin_terminal_dimension`** (**Proposition 3.5**): sharp Levin terminal dimension
     bound `k ≤ ⌊m / (q - m)⌋` for proportional classes in `m`-subgeneral position.
  6. **`Schmidt.real_proportional_dimension`** (**Lemma 4.3**): half-degree and real-subfield
     dimension bound `finrank ℚ V ≤ min (n/2 + 1) (finrank ℚ (realPartField z))` for a rational
     polynomial subspace with conjugate-proportional evaluations at non-real algebraic `z`.
  7. **`Schmidt.quadratic_exception`** (**Lemma 4.3, `n = 2`**): exact equivalence between an
     independent pair of rational quadratics with rank-drop at `z, conj z` and a nontrivial
     rational linear relation among `1, z + conj z, z * conj z`.
  8. **`Schmidt.polynomial_root_transfer`** (**Theorem 1.3(2)**): evaluation-to-root bound
     `‖aeval z P‖ ≤ n^2 * (‖z‖ + 1)^(n - 1) * H * ‖z - w‖` for `P ∈ ℤ[X]` of degree `≤ n` and
     root `w` within unit distance of `z`.
- **Supporting unconditional modules (`lean/Schmidt/`):** prove `ru_vojta_dimension`,
  `trace_relation`, `prefix_rank_sum`, `ordinary_endpoint_minor`, `summed_endpoint_column`,
  `endpoint_general_position`, `endpoint_rows_general_position`, `endpoint_projective_injective`,
  `endpoint_local_factor`, `endpoint_infinite_integral_family`, `exponent_dichotomy`,
  `root_separation`, `simultaneous_transfer`, and `unit_denominator_product`.
- **Isolated `UNREFEREED` companion (`lean/Schmidt/Companion/EffectiveInput.lean`, `Descent.lean`;
  NEVER imported by `Schmidt.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`):**
  states the announced effective Subspace Theorem as an explicit named `Prop` interface
  (`AnnouncedEffectiveSubspace`, zero Lean axioms) and proves `uniform_finite_step` conditionally.

All proof modules (`Schmidt.lean`, `Schmidt/*`, `RegistrySolution.lean`) build with **zero `sorry`,
zero custom Lean axioms, and zero `native_decide`**, depending strictly on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean` is
statement-side Comparator scaffolding containing eight deliberate `sorry` placeholders.

**Not formalized in Lean:** Full global effective height bounds, Galois norm lift, Liouville input,
and effective enumeration algorithms in **Theorems 1.1–1.4** and **Corollary 1.5**.

## What is in this repository

- `lean/` — Lean 4.35.0 library (`Schmidt/`), isolated conditional companion (`Schmidt/Companion/`),
  standalone Palomar challenge and solution (`RegistryChallenge.lean`, `RegistrySolution.lean`),
  `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`, `SupportingAxioms.lean`, claim map
  (`CLAIM_MAP.tsv`), proof notes (`AUDIT_NOTES.md`, `WHAT_TO_READ.md`), and verification script
  (`scripts/check.sh`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
