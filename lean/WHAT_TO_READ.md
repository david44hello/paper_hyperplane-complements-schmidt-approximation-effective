# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements correspond to the frozen `v1.05`
manuscript (*Effective Integral Points on Hyperplane Complements and Schmidt Algebraic
Approximation*, Dave Goel, December 10, 2026, 25 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

All `8` declarations in `comparator.json` are **100% unconditional**, checked with exact definition
matching (`"definition_names": []`), and depend strictly on Mathlib and Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`Schmidt.sparse_elimination`** (**Proposition 2.2(3)**, proved in `Schmidt/Descent.lean`):
   normalized pivot elimination onto `hyperplane (Fin.cons 1 y)` with `logHeight u ≤ logHeight (F u)`.
2. **`Schmidt.finite_bounded_hyperplanes`** (**Theorem 2.3(3)**, proved in `Schmidt/Descent.lean`):
   Northcott finiteness of the set of hyperplanes in `K^r` cut out by nonzero vectors of bounded
   relative logarithmic height `≤ B`.
3. **`Schmidt.nochka_greedy_bound`** (**Lemma 3.2**, proved in `Schmidt/Greedy.lean`):
   rank-sensitive sorted-weight greedy inequality through full-span cutoff `h` with exact excess
   tail `((∑ w_i) - dim V) * t h`.
4. **`Schmidt.endpoint_minor_sum`** (**Proposition 3.4**, proved in `Schmidt/Minors.lean`):
   nonvanishing of the generalized Vandermonde determinant sum for every integer base `M ≥ 2`.
5. **`Schmidt.levin_terminal_dimension`** (**Proposition 3.5**, proved in `Schmidt/Levin.lean`):
   sharp terminal dimension bound `k ≤ ⌊m / (q - m)⌋` for proportional classes in `m`-subgeneral
   position.
6. **`Schmidt.real_proportional_dimension`** (**Lemma 4.3**, proved in `Schmidt/Proportional.lean`):
   half-degree and real-subfield bound `finrank ℚ V ≤ min (n/2 + 1) (finrank ℚ (realPartField z))`.
7. **`Schmidt.quadratic_exception`** (**Lemma 4.3, `n = 2`**, proved in `Schmidt/Quadratic.lean`):
   exact rank-drop criterion for rational planes of quadratics evaluated at `z, conj z`.
8. **`Schmidt.polynomial_root_transfer`** (**Theorem 1.3(2)**, proved in `Schmidt/Roots.lean`):
   evaluation-to-root bound `‖aeval z P‖ ≤ n^2 * (‖z‖ + 1)^(n - 1) * H * ‖z - w‖`.

## 2. Supporting Unconditional Modules & Isolated `UNREFEREED` Companion

- **Supporting unconditional declarations** (14 declarations probed in `SupportingAxioms.lean`):
  `exponent_dichotomy`, `prefix_rank_sum`, `ordinary_endpoint_minor`, `summed_endpoint_column`,
  `endpoint_general_position`, `endpoint_rows_general_position`, `endpoint_projective_injective`,
  `endpoint_local_factor`, `endpoint_infinite_integral_family`, `trace_relation`,
  `ru_vojta_dimension`, `root_separation`, `unit_denominator_product`, and `simultaneous_transfer`.
- **Isolated `UNREFEREED` companion** (`Schmidt/Companion/EffectiveInput.lean`, `Descent.lean`;
  **NEVER imported** by `Schmidt.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`):
  declares zero Lean axioms; states `AnnouncedEffectiveSubspace` as an explicit named `Prop`
  interface and proves `uniform_finite_step` conditionally.

## 3. Not Formalized

- Full global effective height bounds, Galois norm lift, Liouville input, and effective
  enumeration algorithms in **Theorems 1.1–1.4** and **Corollary 1.5**.

## 4. Verification

See `scripts/check.sh`, `PrintAxioms.lean`, `SupportingAxioms.lean`, `CLAIM_MAP.tsv`, and
`AUDIT_NOTES.md`. Pending independent cold verification receipts (`scripts/check.sh`,
`PrintAxioms.lean`, `SupportingAxioms.lean`, and sandboxed `bwrap` `lake comparator --paranoid`).
