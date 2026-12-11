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
`AUDIT_NOTES.md`. Independently verified from a clean cold checkout on Lean `4.35.0` / Mathlib
`v4.35.0` with zero code defects, zero errors, and zero warnings:

- **Cold `bash scripts/check.sh`:** `Build completed successfully (3822 jobs)`, `0` errors and `0`
  warnings across all `19` zero-sorry proof modules (`RegistryChallenge` `3710` jobs with the exact
  `8` deliberate statement-side `sorry` placeholders).
- **Kernel axiom audits:** `PrintAxioms.lean` (`8/8` Comparator targets), `SupportingAxioms.lean`
  (`15/15` supporting declarations), and an independent all-declarations axiom probe (`29/29`
  public theorems across `Schmidt.*` and `Schmidt.Companion.*`) all report strictly standard axioms
  (`[propext, Classical.choice, Quot.sound]`, zero unpermitted axioms).
- **Whole-library `7/7` kernel replay (`60,771` declaration records, `85/85` safe names,
  `missing=0`):**
  - `leanchecker` `.olean` replay: `17/17` leaf modules accepted (`1` declaration-free parent
    `Schmidt`) + `RegistrySolution` accepted.
  - All `6/6` bundled export checkers (`leanchecker --from-export`, `leanchecker-paranoid
    --from-export`, `lean4lean --import` `60,768` declarations, `nanoda` `62,937` declarations,
    `con-leche --verified` `60,771` declarations, `con-ron --verified` `60,771` declarations) plus
    external standalone `nanoda 0.4.32` (`62,937` declarations) accepted with strictly standard
    axioms.
- **Sandboxed `bwrap` `lake comparator` suite (`4/4` PASS, `7/7` kernels, all `8` targets):**
  - Standard: `Your solution is okay!` (Lean default kernel).
  - External standalone `nanoda 0.4.32`: `Your solution is okay!`.
  - Paranoid (`--paranoid`): `Your solution is okay!` across all `6/6` bundled kernels (`Lean
    paranoid`, `lean4lean` `60,385` declarations, `nanoda`, `con-leche --verified` `60,388`
    declarations, `con-ron --verified` `60,388` declarations, and `Lean default`).
  - Negative control (mutating `2 ≤ M` to `3 ≤ M` in `Schmidt.endpoint_minor_sum` inside
    `RegistryChallenge.lean`): rejected cleanly (`exit 1`, statement mismatch on
    `Schmidt.endpoint_minor_sum`).
