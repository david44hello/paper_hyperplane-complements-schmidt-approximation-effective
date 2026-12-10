/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Schmidt
open Polynomial Finset Real

private theorem power_difference (z w : ℂ) {R : ℝ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R)
    (k : ℕ) : ‖z^(k+1)-w^(k+1)‖ ≤ (k+1 : ℕ) * R^k * ‖z-w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hR := (norm_nonneg z).trans hz
    calc
      _ = ‖z^(k+1)*(z-w) + w*(z^(k+1)-w^(k+1))‖ := by congr 1; ring
      _ ≤ ‖z^(k+1)*(z-w)‖ + ‖w*(z^(k+1)-w^(k+1))‖ := norm_add_le _ _
      _ ≤ R^(k+1)*‖z-w‖ + R*((k+1 : ℕ)*R^k*‖z-w‖) := by
        simp only [norm_mul,norm_pow]
        gcongr
      _ = _ := by push_cast; ring

/-- The polynomial-to-algebraic approximation step in Theorem 1.3(2), with
the explicit factor n² (‖z‖+1)^(n−1). The polynomial has integer coefficients
bounded by H and w is an actual root within unit distance of z. -/
theorem polynomial_root_transfer (P : ℤ[X]) (n : ℕ) (hn : P.natDegree ≤ n)
    (z w : ℂ) (root : aeval w P = 0) (near : ‖z-w‖ ≤ 1) (H : ℝ) (hH : 0 ≤ H)
    (coeff : ∀ i ≤ n, |(P.coeff i : ℝ)| ≤ H) :
    ‖aeval z P‖ ≤ (n : ℝ)^2 * (‖z‖+1)^(n-1) * H * ‖z-w‖ := by
  let R := ‖z‖+1
  have hR : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg z]
  have hz : ‖z‖ ≤ R := by dsimp [R]; linarith
  have hw : ‖w‖ ≤ R := by
    have eq : w = z + (w-z) := by ring
    calc ‖w‖ = ‖z+(w-z)‖ := congrArg norm eq
         _ ≤ ‖z‖ + ‖w-z‖ := norm_add_le _ _
         _ ≤ R := by rw [norm_sub_rev]; dsimp [R]; linarith
  have hdiff : aeval z P = ∑ i ∈ range n, (P.coeff (i+1) : ℂ) * (z^(i+1)-w^(i+1)) := by
    nth_rw 1 [← sub_zero (aeval z P), ← root]
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hn), aeval_eq_sum_range' (Nat.lt_succ_of_le hn),
      ← sum_sub_distrib, sum_range_succ']
    simp [zsmul_eq_mul, mul_sub]
  rw [hdiff]
  calc
    _ ≤ ∑ i ∈ range n, ‖(P.coeff (i+1) : ℂ) * (z^(i+1)-w^(i+1))‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range n, H*((n:ℝ)*R^(n-1)*‖z-w‖) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [norm_mul, Complex.norm_intCast]
      exact mul_le_mul (coeff _ (by omega)) ((power_difference z w hz hw i).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast (show i+1 ≤ n by omega))
          (pow_le_pow_right₀ hR (by omega)) (by positivity [hR]) (by positivity)) (norm_nonneg _)))
        (norm_nonneg _) hH
    _ = _ := by simp [R]; ring
end Schmidt
