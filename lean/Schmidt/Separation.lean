/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Schmidt.Roots
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Schmidt
open Polynomial Real

/-- Theorem 1.3(2): pass from an evaluation lower bound with exponent t to
a root-separation lower bound with exponent t+1 and the printed minimum constant. -/
theorem root_separation (P : ℤ[X]) (n : ℕ) (pos : 0 < n) (deg : P.natDegree ≤ n)
    (z w : ℂ) (root : aeval w P = 0) (H c t : ℝ) (hH : 1 ≤ H) (hc : 0 < c) (ht : 0 ≤ t)
    (coeff : ∀ i ≤ n, |(P.coeff i : ℝ)| ≤ H) (eval : c * H ^ (-t) < ‖aeval z P‖) :
    let M := (n:ℝ)^2 * (‖z‖+1)^(n-1)
    min 1 (c/M) * H ^ (-(t+1)) < ‖z-w‖ := by
  let M := (n:ℝ)^2 * (‖z‖+1)^(n-1)
  have hp : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hm : 0 < M := by dsimp [M]; positivity
  have hpow : H^(-(t+1)) * H = H^(-t) := by
    nth_rw 2 [← Real.rpow_one H]
    rw [← Real.rpow_add hp]; ring_nf
  by_cases near : ‖z-w‖ ≤ 1
  · have ev := eval.trans_le (polynomial_root_transfer P n deg z w root near H hp.le coeff)
    change min 1 (c/M) * H^(-(t+1)) < _
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.rpow_nonneg hp.le _))
    apply (mul_lt_mul_iff_left₀ (mul_pos hm hp)).mp
    calc
      _ = c * (H^(-(t+1))*H) := by field_simp
      _ = _ := congrArg (c * ·) hpow
      _ < ‖z-w‖ * (M*H) := by simpa only [M,mul_comm,mul_left_comm,mul_assoc] using ev
  · apply lt_of_le_of_lt _ (lt_of_not_ge near)
    calc
      _ ≤ 1 * H^(-(t+1)) := mul_le_mul_of_nonneg_right (min_le_left ..) (Real.rpow_nonneg hp.le _)
      _ ≤ 1 := by rw [one_mul]; exact Real.rpow_le_one_of_one_le_of_nonpos hH (by linarith)
end Schmidt
