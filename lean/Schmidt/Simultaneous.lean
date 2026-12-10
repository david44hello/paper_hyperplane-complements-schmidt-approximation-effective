/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Schmidt
open Finset Real

/-- Theorem 1.4(2), the exact gain when the denominator is an S-unit. -/
theorem unit_denominator_product (q : ℕ) (hq : q ≠ 0) (S : Finset ℕ)
    (prime : ∀ p ∈ S, Nat.Prime p) (supported : q.primeFactors ⊆ S) :
    ∏ p ∈ S, padicNorm p (q:ℚ) = (q:ℚ)⁻¹ := by
  have prod : ∏ p ∈ S, p ^ q.factorization p = q := by
    refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hq).symm
    symm
    apply Finset.prod_subset supported
    intro p hp hnot
    have nd : ¬ p ∣ q := fun hd => hnot (Nat.mem_primeFactors.mpr ⟨prime p hp, hd, hq⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd nd]
  have term (p : ℕ) (hp : p ∈ S) : padicNorm p (q:ℚ) = ((p ^ q.factorization p : ℕ) : ℚ)⁻¹ := by
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hq), Nat.factorization_def q (prime p hp)]
    simp [padicValRat, padicValInt]
  rw [prod_congr rfl term, Finset.prod_inv_distrib, ← Nat.cast_prod, prod]

/-- Multiplicative to simultaneous approximation. A bound on the product of
n errors implies the maximum-error bound with the inverse nth root of the
finite-place denominator factor. -/
theorem simultaneous_transfer (n : ℕ) (hn : 0 < n) (q F A : ℝ)
    (hq : 0 < q) (hF : 0 < F) (hA : 0 < A) (err : Fin n → ℝ)
    (herr : ∀ i, 0 ≤ err i) (small : A < F * ∏ i, (q * err i)) :
    ∃ i, (A / F) ^ (1 / (n:ℝ)) / q < err i := by
  by_contra! all
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have cmp (i : Fin n) : q * err i ≤ (A/F)^(1/(n:ℝ)) := by
    simpa [mul_comm] using (le_div_iff₀ hq).mp (all i)
  have h := Finset.prod_le_prod₀ (s := (univ : Finset (Fin n))) (fun i _ => mul_nonneg hq.le (herr i))
    (fun i _ => cmp i)
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hA hF).le, one_div_mul_cancel hnr,
    Real.rpow_one] at h
  linarith [(le_div_iff₀ hF).mp h]
end Schmidt
