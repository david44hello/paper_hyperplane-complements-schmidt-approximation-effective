/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Schmidt.Proportional
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Schmidt
open Module Polynomial
open scoped ComplexConjugate Polynomial

def proportionalRanks (z : ℂ) (n : ℕ) : Set ℕ :=
  {r | ∃ (V : Submodule ℚ ℚ[X]) (c : ℂˣ), V ≤ degreeLT ℚ (n+1) ∧
    (∀ P ∈ V, conj (aeval z P) = (c:ℂ) * aeval z P) ∧ finrank ℚ V = r}

/-- Lemma 4.3, the two possible non-real Schmidt exponents, with the odd
degree and small-real-subfield specializations. -/
theorem exponent_dichotomy (z : ℂ) (hz : conj z ≠ z) (alg : IsIntegral ℚ z)
    (n : ℕ) (hn : 0 < n) (deg : n < (minpoly ℚ z).natDegree) :
    let r := sSup (proportionalRanks z n)
    let μ := max (((n:ℚ)-1)/2) ((r:ℚ)-1)
    (μ = ((n:ℚ)-1)/2 ∨ μ = (n:ℚ)/2) ∧
      ((Odd n ∨ 2 * finrank ℚ (realPartField z) ≤ n) → μ = ((n:ℚ)-1)/2) := by
  let r := sSup (proportionalRanks z n)
  have nonempty : (proportionalRanks z n).Nonempty := by
    refine ⟨0, ⊥, 1, bot_le, ?_, by simp⟩
    simp
  have hr : r ≤ min (n/2+1) (finrank ℚ (realPartField z)) := by
    apply csSup_le nonempty
    rintro _ ⟨V,c,hV,hp,rfl⟩
    exact real_proportional_dimension z hz alg n deg V hV c hp
  obtain ⟨a,b⟩ := le_min_iff.mp hr
  change (_ ∨ _) ∧ _
  by_cases low : 2*r ≤ n+1
  · have hl : (r:ℚ)-1 ≤ ((n:ℚ)-1)/2 := by
      have h : (2:ℚ)*r ≤ n+1 := by exact_mod_cast low
      linarith
    exact ⟨Or.inl (max_eq_left hl), fun _ => max_eq_left hl⟩
  · have hn' : n = 2*(r-1) := by omega
    have hr' : 2 ≤ r := by omega
    have en : (n:ℚ) = 2*((r:ℚ)-1) := by exact_mod_cast (show (n:ℤ) = 2*((r:ℤ)-1) by omega)
    have hmax : max (((n:ℚ)-1)/2) ((r:ℚ)-1) = (n:ℚ)/2 := by rw [max_eq_right] <;> linarith
    refine ⟨Or.inr hmax, ?_⟩
    rintro (⟨k,hk⟩ | hsmall) <;> omega
end Schmidt
