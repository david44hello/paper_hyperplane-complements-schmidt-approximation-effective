/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Schmidt
open Matrix
open scoped ComplexConjugate

def quadraticValue (z : ℂ) (a : Fin 3 → ℚ) : ℂ := a 0 + a 1 * z + a 2 * z^2

private theorem exterior_identity (z w : ℂ) (a b : Fin 3 → ℚ) :
    quadraticValue z a * quadraticValue w b - quadraticValue w a * quadraticValue z b =
      (w-z) * ((crossProduct a b 2 : ℂ) - (crossProduct a b 1 : ℂ)*(z+w) +
        (crossProduct a b 0 : ℂ)*(z*w)) := by
  simp [quadraticValue, cross_apply]
  ring

/-- The n=2 criterion of Lemma 4.3. A rational plane of quadratics has
dependent evaluations at z and its conjugate exactly when 1, their sum and
their product satisfy a nontrivial rational relation. -/
theorem quadratic_exception (z : ℂ) (hz : conj z ≠ z) :
    (∃ a b : Fin 3 → ℚ, LinearIndependent ℚ ![a,b] ∧
      quadraticValue z a * quadraticValue (conj z) b =
        quadraticValue (conj z) a * quadraticValue z b) ↔
    ∃ c : Fin 3 → ℚ, c ≠ 0 ∧ (c 2 : ℂ) - c 1 * (z + conj z) + c 0 * (z * conj z) = 0 := by
  constructor
  · rintro ⟨a,b,ind,eqn⟩
    refine ⟨crossProduct a b, crossProduct_ne_zero_iff_linearIndependent.mpr ind, ?_⟩
    have h := exterior_identity z (conj z) a b
    rw [eqn, sub_self] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr hz)
  · rintro ⟨c,hc,rel⟩
    obtain ⟨a,b,hab⟩ : ∃ a b : Fin 3 → ℚ, crossProduct a b = c := by
      by_cases h : c 2 = 0
      · refine ⟨![0,0,1], ![c 1,-c 0,0], ?_⟩
        ext i; fin_cases i <;> simp [cross_apply,h]
      · refine ⟨![1,0,-c 0/c 2], ![0,c 2,-c 1], ?_⟩
        ext i; fin_cases i <;> simp [cross_apply,h]
    refine ⟨a,b,crossProduct_ne_zero_iff_linearIndependent.mp (hab ▸ hc), sub_eq_zero.mp ?_⟩
    rw [exterior_identity, hab, rel, mul_zero]
end Schmidt
