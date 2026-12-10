/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Schmidt
open NumberField Height Set
variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

/-- The hyperplane cut out by a coefficient vector. -/
def hyperplane (y : Fin r → K) : Submodule K (Fin r → K) :=
  LinearMap.ker (∑ i, y i • (LinearMap.proj i : (Fin r → K) →ₗ[K] K))

omit [NumberField K] in
theorem mem_hyperplane (y x : Fin r → K) : x ∈ hyperplane y ↔ ∑ i, y i * x i = 0 := by
  simp [hyperplane, LinearMap.mem_ker, LinearMap.sum_apply]

/-- Theorem 2.3(3). A bounded projective height gives a finite family of
actual hyperplanes over a fixed number field. The bound uses Mathlib's
relative logarithmic height, equal to the absolute height times the degree. -/
theorem finite_bounded_hyperplanes (K : Type*) [Field K] [NumberField K] (r : ℕ) (B : ℝ) :
    {W : Submodule K (Fin r → K) | ∃ y : Fin r → K, y ≠ 0 ∧ logHeight y ≤ B ∧
      W = hyperplane y}.Finite := by
  classical
  let C := {x : K | logHeight₁ x ≤ B}
  have finite : C.Finite := finite_setOfPred_logHeight₁_le K B
  let _ := finite.fintype
  let cut (z : Fin r → C) := hyperplane (fun i => (z i : K))
  apply (Set.finite_range cut).subset
  rintro W ⟨y, hy, hB, rfl⟩
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hy
  change y p ≠ 0 at hp
  let z := (y p)⁻¹ • y
  have zp : z p = 1 := by simp [z,hp]
  have same : logHeight z = logHeight y := logHeight_smul_eq_logHeight y (inv_ne_zero hp)
  have small (i : Fin r) : z i ∈ C := by
    change logHeight₁ (z i) ≤ B
    rw [logHeight₁_eq_logHeight]
    have hf : ![z i, (1:K)] = z ∘ ![i,p] := by ext j; fin_cases j <;> simp [zp]
    rw [hf]
    exact (logHeight_comp_le ![i,p] z).trans (same ▸ hB)
  refine ⟨fun i => ⟨z i,small i⟩, ?_⟩
  ext x
  change x ∈ hyperplane z ↔ _
  simp only [mem_hyperplane, z, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  simp [hp]

/-- Proposition 2.2(3) with the pivot moved to the first coordinate and
normalized to one. Dropping the pivot recovers every free coordinate. -/
theorem sparse_elimination (y : Fin r → K) :
    ∃ F : (Fin r → K) →ₗ[K] (Fin (r+1) → K), Function.Injective F ∧
      LinearMap.range F = hyperplane (Fin.cons 1 y) ∧
      (∀ u, F u = Fin.cons (-(∑ i, y i * u i)) u) ∧
      ∀ u, logHeight u ≤ logHeight (F u) := by
  let F : (Fin r → K) →ₗ[K] (Fin (r+1) → K) := {
    toFun u := Fin.cons (-(∑ i, y i * u i)) u
    map_add' u v := by ext j; refine Fin.cases ?_ (fun _ => ?_) j <;> simp [mul_add, Finset.sum_add_distrib, add_comm]
    map_smul' c u := by
      ext j; refine Fin.cases ?_ (fun _ => ?_) j <;> simp [mul_left_comm, Finset.mul_sum] }
  have tailF (u : Fin r → K) : u = F u ∘ Fin.succ := by
    funext i; simp [F,Function.comp]
  refine ⟨F, fun x y h => (tailF x).trans ((congrArg (fun v => v ∘ Fin.succ) h).trans
    (tailF y).symm), ?_, fun _ => rfl, fun u => ?_⟩
  · ext x
    rw [mem_hyperplane]
    constructor
    · rintro ⟨u,rfl⟩
      simp [F,Fin.sum_univ_succ]
    · intro hx
      refine ⟨Fin.tail x, ?_⟩
      ext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [Fin.sum_univ_succ] at hx
        change -(∑ i, y i * x i.succ) = x 0
        exact (eq_neg_of_add_eq_zero_left hx).symm
      · simp [F,Fin.tail]
  · nth_rw 1 [tailF u]
    exact logHeight_comp_le _ _
end Schmidt
