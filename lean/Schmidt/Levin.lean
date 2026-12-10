/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Schmidt
open Module Set Finset

/-- Proposition 3.5. For a terminal family of proportional classes in
m-subgeneral position the projective dimension is at most floor(m/(q-m)).
The vectors are the restricted linear forms in the dual of the terminal space. -/
theorem levin_terminal_dimension {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {k q m : ℕ} (hq : m < q) (b : Basis (Fin (k+1)) K (Dual K W))
    (row : Fin q → Dual K W) (tag : Fin q → Fin (k+1))
    (multiple : ∀ i, ∃ a : K, row i = a • b (tag i))
    (position : ∀ S : Finset (Fin q), m < S.card → Submodule.span K (row '' (S : Set (Fin q))) = ⊤) :
    k ≤ m / (q-m) := by
  classical
  let fiber (j : Fin (k+1)) := univ.filter fun i => tag i = j
  have lb (j : Fin (k+1)) : q-m ≤ (fiber j).card := by
    let rest := univ.filter fun i => tag i ≠ j
    have bound : rest.card ≤ m := by
      by_contra! large
      have proper : Submodule.span K (row '' (rest : Set (Fin q))) ≤ LinearMap.ker (b.coord j) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, hi, rfl⟩
        obtain ⟨a, ha⟩ := multiple i
        have ne : tag i ≠ j := (mem_filter.mp hi).2
        change b.coord j (row i) = 0
        rw [ha, map_smul, Basis.coord_apply, Basis.repr_self_apply]
        simp [ne]
      rw [position rest large] at proper
      have h := proper (show b j ∈ (⊤ : Submodule K (Dual K W)) from trivial)
      simp [LinearMap.mem_ker] at h
    have eqn := card_filter_add_card_filter_not (s := (univ : Finset (Fin q))) (p := fun i => tag i = j)
    change (fiber j).card + rest.card = _ at eqn
    simp only [card_univ, Fintype.card_fin] at eqn
    omega
  have count : (∑ j, (fiber j).card) = q := by
    simpa [fiber] using (card_eq_sum_card_fiberwise (s := (univ : Finset (Fin q)))
      (t := (univ : Finset (Fin (k+1)))) (f := tag) (by simp)).symm
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin (k+1)))) (fun j _ => lb j)
  rw [count] at h
  simp at h
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  rw [Nat.add_mul, one_mul] at h
  omega
end Schmidt
