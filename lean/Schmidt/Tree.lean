/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Schmidt.Descent
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Schmidt
open Module NumberField Submodule Set

/-- Proposition 2.2(4). Normalizing at a nonzero pivot before taking traces
preserves the relation and makes one coordinate the nonzero relative degree. -/
theorem trace_relation {K E ι : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [CharZero K] [Fintype ι] (x : ι → K) (y : ι → E)
    (j : ι) (hy : y j ≠ 0) (rel : ∑ i, y i * algebraMap K E (x i) = 0) :
    let c := fun i => Algebra.trace K E ((y j)⁻¹ * y i)
    c j = (finrank K E : K) ∧ c ≠ 0 ∧ ∑ i, c i * x i = 0 := by
  dsimp only
  have pivot : Algebra.trace K E ((y j)⁻¹ * y j) = (finrank K E : K) := by
    rw [inv_mul_cancel₀ hy, ← map_one (algebraMap K E), Algebra.trace_algebraMap]
    simp
  refine ⟨pivot, fun h => ?_, ?_⟩
  · have zero := congrFun h j
    rw [pivot] at zero
    exact (Nat.cast_ne_zero.mpr (finrank_pos (R := K) (M := E)).ne') zero
  · have eq : ∑ i, x i • ((y j)⁻¹ * y i) = 0 := by
      simp only [Algebra.smul_def]
      calc
        _ = (y j)⁻¹ * ∑ i, y i * algebraMap K E (x i) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
        _ = 0 := by rw [rel,mul_zero]
    simpa [map_sum, mul_comm] using congrArg (Algebra.trace K E) eq

/-- Finite subspace descent for Theorem 1.1(2). If a bad point always descends
while its projective dimension k satisfies q ≥ 2m−k+2, finitely many terminal
subspaces suffice, each of projective dimension at most 2m−q+1. -/
theorem ru_vojta_dimension {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (bad : Set V) (q m : ℕ) (hq : q ≤ 2*m)
    (step : ∀ W : Submodule K V, 2*m+2 ≤ q + (finrank K W-1) →
      ∃ children : Finset (Submodule K V), (∀ U ∈ children, U < W) ∧
        ∀ x ∈ bad, x ∈ W → ∃ U ∈ children, x ∈ U) :
    ∃ terminal : Finset (Submodule K V), (∀ U ∈ terminal, finrank K U - 1 ≤ 2*m-q+1) ∧
      ∀ x ∈ bad, ∃ U ∈ terminal, x ∈ U := by
  classical
  have go (n : ℕ) (W : Submodule K V) (size : finrank K W = n) :
      ∃ leaves : Finset (Submodule K V), (∀ U ∈ leaves, finrank K U - 1 ≤ 2*m-q+1) ∧
        ∀ x ∈ bad, x ∈ W → ∃ U ∈ leaves, x ∈ U := by
    induction n using Nat.strong_induction_on generalizing W with
    | h n ih =>
      by_cases stop : finrank K W - 1 ≤ 2*m-q+1
      · exact ⟨{W}, by simpa using stop, fun x _ hx => ⟨W,by simp,hx⟩⟩
      obtain ⟨kids,proper,cover⟩ := step W (by omega)
      have sub (U : kids) := ih (finrank K U.val)
        (size ▸ Submodule.finrank_lt_finrank_of_lt (proper U.val U.property)) U.val rfl
      choose a dim incl using sub
      refine ⟨Finset.univ.biUnion a, ?_, ?_⟩
      · intro U hU
        obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hU
        exact dim i U hi
      · intro x hx hW
        obtain ⟨U,hU,mem⟩ := cover x hx hW
        obtain ⟨Z,hZ,hxZ⟩ := incl ⟨U,hU⟩ x hx mem
        exact ⟨Z, Finset.mem_biUnion.mpr ⟨⟨U,hU⟩, Finset.mem_univ _, hZ⟩, hxZ⟩
  obtain ⟨leaves,dim,cover⟩ := go _ ⊤ rfl
  exact ⟨leaves,dim,fun x hx => cover x hx trivial⟩
end Schmidt
