/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Schmidt.EndpointKernel
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Schmidt
open Finset

/-- Proposition 3.4 in homogeneous coordinates indexed by 0,…,n.
I indexes the selected ordinary coordinate rows. The s primed rows are
listed in decreasing node order. Their displayed equations are written in
the equivalent polynomial form with coefficients x_k−x_n for 0<k<n. -/
theorem endpoint_general_position {K : Type*} [Field K] [CharZero K] (n s M : ℕ)
    (hM : 2 ≤ M) (I : Finset ℕ) (index : I ⊆ Icc 1 n) (size : I.card+s = n+1)
    (hs : s ≤ n) (j : Fin s → ℕ) (hj : StrictAnti j) (pos : ∀ i, 0 < j i)
    (x : ℕ → K) (coord : ∀ k ∈ I, x k = 0)
    (primed : ∀ r, ∑ k ∈ range n, (M:K)^(j r*k) * (if k=0 then x 0 else x k-x n) = 0) :
    ∀ k ≤ n, x k = 0 := by
  classical
  let C := range n \ I
  let E := range n ∩ I
  let a (k : ℕ) := if k=0 then x 0 else x k-x n
  have part : Disjoint C E := by
    refine disjoint_left.mpr fun k hc he => ?_
    exact (mem_sdiff.mp hc).2 (mem_inter.mp he).2
  have union : C ∪ E = range n := by ext k; simp [C,E]; tauto
  have count := card_union_of_disjoint part
  rw [union,card_range] at count
  have out (r : Fin s) : (∑ c ∈ C, (M:K)^(j r*c)*a c) +
      (∑ l ∈ E, (M:K)^(j r*l)) * (-x n) = 0 := by
    rw [sum_mul]
    have eqn : ∑ l ∈ E, (M:K)^(j r*l)*(-x n) = ∑ l ∈ E, (M:K)^(j r*l)*a l := by
      apply sum_congr rfl
      intro l hl
      have hi := (mem_inter.mp hl).2
      have hn : l ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (index hi)).1
      simp [a,hn,coord l hi]
    rw [eqn,← sum_union part,union]
    exact primed r
  have bounds : (∀ k ∈ C, a k = 0) ∧ x n = 0 := by
    by_cases hn : n ∈ I
    · have eqE : E = I.erase n := by
        ext k
        simp only [E, mem_inter,mem_range,mem_erase]
        constructor
        · rintro ⟨lt,hk⟩; exact ⟨lt.ne,hk⟩
        · rintro ⟨ne,hk⟩; exact ⟨lt_of_le_of_ne (mem_Icc.mp (index hk)).2 ne,hk⟩
      have csz : C.card = s := by rw [eqE,card_erase_of_mem hn] at count; omega
      exact ⟨ordinary_endpoint_kernel M s hM j hj pos C csz a (fun r => by simpa [coord n hn] using out r),
        coord n hn⟩
    · have eqE : E = I := by
        apply le_antisymm inter_subset_right
        intro k hk
        exact mem_inter.mpr ⟨mem_range.mpr (lt_of_le_of_ne (mem_Icc.mp (index hk)).2 (fun h => hn (h ▸ hk))),hk⟩
      have csz : C.card+1 = s := by rw [eqE] at count; omega
      have ne : E.Nonempty := card_pos.mp (by rw [eqE]; omega)
      obtain ⟨hn',hc⟩ := summed_endpoint_kernel M s hM j hj pos C E ne part csz a (-x n) out
      exact ⟨hc,neg_eq_zero.mp hn'⟩
  intro k hk
  by_cases eqn : k=n
  · simpa [eqn] using bounds.2
  by_cases hi : k ∈ I
  · exact coord k hi
  have h := bounds.1 k (mem_sdiff.mpr ⟨mem_range.mpr (lt_of_le_of_ne hk eqn),hi⟩)
  by_cases hk0 : k=0 <;> simpa [a,hk0,bounds.2] using h
end Schmidt
