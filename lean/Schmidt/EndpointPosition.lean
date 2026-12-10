/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Schmidt.GeneralPosition
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Schmidt
open Finset Matrix

/-- Any n+2 of the displayed 2(n+1) integral rows in projective dimension
n+1 have zero common vector kernel over every characteristic-zero field. -/
theorem endpoint_rows_general_position {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (I J : Finset (Fin (n+1))) (size : I.card + J.card = n+2) (x : Fin (n+2) → K)
    (ordinary : ∀ i ∈ I, ∑ k, (endpointRows n (.inl i) k : K)*x k = 0)
    (modified : ∀ i ∈ J, ∑ k, (endpointRows n (.inr i) k : K)*x k = 0) : x = 0 := by
  classical
  let M := (n+1).factorial + 1
  let a (k : ℕ) : K := if hk : k < n+2 then x ⟨k,hk⟩ else 0
  let cols := I.image (fun i : Fin (n+1) => i.val+1)
  let b := J.orderIsoOfFin rfl
  let row (i : Fin J.card) : Fin (n+1) := (b i.rev).val
  let j (i : Fin J.card) : ℕ := (row i).val+1
  have mono : StrictAnti j := fun _ _ h => Nat.succ_lt_succ
    ((J.orderEmbOfFin rfl).strictMono (Fin.rev_strictAnti h))
  have ccard : cols.card = I.card := card_image_of_injective _ fun i k h =>
    Fin.ext (Nat.add_right_cancel h)
  have cap : J.card ≤ n+1 := (Finset.card_le_univ J).trans_eq (Fintype.card_fin _)
  have restriction (r : Fin J.card) :
      ∑ k ∈ range (n+1), (M:K)^(j r*k) * (if k = 0 then a 0 else a k - a (n+1)) = 0 := by
    have h := modified (row r) (b r.rev).property
    rw [Fin.sum_univ_succ] at h
    simp only [endpointRows, Fin.cons_zero, Fin.cons_succ, Int.cast_one, one_mul] at h
    rw [Fin.sum_univ_castSucc] at h
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Int.cast_neg, Int.cast_sum, Int.cast_pow,
      Int.cast_natCast, ← pow_mul] at h
    rw [sum_range_succ', ← Fin.sum_univ_eq_sum_range]
    simp only [Nat.succ_ne_zero, ite_false, ite_true, Nat.mul_zero, pow_zero, one_mul,
      a, dite_eq_left (by omega : n+1 < n+2), dite_eq_left (by omega : 0 < n+2)]
    have val (i : Fin n) : a (i.val+1) = x i.castSucc.succ := dite_eq_left (by omega)
    change (∑ i : Fin n, (M:K)^(j r*(i.val+1))*(a (i.val+1) - x _)) + x 0 = 0
    simp_rw [val,mul_sub]
    rw [sum_sub_distrib, ← sum_mul]
    dsimp [j,M] at *
    rw [show (⟨n+1,by omega⟩ : Fin (n+2)) = Fin.last (n+1) from rfl]
    linear_combination h
  have zero := endpoint_general_position (K := K) (n+1) J.card M
    (by dsimp [M]; have := Nat.factorial_pos (n+1); omega) cols (by
      intro k hk; obtain ⟨i,_,rfl⟩ := mem_image.mp hk
      exact mem_Icc.mpr ⟨by omega,by omega⟩)
    (by omega) cap j mono (fun _ => Nat.succ_pos _) a (by
      intro k hk; obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      have h := ordinary i hi
      have hv : a (i.val+1) = x i.succ := dite_eq_left (by omega)
      rw [hv]
      simpa [endpointRows,Pi.single_apply] using h) restriction
  funext k
  simpa [a,k.isLt] using zero k (by omega)
end Schmidt
