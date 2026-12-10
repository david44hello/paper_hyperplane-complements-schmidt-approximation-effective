/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Schmidt
open Finset Module Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def prefixSpace (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (v : ℕ → V) (r : ℕ) : Submodule K V := span K (v '' (range r : Set ℕ))

open Classical in
def greedyStep (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (v : ℕ → V) (i : ℕ) : ℝ := if v i ∈ prefixSpace K v i then 0 else 1

theorem prefix_rank_sum (v : ℕ → V) (r : ℕ) :
    ∑ i ∈ range r, greedyStep K v i = finrank K (prefixSpace K v r) := by
  classical
  induction r with
  | zero =>
    have empty : prefixSpace K v 0 = ⊥ := by
      apply le_bot_iff.mp
      apply span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact (Finset.notMem_empty i hi).elim
    rw [empty]
    simp
  | succ r ih =>
    have next : prefixSpace K v (r+1) = prefixSpace K v r ⊔ span K {v r} := by
      simp only [prefixSpace, range_add_one, coe_insert, Set.image_insert_eq, span_insert, sup_comm]
    rw [sum_range_succ, ih, next]
    by_cases h : v r ∈ prefixSpace K v r
    · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h)]
      simp [greedyStep,h]
    · rw [finrank_sup_span_singleton h]
      simp [greedyStep,h]

private theorem abel (a t : ℕ → ℝ) (h : ℕ) :
    ∑ i ∈ range h, a i * (t i-t h) =
      ∑ j ∈ range h, (∑ i ∈ range (j+1), a i) * (t j-t (j+1)) := by
  induction h with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (f := fun j => (∑ i ∈ range (j+1), a i) * _), ← ih]
    have decomp (i : ℕ) : a i * (t i-t (n+1)) = a i * (t i-t n) + a i * (t n-t (n+1)) := by ring
    rw [sum_congr (rfl : range n = _) (fun i _ => decomp i)]
    rw [sum_add_distrib, ← sum_mul, sum_range_succ]
    ring

/-- Lemma 3.2, local Nochka inequality. Prefix weights are controlled by the
actual linear rank until the greedy procedure reaches full span at index h.
The tail contributes exactly the stated excess times the cutoff value. -/
theorem nochka_greedy_bound (v : ℕ → V) (t w : ℕ → ℝ) (q h : ℕ) (hq : h < q)
    (order : Antitone t) (nonneg : ∀ i < q, 0 ≤ w i)
    (capacity : ∀ j < h, ∑ i ∈ range (j+1), w i ≤ finrank K (prefixSpace K v (j+1)))
    (full : prefixSpace K v (h+1) = ⊤) :
    ∑ i ∈ range q, w i * t i ≤ ∑ i ∈ range q, greedyStep K v i * t i +
      ((∑ i ∈ range q, w i) - finrank K V) * t h := by
  classical
  have mono {a b : ℕ} (hab : a ≤ b) : prefixSpace K v a ≤ prefixSpace K v b :=
    span_mono (Set.image_mono (by exact_mod_cast Finset.range_mono hab))
  have after (i : ℕ) (hi : h < i) : greedyStep K v i = 0 := by
    have ht : prefixSpace K v i = ⊤ := top_unique (full ▸ mono hi)
    simp [greedyStep,ht]
  have first : ∑ i ∈ range h, w i*(t i-t h) ≤ ∑ i ∈ range h, greedyStep K v i*(t i-t h) := by
    rw [abel,abel]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      ((capacity j (mem_range.mp hj)).trans_eq (prefix_rank_sum v (j+1)).symm)
      (sub_nonneg.mpr (order (Nat.le_succ j)))
  have shifted : ∑ i ∈ range q, w i*(t i-t h) ≤ ∑ i ∈ range q, greedyStep K v i*(t i-t h) := by
    rw [← Nat.add_sub_of_le hq.le, sum_range_add, sum_range_add]
    apply add_le_add first
    apply sum_le_sum
    intro j hj
    by_cases hzero : j=0
    · simp [hzero]
    · have hj' := mem_range.mp hj
      rw [after _ (by omega), zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (nonneg _ (by omega)) (sub_nonpos.mpr (order (by omega)))
  have finalSpan : prefixSpace K v q = ⊤ := top_unique (full ▸ mono hq)
  have count := prefix_rank_sum (K := K) v q
  rw [finalSpan,finrank_top] at count
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, count] at shifted
  linarith
end Schmidt
