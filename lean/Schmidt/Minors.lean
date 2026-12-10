/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Schmidt
open Matrix Finset Equiv

/-- Proposition 3.4, the noncancellation of the generalized Vandermonde
minors. Rows are ordered by decreasing positive node exponent. In the last
column expansion the least missing exponent gives the distinguished summand. -/
theorem endpoint_minor_sum {s : ℕ} {I : Type*} [Fintype I] (b : I)
    (M : ℕ) (hM : 2 ≤ M) (j : Fin s → ℕ) (hj : StrictAnti j) (pos : ∀ i, 0 < j i)
    (e : I → Fin s → ℕ) (he : StrictMono (e b))
    (least : ∀ a ≠ b, (∀ i, e b i ≤ e a i) ∧ ∃ i, e b i < e a i) :
    (∑ a, (Matrix.of (fun r c : Fin s => (M : ℤ) ^ (j r * e a c))).det) ≠ 0 := by
  classical
  let d (a : I) (σ : Perm (Fin s)) := ∑ i, j (σ i) * e a i
  let k := d b 1
  have perm (σ : Perm (Fin s)) (hσ : σ ≠ 1) : k < d b σ := by
    apply (hj.antitone.antivary he.monotone).sum_mul_lt_sum_comp_perm_mul_iff.mpr
    intro hanti
    have mh := he.trans_antivary hanti
    have mono : StrictMono σ := by
      intro x y hxy
      have le : σ x ≤ σ y := hj.le_iff_ge.mp (mh hxy.le)
      exact le.lt_of_ne (σ.injective.ne hxy.ne)
    apply hσ
    apply Equiv.ext
    intro x
    exact congrFun mono.eq_id x
  have smaller (a : I) (σ : Perm (Fin s)) (h : (a,σ) ≠ (b,1)) : k < d a σ := by
    by_cases ab : a=b
    · subst a; exact perm σ (fun heq => h (Prod.ext rfl heq))
    obtain ⟨all, i, hi⟩ := least a ab
    have le : k ≤ d b σ := (hj.antitone.antivary he.monotone).sum_mul_le_sum_comp_perm_mul
    exact lt_of_le_of_lt le (Finset.sum_lt_sum (fun i _ => Nat.mul_le_mul_left _ (all i))
      ⟨i,mem_univ _,Nat.mul_lt_mul_of_pos_left hi (pos _)⟩)
  let term (t : I × Perm (Fin s)) : ℤ := (Equiv.Perm.sign t.2 : ℤ) * (M : ℤ) ^ d t.1 t.2
  have expansion : (∑ a, (Matrix.of (fun r c : Fin s => (M : ℤ) ^ (j r * e a c))).det) =
      ∑ t, term t := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.det_apply', Matrix.of_apply, term, d, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [expansion]
  intro zero
  let t₀ : I × Perm (Fin s) := (b,1)
  have rest : (M : ℤ) ^ (k+1) ∣ ∑ t ∈ univ.erase t₀, term t := by
    apply Finset.dvd_sum
    intro t ht
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (smaller _ _ (ne_of_mem_erase ht))) _
  have key := sum_erase_add (s := univ) term (mem_univ t₀)
  rw [zero] at key
  have dvd : (M : ℤ) ^ (k+1) ∣ term t₀ := by
    rw [eq_neg_of_add_eq_zero_right key]; exact dvd_neg.mpr rest
  have impossible : M ^ (k+1) ∣ M ^ k := by
    exact_mod_cast (show (M : ℤ) ^ (k+1) ∣ (M : ℤ)^k by simpa [term,t₀,k] using dvd)
  exact (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < M)).mp impossible |>.not_gt (Nat.lt_succ_self k)
end Schmidt
