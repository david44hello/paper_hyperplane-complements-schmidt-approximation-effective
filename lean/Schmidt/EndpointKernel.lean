/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Schmidt.Endpoint
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Schmidt
open Matrix Finset

private theorem column_test {K : Type*} [Field K] [CharZero K] {s : ℕ}
    (A : Matrix (Fin s) (Fin s) ℤ) (hA : A.det ≠ 0) (v : Fin s → K)
    (h : ∀ r, ∑ c, (A r c : K)*v c = 0) : v = 0 := by
  let B := A.map (fun a : ℤ => (a : K))
  have good : B.det ≠ 0 := by
    dsimp [B]
    rw [← Int.cast_det]
    exact_mod_cast hA
  apply Matrix.mulVec_injective_of_det_ne_zero good
  rw [Matrix.mulVec_zero]
  exact funext h

/-- A square evaluation system with arbitrary distinct nonnegative exponents
and decreasing positive node exponents has trivial kernel in characteristic zero. -/
theorem ordinary_endpoint_kernel {K : Type*} [Field K] [CharZero K] (M s : ℕ)
    (hM : 2 ≤ M) (j : Fin s → ℕ) (hj : StrictAnti j) (pos : ∀ i, 0 < j i)
    (C : Finset ℕ) (size : C.card = s) (a : ℕ → K)
    (zero : ∀ r, ∑ c ∈ C, (M:K)^(j r*c) * a c = 0) : ∀ c ∈ C, a c = 0 := by
  classical
  let b := C.orderIsoOfFin size
  let e (i : Fin s) := (b i).val
  have he : StrictMono e := (C.orderEmbOfFin size).strictMono
  have eqn (f : ℕ → K) : ∑ i, f (e i) = ∑ c ∈ C, f c :=
    (b.toEquiv.sum_comp fun i => f i.val).trans (Finset.sum_attach C f)
  have cancel := column_test _ (ordinary_endpoint_minor M hM j e hj pos he)
    (fun i => a (e i)) (fun r => by
      simp only [Matrix.of_apply,Int.cast_pow,Int.cast_natCast]
      exact (eqn (fun c => (M:K)^(j r*c)*a c)).trans (zero r))
  intro c hc
  simpa [e] using congrFun cancel (b.symm ⟨c,hc⟩)

/-- The square system with ordinary columns C and the one column obtained
by summing the powers indexed by E. This is the post-elimination system for
the distinguished endpoint coordinate. -/
theorem summed_endpoint_kernel {K : Type*} [Field K] [CharZero K] (M s : ℕ)
    (hM : 2 ≤ M) (j : Fin s → ℕ) (hj : StrictAnti j) (pos : ∀ i, 0 < j i)
    (C E : Finset ℕ) (nonempty : E.Nonempty) (disj : Disjoint C E)
    (size : C.card + 1 = s) (a : ℕ → K) (u : K)
    (zero : ∀ r, (∑ c ∈ C, (M:K)^(j r*c) * a c) + (∑ l ∈ E, (M:K)^(j r*l)) * u = 0) :
    u = 0 ∧ ∀ c ∈ C, a c = 0 := by
  classical
  let l := E.min' nonempty
  have hl : l ∈ E := E.min'_mem nonempty
  have out : l ∉ C := fun hc => Finset.disjoint_left.mp disj hc hl
  let D := insert l C
  have sz : D.card = s := by simpa [D,out] using size
  let b := D.orderIsoOfFin sz
  let e (i : Fin s) := (b i).val
  have he : StrictMono e := (D.orderEmbOfFin sz).strictMono
  let p := b.symm ⟨l,mem_insert_self ..⟩
  have ep : e p = l := by simp [e,p]
  let col (r : Fin s) (c : ℕ) : ℤ := (M:ℤ)^(j r*c)
  let A := Matrix.of (fun r c : Fin s => col r (e c))
  let F := A.updateCol p (fun r => ∑ k ∈ E, col r k)
  have good : F.det ≠ 0 := summed_endpoint_column M hM j e hj pos he p E (ep ▸ hl)
    (fun k hk => ep ▸ E.min'_le _ hk)
  let v (i : Fin s) := if i=p then u else a (e i)
  have eqn (f : ℕ → K) : ∑ i, f (e i) = ∑ c ∈ D, f c :=
    (b.toEquiv.sum_comp fun i => f i.val).trans (Finset.sum_attach D f)
  have cancel : v = 0 := by
    apply column_test F good
    intro r
    let f (c : ℕ) := if c=l then (∑ k ∈ E, (M:K)^(j r*k))*u else (M:K)^(j r*c)*a c
    have val (i : Fin s) : (F r i : K)*v i = f (e i) := by
      by_cases hi : i=p
      · subst i; simp [F,A,v,f,ep,col]
      · have el : e i ≠ l := fun heq => hi (he.injective (heq.trans ep.symm))
        simp [F,A,v,f,hi,el,col]
    simp_rw [val]
    rw [eqn, show D = insert l C from rfl, sum_insert out]
    have same : ∑ i ∈ C, f i = ∑ i ∈ C, (M:K)^(j r*i)*a i := by
      apply sum_congr rfl
      intro i hi
      exact ite_eq_right (fun heq : i=l => out (heq ▸ hi))
    simpa [f,l,add_comm] using (show f l + ∑ c ∈ C, f c = 0 by
      rw [same]; simpa [f,add_comm] using zero r)
  refine ⟨by simpa [v] using congrFun cancel p, ?_⟩
  intro c hc
  let i := b.symm ⟨c, mem_insert_of_mem hc⟩
  have ei : e i = c := by simp [e,i]
  have ne : i ≠ p := by intro h; exact out ((ei.symm.trans ((congrArg e h).trans ep)) ▸ hc)
  simpa [v,ne,ei] using congrFun cancel i
end Schmidt
