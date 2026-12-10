/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Schmidt.Minors
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Schmidt
open NumberField Matrix Finset

/-- The ordinary minor is the singleton instance of the signed expansion. -/
theorem ordinary_endpoint_minor {s : ℕ} (M : ℕ) (hM : 2 ≤ M)
    (j e : Fin s → ℕ) (hj : StrictAnti j) (pos : ∀ i, 0 < j i) (he : StrictMono e) :
    (Matrix.of (fun r c : Fin s => (M : ℤ)^(j r * e c))).det ≠ 0 := by
  simpa using endpoint_minor_sum (I := Unit) () M hM j hj pos (fun _ => e) he (by simp)

/-- The modified minor with a column equal to the sum of the missing-power
columns. All other exponents are kept in place, including the constant column. -/
theorem summed_endpoint_column {s : ℕ} (M : ℕ) (hM : 2 ≤ M) (j e : Fin s → ℕ)
    (hj : StrictAnti j) (pos : ∀ i, 0 < j i) (he : StrictMono e)
    (p : Fin s) (E : Finset ℕ) (hp : e p ∈ E) (least : ∀ l ∈ E, e p ≤ l) :
    let A := Matrix.of (fun r c : Fin s => (M : ℤ) ^ (j r * e c))
    (A.updateCol p (fun r => ∑ l ∈ E, (M:ℤ)^(j r * l))).det ≠ 0 := by
  classical
  let A := Matrix.of (fun r c : Fin s => (M : ℤ) ^ (j r * e c))
  let val (a : ℕ) (i : Fin s) := if i = p then a else e i
  have id : val (e p) = e := by funext i; by_cases hi : i=p <;> simp [val,hi]
  have nonzero := endpoint_minor_sum (I := E) ⟨e p,hp⟩ M hM j hj pos
    (fun l => val l.val) (show StrictMono (val (e p)) by rw [id]; exact he) (by
      intro a h
      rw [id]
      have hlt := lt_of_le_of_ne (least a a.property) (fun heq => h (Subtype.ext heq.symm))
      exact ⟨fun i => by by_cases hi : i=p <;> simp [val,hi,hlt.le], p, by simpa [val] using hlt⟩)
  have expand (S : Finset ℕ) : (A.updateCol p (fun r => ∑ l ∈ S, (M:ℤ)^(j r*l))).det =
      ∑ l ∈ S, (Matrix.of (fun r c : Fin s => (M:ℤ) ^ (j r * val l c))).det := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      change (A.updateCol p 0).det = 0
      simpa using Matrix.det_updateCol_smul A p (0:ℤ) (0 : Fin s → ℤ)
    | @insert a S ha ih =>
      simp only [sum_insert ha]
      rw [show (fun r => (M:ℤ)^(j r*a) + ∑ l ∈ S, (M:ℤ)^(j r*l)) =
        (fun r => (M:ℤ)^(j r*a)) + (fun r => ∑ l ∈ S, (M:ℤ)^(j r*l)) from rfl,
        Matrix.det_updateCol_add, ih]
      congr 2
      ext r c
      by_cases hc : c=p <;> simp [A, val, hc]
  change (A.updateCol p _).det ≠ 0
  rw [expand]
  convert nonzero using 1
  exact (Finset.sum_attach E _).symm

/-- The 2(n+1) rows of Proposition 3.4 in projective dimension n+1. -/
def endpointRows (n : ℕ) (label : Fin (n+1) ⊕ Fin (n+1)) : Fin (n+2) → ℤ :=
  match label with
  | .inl i => Pi.single i.succ 1
  | .inr j =>
    let t : ℤ := ((n+1).factorial + 1 : ℕ)^((j:ℕ)+1)
    let a (k : Fin n) := t^((k:ℕ)+1)
    Fin.cons 1 (Fin.snoc a (-(∑ k, a k)))

def endpointPoint {K : Type*} [Field K] (n : ℕ) (u : K) : Fin (n+2) → K := Fin.cons u (fun _ => 1)

theorem endpoint_ne_zero {K : Type*} [Field K] (n : ℕ) (u : K) : endpointPoint n u ≠ 0 := by
  intro he
  have := congrFun he (Fin.succ (0 : Fin (n+1)))
  simp [endpointPoint] at this

/-- Distinct parameters give distinct projective points on the joining line. -/
theorem endpoint_projective_injective (K : Type*) [Field K] (n : ℕ) :
    Function.Injective (fun u : K => Projectivization.mk K (endpointPoint n u) (endpoint_ne_zero n u)) := by
  intro u v huv
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp huv
  have h1 : a=1 := by simpa [endpointPoint] using congrFun ha (Fin.succ (0 : Fin (n+1)))
  simpa [endpointPoint,h1,eq_comm] using congrFun ha 0

/-- Every finite place where u is a unit contributes exactly one to the
integrality defect for every displayed hyperplane. -/
theorem endpoint_local_factor {K : Type*} [Field K] [NumberField K] (v : FinitePlace K)
    (u : K) (hu : v u = 1) (n : ℕ) (l : Fin (n+1) ⊕ Fin (n+1)) :
    let y := fun i => (endpointRows n l i : K)
    let x := endpointPoint n u
    (⨆ i, v (y i)) = 1 ∧ (⨆ i, v (x i)) = 1 ∧ v (∑ i, y i*x i) = 1 := by
  classical
  have eint (a : ℤ) : v (a:K) ≤ 1 :=
    IsNonarchimedean.apply_intCast_le_one (f := v.val) (by simp) (map_one _) (map_neg_eq_map _) v.add_le
  have entry : ∃ i, endpointRows n l i = 1 := by
    cases l with
    | inl j => exact ⟨j.succ, by simp [endpointRows]⟩
    | inr j => exact ⟨0,rfl⟩
  obtain ⟨p,hp⟩ := entry
  refine ⟨le_antisymm (ciSup_le fun i => eint _) (Finite.le_ciSup_of_le p (by simp [hp])), ?_, ?_⟩
  · apply le_antisymm (ciSup_le fun i => ?_) (Finite.le_ciSup_of_le (0 : Fin (n+2)) (by simp [endpointPoint,hu]))
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [endpointPoint,hu]
  · cases l with
    | inl j => simp [endpointRows, Pi.single_apply, endpointPoint]
    | inr j =>
      rw [Fin.sum_univ_succ]
      simp only [endpointRows, endpointPoint, Fin.cons_zero, Fin.cons_succ, Int.cast_one, one_mul, mul_one]
      rw [Fin.sum_univ_castSucc]
      simp [hu]

/-- An infinite group of T-unit parameters produces infinitely many distinct
projective points and every parameter satisfies every finite-place test. -/
theorem endpoint_infinite_integral_family (K : Type*) [Field K] [NumberField K] (n : ℕ)
    (T : Finset (FinitePlace K)) (U : Set K) (inf : U.Infinite)
    (unit : ∀ u ∈ U, ∀ v : FinitePlace K, v ∉ T → v u = 1) :
    ((fun u : K => Projectivization.mk K (endpointPoint n u) (endpoint_ne_zero n u)) '' U).Infinite ∧
    ∀ u ∈ U, ∀ v : FinitePlace K, v ∉ T → ∀ l : Fin (n+1) ⊕ Fin (n+1),
      (⨆ i, v (endpointRows n l i : K)) = 1 ∧ (⨆ i, v (endpointPoint n u i)) = 1 ∧
        v (∑ i, (endpointRows n l i : K)*endpointPoint n u i) = 1 := by
  exact ⟨inf.image (endpoint_projective_injective K n).injOn,
    fun u hu v hv l => endpoint_local_factor v u (unit u hu v hv) n l⟩
end Schmidt
