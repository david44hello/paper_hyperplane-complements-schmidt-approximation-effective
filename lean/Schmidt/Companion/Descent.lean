/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Schmidt.Descent
public import Schmidt.Companion.EffectiveInput
import Mathlib.Tactic

/-! UNREFEREED. The announced input appears as an explicit hypothesis. -/
@[expose] public section
noncomputable section
namespace Schmidt.Companion
open NumberField Module Height
variable {K : Type} [Field K] [NumberField K] {r count : ℕ}

/-- On nonzero vectors the announced absolute height agrees with Mathlib's
relative height divided by the absolute field degree. -/
theorem projectiveLog_eq {x : Fin r → K} (hx : x ≠ 0) :
    projectiveLog x = logHeight x / finrank ℚ K := by
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rfl

/-- Theorem 2.3, one descent step simultaneously for all frame assignments,
places and precisions using a fixed row list. The finite collection depends
only on the field and the rows. Every exceptional hyperplane is proper. -/
theorem uniform_finite_step (input : AnnouncedEffectiveSubspace) (L : Fin count → Fin r → K)
    (hr : 2 ≤ r) :
    ∃ S : Finset (Submodule K (Fin r → K)), (∀ W ∈ S, W ≠ ⊤) ∧
      ∀ (D : LocalFrames K r count) (t : ℕ) (x : Fin r → K), D.row = L → x ≠ 0 →
        D.defect x ≤ Real.exp (-(r+1/((t:ℝ)+1)) * finrank ℚ K * projectiveLog x) →
        (threshold r count (finrank ℚ K) t : ℝ) *
            (1+D.rowBound+Real.log |(discr K : ℝ)|+D.primeCost) < projectiveLog x →
        ∃ W ∈ S, x ∈ W := by
  classical
  let B := (4:ℝ)^r * ((r:ℝ)+1)^2 * (1 + ⨆ j, projectiveLog (Fin.cons 1 (L j)))
  let d : ℝ := finrank ℚ K
  have h := Schmidt.finite_bounded_hyperplanes K r (B*d)
  refine ⟨h.toFinset, ?_, ?_⟩
  · intro W hW
    obtain ⟨y,hy,_,rfl⟩ := h.mem_toFinset.mp hW
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    intro all
    have mem : Pi.single i (1:K) ∈ Schmidt.hyperplane y := by rw [all]; trivial
    exact hi (by simpa [Schmidt.mem_hyperplane, Pi.single_apply] using mem)
  · intro D t x hL hx hsmall hbig
    obtain ⟨y,hy,ortho,hbound⟩ := input K r count t hr D x hx hsmall hbig
    refine ⟨Schmidt.hyperplane y, h.mem_toFinset.mpr ⟨y,hy,?_,rfl⟩,
      (Schmidt.mem_hyperplane _ _).mpr ortho⟩
    have hd : (0:ℝ) < d := by dsimp [d]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
    apply (div_le_iff₀ hd).mp
    rw [← projectiveLog_eq hy]
    simpa [B, LocalFrames.rowBound, hL] using hbound
end Schmidt.Companion
