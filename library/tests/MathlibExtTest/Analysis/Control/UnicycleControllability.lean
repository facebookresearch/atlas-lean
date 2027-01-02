/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.UnicycleControllability

/-!
# Tests for the kinematic unicycle

Values of the unicycle fields and of their bracket at particular headings, a sideways
displacement reached by a trajectory, a straight-line trajectory, and the heading, which is not
constant along trajectories.
-/

open Set MathlibExt.Analysis.Control

namespace MathlibExtTest.Analysis.Control.UnicycleControllability

/-- At heading `0` the driving field points along the `x`-axis. -/
example (x y : ℝ) : unicycleFields 0 ![x, y, 0] = ![1, 0, 0] := by
  simp [unicycleFields]

/-- At heading `π` the driving field points backwards along the `x`-axis. -/
example (x y : ℝ) : unicycleFields 0 ![x, y, Real.pi] = ![-1, 0, 0] := by
  simp [unicycleFields]

/-- The turning field is `(0, 0, 1)` at every configuration. -/
example (q : Fin 3 → ℝ) : unicycleFields 1 q = ![0, 0, 1] := rfl

/-- At heading `0` the bracket points along the negative `y`-axis, sideways to the direction of
motion. -/
example (x y : ℝ) :
    VectorField.lieBracket ℝ (unicycleFields 0) (unicycleFields 1) ![x, y, 0] = ![0, -1, 0] := by
  rw [lieBracket_unicycleFields]
  simp

/-- At heading `π / 2` the bracket points along the `x`-axis. -/
example (x y : ℝ) :
    VectorField.lieBracket ℝ (unicycleFields 0) (unicycleFields 1) ![x, y, Real.pi / 2] =
      ![1, 0, 0] := by
  rw [lieBracket_unicycleFields]
  simp

/-- Sideways parking: from the origin with heading `0`, the unicycle reaches the configuration one
unit to its left, with heading `0` again, in unit time. -/
example : ∃ u : ℝ → Fin 2 → ℝ, Measurable u ∧ (∃ C, ∀ t ∈ Icc 0 1, ‖u t‖ ≤ C) ∧
    ∃ q : ℝ → Fin 3 → ℝ, ContinuousOn q (Icc 0 1) ∧ q 0 = 0 ∧ q 1 = ![0, 1, 0] ∧
      ∀ t ∈ Icc 0 1, q t = 0 + ∫ s in (0 : ℝ)..t, ∑ i, u s i • unicycleFields i (q s) :=
  unicycle_controllable 0 ![0, 1, 0] one_pos

/-- Driving straight ahead at unit speed from the origin with heading `0` is a trajectory in the
sense used above. -/
example (t : ℝ) :
    (![t, 0, 0] : Fin 3 → ℝ) = ![0, 0, 0] + ∫ s in (0 : ℝ)..t,
      ∑ i, (![1, 0] : Fin 2 → ℝ) i • unicycleFields i ![s, 0, 0] := by
  have h : ∀ s : ℝ,
      ∑ i, (![1, 0] : Fin 2 → ℝ) i • unicycleFields i ![s, 0, 0] = ![1, 0, 0] := by
    intro s
    funext j
    fin_cases j <;> simp [unicycleFields, Fin.sum_univ_two]
  simp only [h, intervalIntegral.integral_const, sub_zero]
  funext j
  fin_cases j <;> simp

/-- The heading `φ` has nonzero derivative everywhere, so it is not constant along all
trajectories in `ℝ³`. -/
example : ¬ ∀ (T : ℝ) (u : ℝ → Fin 2 → ℝ) (q : ℝ → Fin 3 → ℝ), 0 < T → Measurable u →
      (∃ C, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C) → ContinuousOn q (Icc 0 T) →
      (∀ t ∈ Icc 0 T, q t = q 0 + ∫ s in (0 : ℝ)..t, ∑ i, u s i • unicycleFields i (q s)) →
      (∀ t ∈ Icc 0 T, q t ∈ univ) → ∀ t ∈ Icc 0 T, q t 2 = q 0 2 := by
  intro h
  have hD (p : Fin 3 → ℝ) : HasFDerivAt (fun q : Fin 3 → ℝ => q 2)
      (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ) p :=
    (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  refine not_exists_unicycle_first_integral isOpen_univ univ_nonempty
    ⟨fun q => q 2, fun p _ => (hD p).differentiableAt.differentiableWithinAt, fun p _ hp => ?_, h⟩
  have h1 := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L ![0, 0, 1]) ((hD p).fderiv.symm.trans hp)
  simp at h1

end MathlibExtTest.Analysis.Control.UnicycleControllability
