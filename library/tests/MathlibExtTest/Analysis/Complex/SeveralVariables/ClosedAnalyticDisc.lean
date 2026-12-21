/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.ClosedAnalyticDisc
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-! Tests for `MathlibExt.SeveralComplexVariables.IsClosedAnalyticDisc` and
`MathlibExt.SeveralComplexVariables.DiscCompactnessCondition`.

* The diagonal map `ζ ↦ (ζ, …, ζ)` is a closed analytic disc in `ℂⁿ⁺¹`.
* A constant map is not a closed analytic disc.
* The identity of `ℂ`, as a map to `ℂ¹`, is not a closed analytic disc in the ball of radius `1/2`,
  since it maps the closed unit disc outside that ball.
* The empty set satisfies the disc compactness condition: there is no disc in it. -/

open Set Metric MathlibExt.SeveralComplexVariables
open MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDerivWanted (unitDisk)

namespace MathlibExtTest.Analysis.Complex.SeveralVariables.ClosedAnalyticDisc

-- The diagonal disc in `ℂⁿ⁺¹`.
example (n : ℕ) : IsClosedAnalyticDisc (n := n + 1) univ (fun ζ _ => ζ) := by
  refine ⟨(continuous_pi fun _ => continuous_id).continuousOn, mapsTo_univ _ _,
    (differentiable_pi.2 fun _ => differentiable_id).differentiableOn, 0, ?_, 1 / 2, ?_, ?_⟩
  · simp [unitDisk]
  · simp [unitDisk]; norm_num
  · intro h
    have := congrFun h 0
    norm_num at this

-- A constant map is not a closed analytic disc.
example (n : ℕ) (U : Set (Fin n → ℂ)) (c : Fin n → ℂ) :
    ¬ IsClosedAnalyticDisc U (fun _ => c) := by
  rintro ⟨-, -, -, z, -, w, -, h⟩
  exact h rfl

-- A map leaving `U` is not a closed analytic disc in `U`.
example : ¬ IsClosedAnalyticDisc (n := 1) (ball 0 (1 / 2)) (fun ζ _ => ζ) := by
  rintro ⟨-, hU, -⟩
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have := hU h1
  rw [mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num)] at this
  have := this 0
  norm_num at this

-- The empty set satisfies the disc compactness condition.
example (n : ℕ) : DiscCompactnessCondition (n := n) ∅ := by
  intro F hF _
  have hF0 : F = ∅ := by
    ext φ
    simp only [mem_empty_iff_false, iff_false]
    intro hφ
    exact (hF φ hφ).2.1 (mem_closedBall_self zero_le_one)
  subst hF0
  simp [HasCompactClosureIn]

end MathlibExtTest.Analysis.Complex.SeveralVariables.ClosedAnalyticDisc
