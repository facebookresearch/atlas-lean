/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.MetricSpace.SemiMetricRpow
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for powers of the Euclidean distance

The three parts of `SemiMetric.norm_sub_rpow` on the Euclidean space `ℝ^D` with `D ≥ 1`, the
setting of the page; the semi-metric `‖x - y‖ ^ α` vanishes on the diagonal and is symmetric; for
`α = 1/2` on `ℝ` the triangle inequality holds at `0, 1, 2`; for `α = 2` on `ℝ` it fails at
`0, 1, 2`, where `1 + 1 < 4`.
-/

namespace SemiMetricRpowTests

open SemiMetric

/-- On `ℝ^D` with `D ≥ 1` and for `α > 0`, the three parts of the theorem: `‖x - y‖ ^ α` is a
semi-metric, it satisfies the triangle inequality for `α ≤ 1`, and it fails it for `α > 1`. -/
example (D : ℕ) [NeZero D] {α : ℝ} (hα : 0 < α) :
    (∃ ℓ : SemiMetric (EuclideanSpace ℝ (Fin D)), ⇑ℓ = fun x y ↦ ‖x - y‖ ^ α) ∧
    (α ≤ 1 → ∀ x y z : EuclideanSpace ℝ (Fin D),
      ‖x - z‖ ^ α ≤ ‖x - y‖ ^ α + ‖y - z‖ ^ α) ∧
    (1 < α → ∃ x y z : EuclideanSpace ℝ (Fin D),
      ‖x - y‖ ^ α + ‖y - z‖ ^ α < ‖x - z‖ ^ α) := by
  obtain ⟨h1, h2, h3⟩ := norm_sub_rpow (E := EuclideanSpace ℝ (Fin D)) hα
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) := by
    refine ⟨⟨0, EuclideanSpace.single 0 1, fun h ↦ ?_⟩⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin D) ↦ v 0) h
    simp at this
  exact ⟨h1, h2, fun hα1 ↦ h3 hα1 inferInstance⟩

/-- The semi-metric `‖x - y‖ ^ α` vanishes on the diagonal and is symmetric. -/
example {α : ℝ} (hα : 0 < α) (x y : EuclideanSpace ℝ (Fin 3)) :
    normSubRpow α hα x x = 0 ∧ normSubRpow α hα x y = normSubRpow α hα y x :=
  ⟨(normSubRpow α hα).apply_self x, (normSubRpow α hα).symm x y⟩

/-- For `α = 1/2` on `ℝ`, the triangle inequality holds at `0, 1, 2`: `√2 ≤ 1 + 1`. -/
example : ‖(0 : ℝ) - 2‖ ^ (1 / 2 : ℝ) ≤ ‖(0 : ℝ) - 1‖ ^ (1 / 2 : ℝ) + ‖(1 : ℝ) - 2‖ ^ (1 / 2 : ℝ) :=
  (norm_sub_rpow (E := ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).2.1 (by norm_num) 0 1 2

/-- For `α = 2` on `ℝ`, the triangle inequality fails at `0, 1, 2`: `1 + 1 < 4`. -/
example : ‖(0 : ℝ) - 1‖ ^ (2 : ℝ) + ‖(1 : ℝ) - 2‖ ^ (2 : ℝ) < ‖(0 : ℝ) - 2‖ ^ (2 : ℝ) := by
  norm_num

/-- For `α > 1` on `ℝ`, the theorem gives points violating the triangle inequality. -/
example : ∃ x y z : ℝ, ‖x - y‖ ^ (2 : ℝ) + ‖y - z‖ ^ (2 : ℝ) < ‖x - z‖ ^ (2 : ℝ) :=
  (norm_sub_rpow (E := ℝ) (by norm_num : (0 : ℝ) < 2)).2.2 (by norm_num) inferInstance

end SemiMetricRpowTests
