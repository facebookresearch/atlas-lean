/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.OperatorNormParallelogram
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Mul

open ContinuousLinearMap Module

-- The obstruction is not confined to square matrices or to the real field.
example : ¬ Nonempty (InnerProductSpace ℂ
    (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 3))) :=
  not_innerProductSpace_opNorm (by rw [finrank_euclideanSpace_fin]) (by simp)

private theorem compatible_of_isometry {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e : X ≃ₗᵢ[ℝ] H) :
    Nonempty (InnerProductSpace ℝ X) := by
  refine ⟨InnerProductSpace.ofNorm (𝕜 := ℝ) ?_⟩
  intro x y
  simpa only [← map_add, ← map_sub, e.norm_map] using parallelogram_law_with_norm_mul ℝ (e x) (e y)

-- Each dimension bound matters: a map from a real line is determined isometrically by its
-- value at 1; for maps to a real line, Riesz representation identifies the dual with the plane.
private abbrev Plane := EuclideanSpace ℝ (Fin 2)

example : Nonempty (InnerProductSpace ℝ (ℝ →L[ℝ] Plane)) :=
  compatible_of_isometry (toSpanSingletonLIE ℝ Plane).symm

example : Nonempty (InnerProductSpace ℝ (Plane →L[ℝ] ℝ)) :=
  compatible_of_isometry (InnerProductSpace.toDual ℝ Plane).symm
