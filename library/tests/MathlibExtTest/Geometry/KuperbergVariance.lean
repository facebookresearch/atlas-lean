/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.KuperbergVariance

open MathlibExt.Geometry.KuperbergInnerProductVarianceAIMConvexGeometryProblem13Wanted

-- The zero-mass convention does not produce a counterexample.
example (n : ℕ) : innerProductVariance (∅ : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  simp [innerProductVariance]

-- A singular image can have zero volume. The formula then returns zero without asserting
-- the existence of a uniform probability law obtained by normalising volume.
example {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (h : MeasureTheory.volume.real K = 0) :
    innerProductVariance K = 0 := by
  simp [innerProductVariance, h]

-- Recover the strict inequality for a symmetric full-dimensional body.
example : ∃ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))), ConvexCovering.IsConvexBody K ∧
    (∀ x ∈ K, -x ∈ K) ∧
    innerProductVariance (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) <
      innerProductVariance K := by
  by_contra h
  apply innerProductVarianceMaximalForEllipsoids_refuted
  intro n K hK hs
  exact le_of_not_gt fun hlt ↦ h ⟨n, K, hK, hs, hlt⟩
