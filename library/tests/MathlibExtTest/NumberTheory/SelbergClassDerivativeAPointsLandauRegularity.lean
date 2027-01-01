/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauRegularity

open MetaMathlibExt

-- The disk may contain the possible pole, including its center.
example (F : SelbergClassFunction) (k : ℕ) (hk : 1 ≤ k) {a : ℂ} (ha : a ≠ 0) (R : ℝ) :
    {z ∈ Metric.closedBall (1 : ℂ) R | iteratedDeriv k F.toFun z = a}.Finite := by
  obtain ⟨E, -, hE⟩ := F.exists_no_aPoint_right k hk a (.inl ha)
  exact F.finite_aPoints_of_isCompact k a hE (isCompact_closedBall _ _)
