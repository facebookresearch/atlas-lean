/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.InnerProductSpace.PlanarShearNorm

open Matrix Real PlanarShearNorm

local notation "P" => EuclideanSpace ℝ (Fin 2)
local notation "M" => Matrix (Fin 2) (Fin 2) ℝ

-- Negating the shear does not change its Euclidean operator norm.
example : ‖(!![1, -1; 0, 1] : M).toEuclideanLin.toContinuousLinearMap‖ = (sqrt 5 + 1) / 2 := by
  rw [opNorm_shear]; norm_num

-- At zero shear every direction, not just a chosen singular vector, realizes equality.
example (v : P) : let A := (!![1, (0 : ℝ); 0, 1] : M).toEuclideanLin.toContinuousLinearMap
    ‖A v‖ = ‖A‖ * ‖v‖ := (norm_eq_iff 0 v).mpr (Or.inl rfl)

-- Conversely the first coordinate axis cannot maximize the nonzero unit shear.
example : let A := (!![1, (1 : ℝ); 0, 1] : M).toEuclideanLin.toContinuousLinearMap
    let e : P := WithLp.toLp 2 ![1, 0]
    ‖A e‖ ≠ ‖A‖ * ‖e‖ := by
  dsimp only
  intro h
  have H := (norm_eq_iff 1 (WithLp.toLp 2 ![1, 0])).mp h
  norm_num at H
  linarith [sqrt_nonneg 5]

-- The nilpotent fourth matrix is nonzero and has norm one.
example : ‖(!![0, 1; 0, 0] : M).toEuclideanLin.toContinuousLinearMap‖ = 1 :=
  four_planar_norms.2.2.2
