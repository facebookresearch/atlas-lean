/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeRamifiedIdealClassesOnTheAffineCurveYSquaredEqualsXCubedMinusOne

open MetaMathlibExt WeierstrassCurve.Affine Polynomial

example : let W : WeierstrassCurve.Affine ℂ := ⟨0,0,0,0,-1⟩
    IsIntegralClosure W.CoordinateRing ℂ[X] W.FunctionField :=
  three_ramified_ideal_classes_on_the_affine_curve_y_squared_equals_x_cubed_minus_one.2.1
