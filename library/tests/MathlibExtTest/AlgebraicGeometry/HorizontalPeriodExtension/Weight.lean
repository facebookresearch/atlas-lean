/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Weight

/-! # Continuous division of the square of a norm -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

local notation "π₁" => Function.Periodic.qParam 1

example (z : ℂ) : ContinuousAt (fun t => ‖t - z‖ ^ 2 / ‖π₁ t - π₁ z‖) z :=
  divide_square (g := fun t => t - z) (differentiableAt_id.sub_const z) (sub_self z)

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
