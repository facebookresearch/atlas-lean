/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Vertical

/-! # Euclidean norm of Hodge unit vectors on the unit strip at heights at least one -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

example : ∃ (K : ℝ) (n : ℕ), ∀ z : ℂ, z.re ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ z.im →
    ∀ x : E, metricForm H z x x = 1 → ‖x‖ ^ 2 ≤ K * z.im ^ n := by
  obtain ⟨K, n, _, h⟩ := metric_strip H
  refine ⟨K, n, fun z hz hy x hx => ?_⟩
  simpa only [hx, Complex.one_re, mul_one] using h z hz hy x

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
