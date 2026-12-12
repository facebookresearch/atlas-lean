/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReverseMinkowski.GaussianWeight
import MathlibExt.Probability.GaussianConvexDilation

open MathlibExt.GeometryOfNumbers MathlibExt.GaussianMeasure Real
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

-- The L¹-Poincaré inequality with constant `1/2` for the density `exp (-π ‖x‖²)`.
example {f : E → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) :
    ∫ x, |f x - ∫ y, f y * rexp (-π * ‖y‖ ^ 2)| * rexp (-π * ‖x‖ ^ 2) ≤
      (1 / 2) * ∫ x, ‖fderiv ℝ f x‖ * rexp (-π * ‖x‖ ^ 2) :=
  integral_abs_sub_integral_le hf

-- Dilating a convex body that contains a ball shrinks its Gaussian deficit exponentially.
example (K : Set E) (hK : Convex ℝ K) (hKc : IsClosed K) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall 0 r ⊆ K) {t τ : ℝ} (ht : 0 < t) (hτ : 0 ≤ τ)
    (h : 2 / 3 ≤ gaussMass (1 / t) K) :
    1 - Real.exp (-(2 * r * τ)) / 3 ≤ gaussMass (1 / (t + τ)) K :=
  gaussMass_dilate_ge K hK hKc hr hball ht hτ h

-- The whole space has Gaussian measure one.
example {s : ℝ} (hs : 0 < s) : gaussMass s (Set.univ : Set E) = 1 :=
  gaussMass_univ hs
