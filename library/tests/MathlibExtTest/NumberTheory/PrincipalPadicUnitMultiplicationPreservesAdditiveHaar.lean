/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrincipalPadicUnitMultiplicationPreservesAdditiveHaar

open MetaMathlibExt MeasureTheory

example (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure] (u : ℚ_[p]) (hu : ‖u - 1‖ < 1) :
    μ ((fun x : ℚ_[p] ↦ u * x) '' {x : ℚ_[p] | ‖x - 1‖ < 1}) = μ {x : ℚ_[p] | ‖x - 1‖ < 1} :=
  (principal_padic_unit_multiplication_preserves_additive_haar p μ u hu).2 _
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).measurableSet
    (fun _ h ↦ h)
