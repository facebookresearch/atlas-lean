/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.PowerGrowthBadSet

open MeasureTheory Set
open scoped ENNReal

example (h : ℝ → ℝ) {p x₀ : ℝ} (hp : 1 < p)
    (hpos : 0 < h x₀)
    (hmono : MonotoneOn h (Ici x₀)) :
    volume (Real.powerGrowthBadSet h p x₀) < ∞ :=
  Real.volume_powerGrowthBadSet_lt_top h hp hpos hmono
