/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Asymptotics.BoundedDeviationRatio
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Tests for ratio limits from a bounded deviation: `(3x + sin x) / x → 3` as `x → ∞`, and the
same limit along the natural numbers. -/

open Filter Topology MathlibExt.Asymptotics

namespace MathlibExtTest.Analysis.Asymptotics.BoundedDeviationRatio

-- `|3x + sin x - 3x| = |sin x| ≤ 1`, so `(3x + sin x) / x → 3`.
example : Tendsto (fun x : ℝ => (3 * x + Real.sin x) / x) atTop (𝓝 3) :=
  tendsto_div_of_abs_sub_mul_le (C := 1) (tendsto_abs_atTop_atTop.comp tendsto_id)
    (Eventually.of_forall fun x => by simpa using Real.abs_sin_le_one x)

-- Along the natural numbers, with `g n = n`.
example : Tendsto (fun n : ℕ => (3 * n + Real.sin n) / n) atTop (𝓝 3) :=
  tendsto_div_of_abs_sub_mul_le (C := 1)
    (tendsto_abs_atTop_atTop.comp tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun n => by simpa using Real.abs_sin_le_one n)

end MathlibExtTest.Analysis.Asymptotics.BoundedDeviationRatio
