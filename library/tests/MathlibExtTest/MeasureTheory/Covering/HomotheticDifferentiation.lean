/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Covering.HomotheticDifferentiation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory Filter Topology Set Metric
open scoped Pointwise

-- One-sided averages on `ℝ`: the shapes `x + r · (0, 1)` do not contain `x`.
example {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∀ᵐ x ∂volume, Tendsto (fun r : ℝ ↦ ⨍ y in x +ᵥ r • Ioo (0 : ℝ) 1, f y) (𝓝[>] 0)
      (𝓝 (f x)) :=
  HomotheticDifferentiation.ae_tendsto_setAverage_vadd_smul isOpen_Ioo
    (Metric.isBounded_Ioo 0 1) (nonempty_Ioo.mpr zero_lt_one) hf.locallyIntegrable

-- Averages over shrinking open balls in `ℝ³`.
example {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume, Tendsto (fun r : ℝ ↦ ⨍ y in x +ᵥ r • ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      f y) (𝓝[>] 0) (𝓝 (f x)) :=
  HomotheticDifferentiation.ae_tendsto_setAverage_vadd_smul isOpen_ball isBounded_ball
    (nonempty_ball.mpr one_pos) hf
