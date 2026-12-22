/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Integral.YoungConvolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory
open scoped Convolution

-- Young's inequality on `ℝ` with `p = q = 4/3` and `r = 2`.
example {f g : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) (ENNReal.ofReal 2) volume ≤
      eLpNorm f (ENNReal.ofReal (4 / 3)) volume * eLpNorm g (ENNReal.ofReal (4 / 3)) volume :=
  YoungConvolution.eLpNorm_convolution_le hf hg (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

-- The case `q = 1`, `p = r`: convolution with an integrable function is bounded on `Lᵖ` in `ℝ³`.
example {f g : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) (ENNReal.ofReal p) volume ≤
      eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal 1) volume :=
  YoungConvolution.eLpNorm_convolution_le hf hg hp le_rfl hp (by ring)

-- The nonnegative version, with `p = q = r = 1`.
example {F H : ℝ → ENNReal} (hF : AEMeasurable F volume) (hH : AEMeasurable H volume) :
    (∫⁻ x, (∫⁻ y, F y * H (x - y)) ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤
      (∫⁻ y, F y ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) * (∫⁻ y, H y ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) :=
  by simpa only [lconvolution_def, sub_eq_neg_add] using
      YoungConvolution.lintegral_convolution_rpow_le hF hH le_rfl le_rfl le_rfl (by norm_num)
