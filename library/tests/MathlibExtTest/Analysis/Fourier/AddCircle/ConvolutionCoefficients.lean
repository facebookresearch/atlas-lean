/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.AddCircle.ConvolutionCoefficients

/-! # Checks for convolution on the normalized circle -/

open AddCircle ContinuousLinearMap MeasureTheory
open scoped Convolution

local notation "S" => AddCircle (1 : ℝ)
local notation "m" => (haarAddCircle (T := (1 : ℝ)))
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

-- A zero input forces the convolution's L¹ norm to vanish, even for a merely integrable partner.
example {g : S → ℂ} (hg : Integrable g m) : lpNorm ((0 : S → ℂ) ⋆[mul ℂ ℂ, m] g) 1 m = 0 := by
  apply le_antisymm _ lpNorm_nonneg
  simpa only [lpNorm_zero, zero_mul] using
    (integrable_convolution_circle_bound (integrable_zero S ℂ m) hg).2.2

-- Negative-frequency modulation of the convolution of two constants.
example (x : S) : AddCircle.fourier (-1) x * ((1 : S → ℂ) ⋆[mul ℂ ℂ, m] 1) x =
    ((fun y : S ↦ AddCircle.fourier (-1) y) ⋆[mul ℂ ℂ, m]
      fun y : S ↦ AddCircle.fourier (-1) y) x := by
  simpa only [Pi.one_apply, mul_one] using
    congrFun (fourier_mul_convolution (1 : S → ℂ) 1 (-1)) x

-- At zero frequency, the convolution of two nonzero constants has their product as coefficient.
example : AddCircle.fourierCoeff
    ((fun _ : S ↦ (2 : ℂ)) ⋆[mul ℂ ℂ, m] (fun _ ↦ (3 : ℂ))) 0 = 6 := by
  rw [fourierCoeff_convolution (integrable_const _) (integrable_const _)]
  simp [AddCircle.fourierCoeff_const]; norm_num
