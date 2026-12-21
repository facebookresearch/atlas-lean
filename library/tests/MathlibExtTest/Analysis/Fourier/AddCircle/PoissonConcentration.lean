/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.AddCircle.PoissonConcentration

/-! # Checks for radial concentration away from the peak -/

open Complex MeasureTheory Filter Set
open scoped Topology

-- The antipodal point is allowed at the exact cutoff distance two, even at radius zero.
example : ‖poissonKernel 0 0 ((-1 : Circle) : ℂ)‖ ≤ 1 := by
  have hz : (2 : ℝ) ≤ ‖((-1 : Circle) : ℂ) - 1‖ := by norm_num
  simpa using Circle.norm_poissonKernel_radial_le (r := 0) (by norm_num : (0 : ℝ) < 2)
    le_rfl zero_lt_one (by norm_num) (-1) hz

-- The uniform statement specializes to pointwise decay at the antipode.
example : Tendsto (fun r : ℝ ↦ poissonKernel 0 (r : ℂ) ((-1 : Circle) : ℂ)) (𝓝[<] 1) (𝓝 0) := by
  apply (Circle.tendstoUniformlyOn_poissonKernel_radial_off_one (δ := 1) zero_lt_one).tendsto_at
  change (1 : ℝ) ≤ ‖((-1 : Circle) : ℂ) - 1‖
  norm_num

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

-- The integrated conclusion recovers the normalized angular-measure case.
example : Tendsto (fun r : ℝ ↦ ∫ t in {t : AddCircle (1 : ℝ) | 1 ≤ ‖(t.toCircle : ℂ) - 1‖},
    poissonKernel 0 (r : ℂ) t.toCircle ∂AddCircle.haarAddCircle) (𝓝[<] 1) (𝓝 0) :=
  Circle.tendsto_setIntegral_poissonKernel_radial_off_one AddCircle.haarAddCircle zero_lt_one
