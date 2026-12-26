/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.AddCircle.PoissonKernel

/-! # Boundary and sign checks for the disk Poisson kernel -/

open AddCircle Complex MeasureTheory
open scoped Topology

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

-- At radius zero the zero mode survives, including at the boundary point 1.
example : HasSum (fun n : ℤ ↦ (0 : ℂ) ^ n.natAbs) 1 := by
  simpa [poissonKernel_def] using hasSum_poissonKernel_circle (r := 0) le_rfl zero_lt_one 1

-- A negative frequency has the same radial damping as the positive frequency of that magnitude.
example : AddCircle.fourierCoeff (fun x : AddCircle (1 : ℝ) ↦
    (poissonKernel 0 (((1 / 2 : ℝ) : ℂ) * toCircle x) 1 : ℂ)) (-2) = 1 / 4 := by
  rw [fourierCoeff_poissonKernel_circle (by norm_num) (by norm_num)]
  norm_num

-- Even at zero damping radius, the resulting Fourier mean is continuous on the entire circle.
example (f : Lp ℂ 1 (haarAddCircle (T := (1 : ℝ)))) :
    Continuous (fun x : AddCircle (1 : ℝ) ↦
      ∑' n : ℤ, (0 : ℂ) ^ n.natAbs * AddCircle.fourierCoeff f n * AddCircle.fourier n x) :=
  (uniformly_convergent_abel_fourier (r := 0) le_rfl zero_lt_one f).2.2
