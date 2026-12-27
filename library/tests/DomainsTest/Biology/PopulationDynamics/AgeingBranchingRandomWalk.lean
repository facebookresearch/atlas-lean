/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.AgeingBranchingRandomWalk

/-!
# Checks for the discounted mean kernel

A directional two-site rate, an age cutoff and a divergent discounted integral.
-/

noncomputable section

open AgeingBranchingRandomWalk MeasureTheory Set
open scoped ENNReal NNReal

private def twoSites (x y : Bool) : ℝ≥0 := if x && !y then 4 else 0

example : discountedMeanKernel (fun i j _ => twoSites i j) true false = 4 := by
  rw [discountedMeanKernel_const]
  simp [twoSites]

example : discountedMeanKernel (fun i j _ => 2 * twoSites i j) true false = 8 := by
  rw [discountedMeanKernel_scale 2 (fun i j _ => twoSites i j), discountedMeanKernel_const]
  norm_num [twoSites]

example : discountedMeanKernel (fun i j _ => twoSites i j) false true = 0 := by
  rw [discountedMeanKernel_const]
  simp [twoSites]

example : discountedMeanKernel (fun i j t => if t ≤ 1 then twoSites i j else 0) true false ≤
    discountedMeanKernel (fun i j _ => twoSites i j) true false := by
  apply discountedMeanKernel_mono
  exact ae_of_all _ fun t => by split <;> simp

private def growingRate (_ _ : Unit) (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

-- Local integrability alone does not imply a finite discounted entry.
private theorem growingRate_infinite : discountedMeanKernel growingRate () () = ∞ := by
  have he (t : ℝ) : (growingRate () () t : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-t)) = 1 := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (growingRate () () t).coe_nonneg]
    change ENNReal.ofReal (Real.exp t * Real.exp (-t)) = 1
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
  simp only [discountedMeanKernel, he, setLIntegral_const, Real.volume_Ioi, one_mul]

example : discountedMeanKernel (fun i j t => 0 * growingRate i j t) () () = 0 := by
  rw [discountedMeanKernel_scale, growingRate_infinite, ENNReal.coe_zero, zero_mul]
