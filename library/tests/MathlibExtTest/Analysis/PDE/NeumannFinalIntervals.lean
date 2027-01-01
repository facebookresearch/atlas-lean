/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannFinalIntervals

/-!
# Bounds on the unit interval

The later integral estimate is sharp for a constant field at zero.
Test the final interval argument at a constant larger than one.
-/

open MeasureTheory Set
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

example : ‖later (volume.restrict (Ioo 0 1)) (fun _ => (1 : ℝ)) 0‖ ^ 2 =
    (volume.restrict (Ioo (0 : ℝ) 1)).real univ *
      later (volume.restrict (Ioo 0 1)) (fun _ => ‖(1 : ℝ)‖ ^ 2) 0 := by
  norm_num [later, Measure.restrict_restrict measurableSet_Ioi,
    measureReal_restrict_apply, inter_eq_self_of_subset_right Ioo_subset_Ioi_self,
    Real.volume_real_Ioo]

example {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) (hp : ∀ t, 0 ≤ f t)
    (h : ∀ a, later (volume.restrict (Ioo 0 1)) f a ≤
      2 * later (volume.restrict (Ioo 0 1)) (later (volume.restrict (Ioo 0 1)) f) a) :
    (∫ t in Ioo 0 1, f t) = 0 :=
  integral_eq_zero_of_later_le hf hp (by norm_num : (0 : ℝ) ≤ 2) h
