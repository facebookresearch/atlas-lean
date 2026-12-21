/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FutureMaximumRatioBand
import Mathlib.Tactic

open MeasureTheory InformationTheory

-- At noncoverage 13/32, achieving width at most 3/2 forces [X/2,2X].
example (l u : ℝ) (hl : l∈Set.Icc (0:ℝ) 1) (hu : 1≤u) (width : u-l≤3/2) :
    let F := fun z : ℝ => ∫ x in (0:ℝ)..1,(min 1 (z*x))^3
    F l+1-F u≤13/32 → l=1/2 ∧ u=2 := by
  intro F cover
  have h := (future_maximum_ratio_band (1/2) (by constructor <;> norm_num)).2.2.2 l hl u hu
    (by convert cover using 1; norm_num)
  norm_num at h; exact h.2.mp (le_antisymm h.1 width)
