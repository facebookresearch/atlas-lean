/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.StandardCropEvapotranspiration
import Mathlib.Tactic.NormNum

/-!
# Regression checks for standard crop evapotranspiration

A mid-season coefficient of `1.2` on a reference rate of `5` mm/day gives `6` mm/day.
-/

open scoped NNReal
open WantedExt.EarthScience

-- One crop on one field for one step; every standard-condition predicate holds trivially.
example :
    (standard_crop_evapotranspiration Unit Unit Unit () () () (fun _ _ => 5) (fun _ _ _ => 1.2)
      (fun _ _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True)
      (fun _ => True) (fun _ _ _ _ => True) trivial trivial trivial trivial trivial
      trivial).1 = 6 := by
  change (1.2 : ℝ≥0) * 5 = 6
  apply NNReal.eq
  push_cast
  norm_num
