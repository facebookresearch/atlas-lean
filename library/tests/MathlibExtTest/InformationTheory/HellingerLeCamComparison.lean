/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.HellingerLeCamComparison

open InformationTheory

-- Opposite point masses attain the lower endpoint despite differing on every letter.
example : (∑ i : Bool, ((if i then (1:ℝ) else 0)-(if i then 0 else 1))^2 /
    (2*((if i then 1 else 0)+(if i then 0 else 1)))) =
    (∑ i : Bool, (Real.sqrt (if i then 1 else 0)-Real.sqrt (if i then 0 else 1))^2)/2 := by
  apply (hellinger_lecam_comparison (fun i : Bool => if i then 1 else 0)
    (fun i => if i then 0 else 1) (by intro i; cases i <;> norm_num)
    (by intro i; cases i <;> norm_num)).2.2.1.mpr
  intro i; cases i <;> simp
