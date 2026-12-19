/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ReversePinskerMinimumMass

open InformationTheory Real

-- The optimizing point mass at a binary fair reference gives equality in the log bound.
example := reverse_pinsker_minimum_mass (fun x : Bool => if x then (1:ℝ) else 0)
  (fun _ => (1:ℝ)/2) (by intro x; split <;> norm_num) (by norm_num) (by norm_num)
  (by norm_num : (0:ℝ) < 1/2) (by simp)
