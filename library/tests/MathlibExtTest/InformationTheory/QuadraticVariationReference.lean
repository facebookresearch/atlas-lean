/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.QuadraticVariationReference

open InformationTheory Real Finset

-- Disjoint point masses force TV = 1 and minimum quadratic energy four.
example := (quadratic_variation_reference
  (fun x : Bool => if x then (1 : ℝ) else 0) (fun x => if x then (0 : ℝ) else 1)
  (by intro x; cases x <;> norm_num) (by intro x; cases x <;> norm_num)
  (by norm_num) (by norm_num)).2.1
