/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TwoPointQuadraticBayes

open InformationTheory

-- Disjoint observation supports allow perfect estimation of the two real parameter values.
example : (∑ x : Bool, ((if x then (1:ℝ) else 0)*‖(if x then (0:ℝ) else 1)-0‖^2 +
    (if x then (0:ℝ) else 1)*‖(if x then (0:ℝ) else 1)-1‖^2))/2 = 0 := by norm_num

example := two_point_quadratic_bayes (0 : ℝ) 1 (fun x : Bool => if x then 1 else 0)
  (fun x : Bool => if x then 0 else 1) (by intro x; cases x <;> norm_num)
  (by intro x; cases x <;> norm_num) (by norm_num) (by norm_num)
