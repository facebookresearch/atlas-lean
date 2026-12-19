/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.PearsonStatisticSeparation

open InformationTheory

-- Against a fair reference, a point mass has a nonconstant optimal likelihood ratio.
example := pearson_statistic_separation (fun x : Bool => if x then 1 else 0)
  (fun _ : Bool => (1:ℝ)/2) (by intro x; cases x <;> norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)
