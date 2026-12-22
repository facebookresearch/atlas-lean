/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FractionalOutputSoftCovering

open InformationTheory Finset

-- Order three halves is strictly between the KL and Pearson endpoints.
example := fractional_output_soft_covering (fun _ : Bool => (1:ℝ)/2)
  (fun x y : Bool => if x=y then 3/4 else 1/4) (by norm_num) (by norm_num)
  (by intros; split <;> norm_num) (by intro x; cases x <;> norm_num) 2
  (t := 1/2) (by norm_num) (by norm_num)
