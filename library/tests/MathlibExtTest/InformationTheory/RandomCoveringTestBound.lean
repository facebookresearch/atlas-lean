/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.RandomCoveringTestBound

open InformationTheory

-- With an empty codebook the left side is one, even for the full test set.
example := (random_covering_test_bound (fun _ : Bool => (1:ℝ)/2)
  (fun x y : Bool => if x=y then 1 else 0) (by norm_num) (by norm_num)
  (by intros; split <;> norm_num) (by simp) 0).2 (fun _ _ => True) 1 (by norm_num)
