/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TwoUseDirectedProjection

open InformationTheory

-- The second encoder adapts to the first output; its two rows are not identical.
example := two_use_directed_projection (fun _ : Bool => (1:ℝ)/2) (fun _ _ : Bool => (1:ℝ)/2)
  (fun _ y u => if y=u then 3/4 else 1/4) (fun _ _ _ _ => (1:ℝ)/2)
  (by norm_num) (by norm_num) (by intros; split <;> norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by intro x y; cases y <;> norm_num) (by norm_num)
