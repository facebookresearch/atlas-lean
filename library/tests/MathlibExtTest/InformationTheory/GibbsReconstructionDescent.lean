/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GibbsReconstructionDescent

open InformationTheory Finset

-- A noiseless binary starting channel is allowed to have zero row entries.
example := gibbs_reconstruction_descent (fun _ : Bool => (1:ℝ)/2)
  (fun x y : Bool => if x = y then 1 else 0) (fun x y => if x = y then 0 else 1)
  (by norm_num) (by norm_num) (by intros; split <;> norm_num) (by simp)
  (by intro y; cases y <;> norm_num)
