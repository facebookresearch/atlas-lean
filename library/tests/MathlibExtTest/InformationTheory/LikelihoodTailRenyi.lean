/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.LikelihoodTailRenyi

open InformationTheory Real Finset

-- Compare a biased bit to a fair reference at order two and the threshold e.
example := likelihood_tail_renyi (fun b : Bool => if b then (3 : ℝ) / 4 else 1 / 4)
  (fun _ => (1 : ℝ) / 2) (by intro b; cases b <;> norm_num) (by norm_num)
  (by norm_num) (by norm_num) 1 (exp 1) (by norm_num) (exp_pos 1) (by simp)
