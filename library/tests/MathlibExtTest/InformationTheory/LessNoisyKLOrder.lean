/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.LessNoisyKLOrder

open InformationTheory

-- Comparison with a binary-output channel and a channel having only one possible output.
example := less_noisy_kl_order (X := Bool) (Y := Unit) (Z := Bool) (fun _ _ => 1)
  (fun x z => if x=z then 2/3 else 1/3) (by norm_num) (by intros; split <;> norm_num)
  (by simp) (by intro x; cases x <;> norm_num)
