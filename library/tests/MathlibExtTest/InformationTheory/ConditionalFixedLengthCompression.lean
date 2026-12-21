/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ConditionalFixedLengthCompression

open InformationTheory

-- Perfect side information and a zero-bit message are legitimate choices.
example := conditional_fixed_length_compression (X := Bool) (Y := Bool) (fun _ => 1/2)
  (fun y x => if x = y then 1 else 0) (by norm_num) (by norm_num) (by intros; split <;> norm_num)
  (by simp) 0
