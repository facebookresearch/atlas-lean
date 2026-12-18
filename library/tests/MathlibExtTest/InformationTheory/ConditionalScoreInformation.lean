/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ConditionalScoreInformation

open InformationTheory Finset Real

-- An input-only score has differing row normalizers even though the channel ignores the input.
example := conditional_score_information (fun _ : Bool => (1:ℝ)/2)
  (fun (_ : Bool) (_ : Bool) => (1:ℝ)/2) (fun x _ => if x then 1 else 0)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
