/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.HiddenSelectorInformation

open InformationTheory Real Filter

-- A shared fair selector can hide the distinction between an identity and a flipped bit.
example := (hidden_selector_information (X := fun _ => Bool) (Y := fun _ => Bool)
  (fun _ _ => (1 : ℝ) / 2) (fun _ x y => if x = y then 1 else 0)
  (fun _ x y => if x = y then 0 else 1) (by norm_num) (by norm_num)
  (by intro _ _ _; split <;> norm_num) (by intro _ x; cases x <;> norm_num)
  (by intro _ _ _; split <;> norm_num) (by intro _ x; cases x <;> norm_num)).1 1
