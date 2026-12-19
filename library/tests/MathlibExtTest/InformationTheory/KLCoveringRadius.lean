/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.KLCoveringRadius

open InformationTheory

-- Each member of this two-point family has a zero; no common positive lower bound is required.
example := kl_covering_radius (fun a y : Bool => if a = y then 1 else 0)
  (by intros; split <;> norm_num) (by simp)
