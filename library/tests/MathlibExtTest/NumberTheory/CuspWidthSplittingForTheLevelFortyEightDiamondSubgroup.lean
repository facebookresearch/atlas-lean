/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CuspWidthSplittingForTheLevelFortyEightDiamondSubgroup

import Mathlib

open MetaMathlibExt

example :
    (((List.range 48).flatMap fun c ↦ (List.range 48).map fun d ↦ (c, d)).filter
      (fun x ↦ (x.1.gcd x.2).gcd 48 == 1)).length = 1536 :=
  cusp_width_splitting_for_the_level_forty_eight_diamond_subgroup.1
