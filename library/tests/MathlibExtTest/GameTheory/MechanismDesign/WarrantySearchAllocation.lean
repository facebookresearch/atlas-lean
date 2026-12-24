/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.WarrantySearchAllocation
import Mathlib.Tactic

open MathlibExt.GameTheory.WarrantySearchAllocation

example : miss (I := Bool) (1 / 2) (1 / 4) 2 (fun b => if b then 1 else 2)
    (fun b => if b then 3 / 4 else 1 / 4)=7 / 16 := by norm_num [miss, Fintype.sum_bool]
