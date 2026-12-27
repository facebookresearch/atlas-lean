/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleClearingDesk
import Mathlib.Tactic

open MathlibExt.GameTheory.SingleClearingDesk

example : bill (I := Bool) (fun _ => 1 / 2) (fun x => if x then 1 else 0)
    (fun x => if x then 0 else 1) (fun _ => 0)=3 / 2 := by norm_num [bill, Fintype.sum_bool]
