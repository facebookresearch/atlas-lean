/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.BidCreditRevenue
import Mathlib.Tactic

open MathlibExt.GameTheory.BidCreditRevenue

example : receipts (fun _ : Unit => 2) (fun _ => 3) 3 = 2 := by norm_num [receipts]
