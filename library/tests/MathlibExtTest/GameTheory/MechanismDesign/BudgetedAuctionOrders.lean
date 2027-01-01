/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.BudgetedAuctionOrders
import Mathlib.Tactic

open MathlibExt.GameTheory.BudgetedAuctionOrders

example : picks (fun i : Bool => if i then 4 else 3) [false, true] 5={false} := by norm_num [picks]
