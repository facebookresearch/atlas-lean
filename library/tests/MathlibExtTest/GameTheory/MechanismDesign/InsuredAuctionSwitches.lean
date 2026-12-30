/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.InsuredAuctionSwitches
import Mathlib.Tactic

open MathlibExt.GameTheory.InsuredAuctionSwitches

example : quote 1 (fun _ => 0) (fun _ => 2) 1=3 := by norm_num [quote]
