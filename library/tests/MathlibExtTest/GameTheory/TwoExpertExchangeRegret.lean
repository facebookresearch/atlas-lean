/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TwoExpertExchangeRegret
import Mathlib.Tactic

open MathlibExt.GameTheory.TwoExpertExchangeRegret

example : regret (fun _ : Bool => 0) (fun i => if i then 4 else -3) {false} = -3 := by
  norm_num [regret]
