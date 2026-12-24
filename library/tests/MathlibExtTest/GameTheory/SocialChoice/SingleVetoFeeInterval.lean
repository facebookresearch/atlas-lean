/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.SingleVetoFeeInterval
import Mathlib.Tactic

open MathlibExt.GameTheory.SingleVetoFeeInterval

example : pay (fun _ : Bool => (2 : ℝ)) (fun _ => 3) (fun _ => 1) 1 false true false 1=4 := by
  norm_num [pay]
