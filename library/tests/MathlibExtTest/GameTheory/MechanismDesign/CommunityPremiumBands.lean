/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CommunityPremiumBands
import Mathlib.Tactic

open MathlibExt.GameTheory.CommunityPremiumBands

example : Stable (fun _ : Unit => 2) (fun _ => 2) {()} 0 := by simp [Stable]
