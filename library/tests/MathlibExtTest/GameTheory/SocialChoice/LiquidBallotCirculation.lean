/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.LiquidBallotCirculation
import Mathlib.Tactic

open MathlibExt.GameTheory.LiquidBallotCirculation

example : Fits 2 (fun _ => 1) (fun _ => 1) (fun _ => 1 / 2) (fun _ => 1) := by norm_num [Fits]
