/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CombinatorialGames.GroupedRedemptionHeaps
import Mathlib.Tactic

open MathlibExt.GameTheory.GroupedRedemptionHeaps

example : loses (fun _ => 7) 6=true := by decide
