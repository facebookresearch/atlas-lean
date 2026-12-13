/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CombinatorialGames.DiagonalRedemptionMask
import Mathlib.Tactic

open MathlibExt.GameTheory.DiagonalRedemptionMask

example : starts (fun _ => true) true 5=false := by decide
