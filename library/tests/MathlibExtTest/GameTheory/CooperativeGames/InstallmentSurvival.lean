/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.InstallmentSurvival
import Mathlib.Tactic

open MathlibExt.GameTheory.InstallmentSurvival

example : left (fun _ => (1 / 2 : ℝ)) 2 3=1 / 2 := by simp [left]
