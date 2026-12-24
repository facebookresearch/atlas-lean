/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CombinatorialGames.ChargedTakeawayTransient
import Mathlib.Tactic

open MathlibExt.GameTheory.ChargedTakeawayTransient

example : margin 5 2=0 ∧ margin 5 6=0 ∧ margin 5 10=(-1) := by decide
