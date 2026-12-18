/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CombinatorialGames.PersonalVetoTakeaway
import Mathlib.Tactic

open MathlibExt.GameTheory.PersonalVetoTakeaway

example : wins 4 1 2 ∧ ¬wins 5 1 2 ∧ wins 5 2 1 := by
  rw [(outcomes 1 2).1 4, (outcomes 1 2).1 5, (outcomes 2 1).1 5]; decide
