/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.AcceptedStakeRaise
import Mathlib.Tactic

open MathlibExt.GameTheory.AcceptedStakeRaise

example : last (-1 / 4) = -1 / 4 ∧ last (3 / 8)=3 / 4 := by norm_num [last]
