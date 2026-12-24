/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.SecessionProofClubRemainder
import Mathlib.Tactic

open MathlibExt.GameTheory.SecessionProofClubRemainder

example : charge 3 3=charge 3 4 ∧ charge 3 1>charge 3 3 := by norm_num [charge]
