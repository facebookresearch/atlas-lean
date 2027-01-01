/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.MatchDisclosureBlocs
import Mathlib.Tactic

open MathlibExt.GameTheory.MatchDisclosureBlocs

example : figures 3 12=figures 12 3 := by norm_num [figures]
