/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.FailedPledgeEntry
import Mathlib.Tactic

open MathlibExt.GameTheory.FailedPledgeEntry

example : take 5 3 8 6 1=1 := by norm_num [take]
