/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.LowestUniqueEntryTailLaw
import Mathlib.Tactic

open MathlibExt.GameTheory.LowestUniqueEntryTailLaw

example : win (fun _ _ => 1 / 9) 0=4 / 9 := by norm_num [win, Fin.sum_univ_succ]
