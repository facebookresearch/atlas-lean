/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ZeroSumGames.PairSearchRingFiber
import Mathlib.Tactic

open MathlibExt.GameTheory.PairSearchRingFiber

example : earned (fun _ => 1 / 3) (fun _ => 1 / 3) 2=1 := by norm_num [earned]
