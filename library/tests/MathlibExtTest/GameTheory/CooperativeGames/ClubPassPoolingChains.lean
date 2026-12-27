/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.ClubPassPoolingChains
import Mathlib.Tactic

open MathlibExt.GameTheory.ClubPassPoolingChains

example : served 2 0 2 1=1 ∧ served 1 2 2 1=2 := by decide
