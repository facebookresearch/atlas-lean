/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.PooledImbalancePartner
import Mathlib.Tactic

open MathlibExt.GameTheory.PooledImbalancePartner

example : bill 2 1 (-1) 0 0=0 ∧ bill 2 1 5 2 2=8 := by norm_num [bill]
