/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.PeakPoolingBlindness
import Mathlib.Tactic

open MathlibExt.GameTheory.PeakPoolingBlindness

example : bill 8 2 true 4=10 ∧ bill 8 7 true 4=8 := by norm_num [bill]
