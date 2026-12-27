/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.TenderRecoverySignWindows
import Mathlib.Tactic

open MathlibExt.GameTheory.TenderRecoverySignWindows

example : recovery (2 / 5) (3 / 10)=0 := by norm_num [recovery]
