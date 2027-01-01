/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.DiscardedOpponentJump
import Mathlib.Tactic

open MathlibExt.GameTheory.DiscardedOpponentJump

example : table 5 (-1) 1 0=7 := by norm_num [table]
