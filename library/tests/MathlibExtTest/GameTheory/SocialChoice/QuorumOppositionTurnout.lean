/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.QuorumOppositionTurnout
import Mathlib.Tactic

open MathlibExt.GameTheory.QuorumOppositionTurnout

example : ¬Pass 4 7 2 ∧ Pass 4 7 3 ∧ ¬Pass 4 7 4 := by norm_num [Pass]
