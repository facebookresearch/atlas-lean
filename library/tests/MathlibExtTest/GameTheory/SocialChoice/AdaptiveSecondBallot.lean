/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.AdaptiveSecondBallot
import Mathlib.Tactic

open MathlibExt.GameTheory.AdaptiveSecondBallot

example : hearings 0 (1 / 2) (1 / 2) 0 true false=2 := by norm_num [hearings]
