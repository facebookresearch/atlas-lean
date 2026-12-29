/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.SplitBallotRetention
import Mathlib.Tactic

open MathlibExt.GameTheory.SplitBallotRetention

example : readings (1 / 3) (1 / 3) (2 / 3)=((1 / 5 : ℝ), 9 / 5) := by norm_num [readings]
