/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.NansonZeroSurvival
import Mathlib.Tactic

open MathlibExt.GameTheory.NansonZeroSurvival

example : score 1 1 [0, 1, 3] 1=0 ∧ score 1 1 [0, 1] 0= -1 := by decide
