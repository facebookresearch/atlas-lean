/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.BlackTurnoutReentry
import Mathlib.Tactic

open MathlibExt.GameTheory.BlackTurnoutReentry

example : margin 10 2 0 2= -1 ∧ margin 10 2 1 2=19 := by decide
