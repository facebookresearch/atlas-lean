/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.TwoChamberHearingPremium
import Mathlib.Tactic

open MathlibExt.GameTheory.TwoChamberHearingPremium

example : audit 4 1 1 2=9 / 2 := by
  have eq := chamber.1 4 1 (by norm_num) (by norm_num) 1 2
  norm_num at eq
  exact eq
