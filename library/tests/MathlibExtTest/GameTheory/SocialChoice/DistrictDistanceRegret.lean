/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.DistrictDistanceRegret
import Mathlib.Tactic

open MathlibExt.GameTheory.DistrictDistanceRegret

example : regret 2 (1 / 2) (1 / 2)=1 ∧ regret 2 0 (1 / 3)=4 / 3 := by norm_num [regret]
