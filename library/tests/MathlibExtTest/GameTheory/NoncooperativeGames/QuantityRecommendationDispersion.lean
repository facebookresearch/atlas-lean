/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.QuantityRecommendationDispersion
import Mathlib.Tactic

open MathlibExt.GameTheory.QuantityRecommendationDispersion

example : profit (1 / 4) 1 - profit 0 1=1 / 16 := by norm_num [profit]
