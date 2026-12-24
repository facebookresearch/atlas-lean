/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.ReciprocalOverflowAllocation
import Mathlib.Tactic

open MathlibExt.GameTheory.ReciprocalOverflowAllocation

example : served (3 / 4) 0 (2 / 3)=43 / 54 := by norm_num [served]
