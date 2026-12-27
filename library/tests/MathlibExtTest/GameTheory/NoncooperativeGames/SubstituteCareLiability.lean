/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.SubstituteCareLiability
import Mathlib.Tactic

open MathlibExt.GameTheory.SubstituteCareLiability

example : expense (1 / 2) (1 / 3) (1 / 3)=5 / 18 := by norm_num [expense]
