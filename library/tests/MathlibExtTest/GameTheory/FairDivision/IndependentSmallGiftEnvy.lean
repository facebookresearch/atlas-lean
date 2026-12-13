/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.IndependentSmallGiftEnvy
import Mathlib.Tactic

open MathlibExt.GameTheory.IndependentSmallGiftEnvy

example : envy 16 6 true=12 ∧ envy 16 10 false=12 := by norm_num [envy]
