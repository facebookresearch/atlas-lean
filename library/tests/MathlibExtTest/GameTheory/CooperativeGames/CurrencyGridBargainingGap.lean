/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.CurrencyGridBargainingGap
import Mathlib.Tactic

open MathlibExt.GameTheory.CurrencyGridBargainingGap

example : supported 7 (2 / 3) 4 2 := by
  refine ⟨by decide, by decide, by norm_num, ?_, by norm_num⟩
  intro j h; interval_cases j <;> norm_num
