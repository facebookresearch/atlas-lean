/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.CellCycleFoldChange
import Mathlib.Tactic.NormNum

/-! # Checks of the conditional means, population weighting and strict cutoffs -/

open CellCycleTranscription

example : stationaryMeans 1 2 1 1 3 1 2 1 5 2 = (6 / 7, 10 / 7, 22 / 21) := by
  norm_num [stationaryMeans]

example : ratio 2 1 0 1 = 7 / 6 ∧ ratio 2 1 1 0 = 12 / 5 := by
  norm_num [ratio]

example : ratio 2 1 2 1 < 2 ∧ ratio 2 1 (5 / 2) 1 = 2 ∧ 2 < ratio 2 1 3 1 := by
  norm_num [ratio]

example : 1 < ratio 2 1 1 6 ∧ ratio 2 1 1 7 = 1 ∧ ratio 2 1 1 8 < 1 := by
  norm_num [ratio]
