/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionOddSquareRecurrence

/-! # Endpoint and sign checks for the odd overpartition pentagonal recurrence -/

open MetaMathlibExt

example : overpartitionOddPartsCount 0 = 1 := overpartitionOddPartsCount_zero

example : (overpartitionOddPartsCount 2 : ℤ) - overpartitionOddPartsCount 1 -
    overpartitionOddPartsCount 0 = -1 := by
  have h := overpartitionOdd_pentagonal_recurrence 2
  norm_num [show Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} by decide,
    Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton] at h
  linarith
