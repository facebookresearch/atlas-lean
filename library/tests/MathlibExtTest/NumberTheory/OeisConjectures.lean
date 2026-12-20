/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisConjectures
import Mathlib.Tactic.NormNum

/-! # Finite samples for the median absolute deviation of squares -/

open MathlibExt.NumberTheory.OeisConjecturesWanted

example : listMedian [] = 0 := by simp [listMedian]

-- For three squares the center is 4 and the deviations are 3, 0, 5.
example : listMedian ([1, 4, 9].map fun x => |x - listMedian [1, 4, 9]|) = 3 := by
  norm_num [listMedian, List.insertionSort_cons, List.orderedInsert_cons]

-- For four squares both the center and the deviation median average two entries.
example : listMedian ([1, 4, 9, 16].map fun x => |x - listMedian [1, 4, 9, 16]|) = 4 := by
  norm_num [listMedian, List.insertionSort_cons, List.orderedInsert_cons]
