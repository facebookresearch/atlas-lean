/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.JosephusEliminationGrundy

namespace MetaMathlibExt

-- Check the list simulation and its zero-based position independently of the theorem.
example : josephusEliminationOrder 5 1 = [1] := by decide
example : josephusEliminationOrder 3 9 = [3, 6, 9, 4, 8, 5, 2, 7, 1] := by decide
example : josephusEliminationOrder 3 10 = [3, 6, 9, 2, 7, 1, 8, 5, 10, 4] := by decide
example : josephusEliminationOrder 4 4 = [4, 1, 3, 2] := by decide
example : josephusEliminationOrder 6 4 = [2, 1, 4, 3] := by decide
example : josephusEliminationOrder 8 4 = [4, 2, 1, 3] := by decide

example : maximumNimGrundy (· / 5) (1 * 5 - 1) = 0 :=
  (josephus_position_complement_eq_maximumNimGrundy 5 1 1 (by decide) (by decide) le_rfl).symm

-- Zero remainder, then a nonzero remainder; include a first-pass multiple and a survivor.
example : maximumNimGrundy (· / 3) (9 * 3 - 6) = 7 :=
  (josephus_position_complement_eq_maximumNimGrundy 3 9 6 (by decide) (by decide) (by decide)).symm
example : maximumNimGrundy (· / 3) (10 * 3 - 10) = 1 :=
  (josephus_position_complement_eq_maximumNimGrundy 3 10 10 (by decide) (by decide) le_rfl).symm
example : maximumNimGrundy (· / 3) (10 * 3 - 4) = 0 :=
  (josephus_position_complement_eq_maximumNimGrundy 3 10 4 (by decide) (by decide) (by decide)).symm
example : maximumNimGrundy (· / 4) (4 * 4 - 4) = 3 :=
  (josephus_position_complement_eq_maximumNimGrundy 4 4 4 (by decide) (by decide) le_rfl).symm

-- In the long-step case, test a label below, equal to and above the first label removed.
example : maximumNimGrundy (· / 6) (4 * 6 - 1) = 2 :=
  (josephus_position_complement_eq_maximumNimGrundy 6 4 1 (by decide) (by decide) (by decide)).symm
example : maximumNimGrundy (· / 6) (4 * 6 - 2) = 3 :=
  (josephus_position_complement_eq_maximumNimGrundy 6 4 2 (by decide) (by decide) (by decide)).symm
example : maximumNimGrundy (· / 6) (4 * 6 - 4) = 1 :=
  (josephus_position_complement_eq_maximumNimGrundy 6 4 4 (by decide) (by decide) le_rfl).symm
example : maximumNimGrundy (· / 8) (4 * 8 - 3) = 0 :=
  (josephus_position_complement_eq_maximumNimGrundy 8 4 3 (by decide) (by decide) (by decide)).symm

end MetaMathlibExt
