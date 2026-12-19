/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MetricTravelingSalespersonMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MetricTravelingSalesperson

example : metricTravelingSalespersonDec ∈ Cslib.Complexity.NP :=
  metricTravelingSalesperson_mem_NP

-- A single city has a zero-cost return edge.
example : Check (1, [[0]], 1) [0] [0, 0] [0] := by
  simp [Check, Steps, Matrix, leg, dist]

-- The tour need not be sorted; both traversals of the edge count.
example : Check (2, [[0, 1], [1, 0]], 2) [1, 0] [0, 1, 2] [0, 1, 2] := by
  simp [Check, Steps, Matrix, leg, dist]

-- Omitting the return cost does not make the same tour fit a smaller budget.
example : ¬Steps (2, [[0, 1], [1, 0]], 1) [1, 0] [0, 1, 1] := by
  simp [Steps, leg, dist]

-- Repeating zero cannot stand in for the missing index one.
example : ¬Steps (2, [[0, 1], [1, 0]], 2) [0, 0] [0, 0, 0] := by
  simp [Steps, leg, dist]

-- A false triangle sum cannot hide a violation of the triangle inequality.
example : ¬Matrix [[0, 1, 3], [1, 0, 1], [3, 1, 0]] [0, 1, 2] [0, 1, 3, 4, 6] := by
  intro h
  have bad := ((h 0 (by simp)).2 1 (by simp)).2.2 2 (by simp)
  simp [dist] at bad

end MetaMathlibExt.Complexity.NPComplete.MetricTravelingSalesperson
