/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MetricBottleneckWanderingSalespersonMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MetricBottleneckWanderingSalesperson

example : metricBottleneckWanderingSalespersonDec ∈ Cslib.Complexity.NP :=
  metricBottleneckWanderingSalesperson_mem_NP

-- A singleton path has no edge to check, but the diagonal triangle still needs its sum.
example : check ((1, [[0]], 1), 0, 0) ([0], [0]) := by
  unfold check BottleneckTravelingSalesman.dist
  decide

example : ¬ check ((1, [[0]], 1), 0, 0) ([0], []) := by
  unfold check BottleneckTravelingSalesman.dist
  decide

-- The path order need not be numeric, and the closing edge is not tested.
example : check ((3, [[0, 1, 1], [1, 0, 2], [1, 2, 0]], 1), 1, 2)
    ([1, 0, 2], [0, 1, 2, 3, 4]) := by
  unfold check BottleneckTravelingSalesman.dist
  decide

-- Correct endpoints and length do not excuse a missing city.
example : ¬ check ((3, [[0, 1, 1], [1, 0, 2], [1, 2, 0]], 2), 1, 2)
    ([1, 1, 2], [0, 1, 2, 3, 4]) := by
  unfold check BottleneckTravelingSalesman.dist
  decide

-- Even a path using only unit edges cannot rescue a nonmetric matrix.
example : ¬ check ((3, [[0, 1, 1], [1, 0, 3], [1, 3, 0]], 1), 1, 2)
    ([1, 0, 2], [0, 1, 2, 3, 4, 6]) := by
  unfold check BottleneckTravelingSalesman.dist
  decide

end MetaMathlibExt.Complexity.NPComplete.MetricBottleneckWanderingSalesperson
