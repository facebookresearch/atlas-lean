/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinMaxMulticenterMemNP

/-! # Rational centres and zero-length edges -/

namespace CSLibExtTest.Complexity.NPComplete.MinMaxMulticenterMemNP

open MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenter

private abbrev line : MinMaxMulticenterInstance :=
  (3, [(1, 0, 1), (1, 2, 0)], [2, 1, 1], 1, 2, 3)

private abbrev routes : List Route := [(0, 0, 0, 0), (1, 1, 0, 0), (2, 1, 0, 1)]

-- At one third of the way from 0 to 1, all three weighted distances equal 2/3.
example : Check line ([(0, 1, 3, 1, 2)], routes) := by
  unfold Check WellFormed Valid RowOK Step Serves Within Joins
  decide

-- The midpoint is too far from the vertex of weight two.
example : ¬ Check line ([(0, 1, 2, 1, 1)], routes) := by
  unfold Check WellFormed Valid RowOK Step Serves Within Joins
  decide

-- A zero-length edge does not excuse a nondecreasing hop count.
example : ¬ Check line ([(0, 1, 3, 1, 2)], [(0, 0, 0, 0), (1, 1, 0, 0), (2, 1, 0, 0)]) := by
  unfold Check WellFormed Valid RowOK Step Serves Within Joins
  decide

-- Even a weight-zero vertex must reach a centre.
example : ¬ Check (2, [], [1, 0], 1, 1, 1) ([(0, 0, 1, 0, 0)], [(0, 0, 0, 0), (1, 1, 0, 0)]) := by
  unfold Check WellFormed Valid RowOK Step Serves Within Joins
  decide

example : minMaxMulticenterDec ∈ Cslib.Complexity.NP := minMaxMulticenter_mem_NP

end CSLibExtTest.Complexity.NPComplete.MinMaxMulticenterMemNP
