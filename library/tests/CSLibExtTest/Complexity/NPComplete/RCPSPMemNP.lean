/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RCPSPMemNP

/-! Tests of the RCPSP certificate, including its zero-padding convention. -/

namespace MetaMathlibExt.Complexity.NPComplete.RCPSP

example : rcpspDec ∈ Cslib.Complexity.NP := rcpsp_mem_NP

-- Jobs can touch at an endpoint. The order is the reverse of their input order.
example : valid ([(1, 3), (2, 2)], [(1, 0)], 3, 3)
    (2, [1, 0], [2, 0], [[0, 3, 3], [0, 0, 2]]) := by
  unfold valid orderTest edgeTest rowTest
  decide

-- A missing row cannot mask the overload at the second start.
example : ¬ valid ([(2, 2), (1, 2)], [], 3, 2)
    (2, [0, 1], [0, 1], [[0, 2, 2]]) := by
  unfold valid orderTest edgeTest rowTest
  decide

-- A zero-duration job at the deadline needs no resource, so zero padding suffices.
example : valid ([(0, 7)], [], 0, 0) (1, [0], [0], []) := by
  unfold valid orderTest edgeTest rowTest
  decide

-- Repetition would let the verifier skip a job if it checked only the order length.
example : ¬ orderTest 2 [0, 0] := by
  unfold orderTest
  decide

end MetaMathlibExt.Complexity.NPComplete.RCPSP
