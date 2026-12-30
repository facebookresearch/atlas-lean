/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinSumMulticenterMemNP

/-! # Tests of the MIN-SUM MULTICENTER verifier -/

namespace CSLibExtTest.Complexity.NPComplete.MinSumMulticenterMemNP

open MetaMathlibExt.Complexity.NPComplete.MinSumMulticenter

-- The last two vertices are joined by a zero-length edge. The weight-zero vertex
-- still needs a route to the centre, and its hop count must strictly decrease.
private def path (p q : ℕ) : MinSumMulticenterInstance :=
  (3, [(0, 1, 2), (2, 1, 0)], [1, 3, 0], 1, p, q)

private def witness : Cert := ([0], [0, 1, 2], [0, 2, 2], [0, 1, 2], [0, 0, 6, 6])

example : Check (path 12 2) witness := by decide
example : ¬ Check (path 11 2) witness := by decide

-- A cycle on the free edge cannot justify serving vertices at distance zero.
example : ¬ Check (path 1 2) ([0], [0, 1, 2], [0, 0, 0], [0, 1, 1], [0, 0, 0, 0]) := by decide

-- Removing the free edge isolates vertex 2. Its weight is zero but it still needs service.
example : ¬ Check (3, [(0, 1, 2)], [1, 3, 0], 1, 12, 2) witness := by decide

example : ¬ Check (path 12 0) witness := by decide

example : minSumMulticenterDec ∈ Cslib.Complexity.NP := minSumMulticenter_mem_NP

end CSLibExtTest.Complexity.NPComplete.MinSumMulticenterMemNP
