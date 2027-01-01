/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PathGraphCompletionMemNP

/-! # Sparse path graph completion certificates -/

namespace CSLibExtTest.Complexity.NPComplete.PathGraphCompletionMemNP

open MetaMathlibExt.Complexity.NPComplete.PathGraphCompletion

private def star (k : ℕ) : PathGraphCompletionInstance := (1000, [(0, 1), (0, 2)], k)

-- The centre uses both branches. Each leaf has a singleton path, and the other 997 vertices
-- need no certificate rows.
private def fork : Cert := ([],
  [(0, 0, [0, 1], [0, 2]), (1, 1, [0, 1], [0, 1]), (2, 2, [0, 2], [0, 2])])

example : Accept (star 0) fork := by decide

-- Coincident singleton paths add the edge between the leaves.
private def triangle : Cert := ([(1, 2)],
  [(0, 0, [0], [0]), (1, 0, [0], [0]), (2, 0, [0], [0])])

example : Accept (star 1) triangle := by decide

example : ¬Accept (star 0) triangle := by decide

-- An affordable fill is not enough: the witness must actually account for the extra edge.
example : ¬Accept (star 1) ([], triangle.2) := by decide

-- The first leaf shares label 1 but omits its ancestor 0.
private def inconsistent : Cert := ([],
  [(0, 0, [0, 1], [0, 2]), (1, 1, [1], [1]), (2, 2, [0, 2], [0, 2])])

example : ¬Accept (star 0) inconsistent := by decide

example : ¬Accept (2, [(0, 1), (1, 0)], 1) triangle := by decide

-- The paths still fit the star, but each input violates a different well-formedness check.
example : ¬Accept (3, [(0, 1), (0, 2), (1, 0)], 0) fork := by decide
example : ¬Accept (3, [(0, 1), (0, 2), (0, 1)], 0) fork := by decide
example : ¬Accept (3, [(0, 1), (0, 2), (1, 1)], 0) fork := by decide
example : ¬Accept (2, [(0, 1), (0, 2)], 0) fork := by decide

end CSLibExtTest.Complexity.NPComplete.PathGraphCompletionMemNP
