/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PathwidthChordalBipartiteMemNP

/-!
# Tests for the PATHWIDTH OF CHORDAL BIPARTITE GRAPHS verifier

These tests run `check`, the test of the records, on instances and lists of records. The bipartite
part of the problem is certified by `pathwidthBipartite_mem_NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthChordalBipartite

-- The path `0 - 1 - 2 - 3` is induced in both directions. Each record lists only its start:
-- the inner vertices `1` and `2` are excluded.
private def path : PathwidthChordalGraphs.PathwidthChordalGraphsInstance :=
  (4, [(0, 1), (1, 2), (2, 3)], 1)

example : check (path, [((0, 1, 2, 3), [0]), ((3, 2, 1, 0), [3])]) = true := by
  decide +kernel

-- The reversed path has no record.
example : check (path, [((0, 1, 2, 3), [0])]) = false := by
  decide +kernel

-- A set that contains the end of the path.
example : check (path, [((0, 1, 2, 3), [0, 3]), ((3, 2, 1, 0), [3])]) = false := by
  decide +kernel

private def cycle : PathwidthChordalGraphs.PathwidthChordalGraphsInstance :=
  (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], 2)

-- The cycle `0 - 1 - 2 - 3 - 4 - 5` has induced paths and no record.
example : check (cycle, []) = false := by
  decide +kernel

-- On the cycle, a set closed under allowed neighbours from `0` reaches `3` through `5` and `4`.
example : check (cycle, [((0, 1, 2, 3), [0])]) = false := by
  decide +kernel

example : pathwidthChordalBipartiteDec ∈ Cslib.Complexity.NP :=
  pathwidthChordalBipartite_mem_NP

end MetaMathlibExt.Complexity.NPComplete.PathwidthChordalBipartite
