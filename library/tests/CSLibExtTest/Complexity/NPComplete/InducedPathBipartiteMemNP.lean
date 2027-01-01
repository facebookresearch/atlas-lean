/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.InducedPathBipartiteMemNP

namespace MetaMathlibExt.Complexity.NPComplete.InducedPathBipartite

example : inducedPathBipartiteDec ∈ Cslib.Complexity.NP := inducedPathBipartite_mem_NP

-- No colors are needed for an isolated vertex, even with a large binary vertex count.
example : Check (1000000, [], 1) ([], [999999]) := by decide

-- The edges can be oriented either way.
example : Check (3, [(1, 0), (1, 2)], 3) ([1], [0, 1, 2]) := by decide

-- A correctly colored four-cycle contains this path, but the closing edge is a chord.
example : ¬ Check (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 4) ([0, 2], [0, 1, 2, 3]) := by decide

-- A path that is too short, a repeated vertex, and an inconsistent coloring each cause rejection.
example : ¬ Check (3, [(0, 1), (1, 2)], 3) ([1], [0, 1]) := by decide

example : ¬ Check (3, [(0, 1)], 3) ([0], [0, 1, 0]) := by decide

example : ¬ Check (3, [(0, 1), (1, 2)], 2) ([0, 1], [0, 1]) := by decide

example : ¬ Check (1, [], 0) ([], [0]) := by decide

end MetaMathlibExt.Complexity.NPComplete.InducedPathBipartite
