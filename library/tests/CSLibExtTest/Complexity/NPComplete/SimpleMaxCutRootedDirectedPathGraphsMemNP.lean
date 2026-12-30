/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SimpleMaxCutRootedDirectedPathGraphsMemNP

/-!
# Simple max cut for rooted directed path graphs: verifier tests

The examples decide `Valid` on decoded instances and certificates and check rejection of the
empty bit string by the decision problem.
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutRootedDirectedPathGraphsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutRootedDirectedPathGraphs
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance)

example : simpleMaxCutRootedDirectedPathGraphsDec ∈ Cslib.Complexity.NP :=
  simpleMaxCutRootedDirectedPathGraphs_mem_NP

-- The path `0 - 1 - 2`: its vertices take the paths `{0, 1}`, `{1, 2}`, `{2, 3}` of the tree
-- `0 → 1 → 2 → 3`, and the cut `{1}` crosses both edges.
private def tree : List (ℕ × ℕ) := [(1, 0), (2, 1), (3, 2)]

private def rows : List (ℕ × List (ℕ × ℕ)) :=
  [(0, [(0, 0), (1, 1)]), (1, [(1, 0), (2, 1)]), (2, [(2, 0), (3, 1)])]

private def cert : Cert := (tree, [1, 2, 3], rows, [1], [(0, 1), (1, 2)], 2)

-- A cut of exactly `K` edges passes; with `K` one larger the same certificate fails.
example : Valid (3, [(0, 1), (1, 2)], 2) cert := by decide

example : ¬Valid (3, [(0, 1), (1, 2)], 3) cert := by decide

-- An edge whose paths miss each other: the triangle with the path's certificate.
example : ¬Valid (3, [(0, 1), (1, 2), (0, 2)], 2) cert := by decide

-- Paths that meet without an edge: vertex `2` moved onto node `1`.
example : ¬Valid (3, [(0, 1), (1, 2)], 2)
    (tree, [1, 2, 3], [(0, [(0, 0), (1, 1)]), (1, [(1, 0), (2, 1)]), (2, [(1, 0), (2, 1)])],
      [1], [(0, 1), (1, 2)], 2) := by
  decide

-- A path listed upwards, which is no downward path of the tree.
example : ¬Valid (3, [(0, 1), (1, 2)], 2)
    (tree, [1, 2, 3], [(0, [(0, 0), (1, 1)]), (1, [(2, 0), (1, 1)]), (2, [(2, 0), (3, 1)])],
      [1], [(0, 1), (1, 2)], 2) := by
  decide

-- A parent that is not below its child, as in a cycle of parents.
example : ¬Valid (3, [(0, 1), (1, 2)], 2)
    ([(1, 0), (2, 3), (3, 2)], [1, 2, 3], rows, [1], [(0, 1), (1, 2)], 2) := by
  decide

-- Cut edges must be edges of the graph and cross the cut.
example : ¬Valid (3, [(0, 1), (1, 2)], 2)
    (tree, [1, 2, 3], rows, [1], [(0, 1), (0, 2)], 2) := by
  decide

example : ¬Valid (3, [(0, 1), (1, 2)], 2)
    (tree, [1, 2, 3], rows, [0, 1], [(0, 1), (1, 2)], 2) := by
  decide

-- The 4-cycle is not chordal, so it has no representation; this only shows that a certificate
-- with a path for each vertex around the tree's chain fails.
example : ¬Valid (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2)
    ([(1, 0), (2, 1), (3, 2), (4, 3)], [1, 2, 3, 4],
      [(0, [(0, 0), (1, 1)]), (1, [(1, 0), (2, 1)]), (2, [(2, 0), (3, 1)]), (3, [(3, 0), (4, 1)])],
      [1, 3], [(0, 1), (1, 2)], 2) := by
  decide

-- A million vertices in binary, all but two of them isolated: only the edge's ends need rows.
example : Valid (1000000, [(0, 1)], 1)
    ([], [], [(0, [(0, 0)]), (1, [(0, 0)])], [0], [(0, 1)], 1) := by
  decide

-- Malformed input: an undecodable string, `K = 0`, and a loop.
example : simpleMaxCutRootedDirectedPathGraphsDec [] = false := by
  have h : bitDecode (α := MaxCutInstance) [] = none := by decide
  simp [simpleMaxCutRootedDirectedPathGraphsDec, h]

example : ¬Valid (2, [(0, 1)], 0)
    ([], [], [(0, [(0, 0)]), (1, [(0, 0)])], [0], [(0, 1)], 1) := by
  decide

example : ¬Valid (2, [(0, 0)], 1)
    ([], [], [(0, [(0, 0)])], [0], [], 1) := by
  decide

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutRootedDirectedPathGraphsMemNP
