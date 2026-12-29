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

The raw check is run through its correctness lemma `checkRaw_eq`, and the decoded condition is
then decided.
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutRootedDirectedPathGraphsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutRootedDirectedPathGraphs
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance)

example : simpleMaxCutRootedDirectedPathGraphsDec ∈ Cslib.Complexity.NP :=
  simpleMaxCutRootedDirectedPathGraphs_mem_NP

set_option synthInstance.maxSize 1024 in
instance (i : MaxCutInstance) (q : Cert) : Decidable (Valid i q) := by
  delta Valid
  infer_instance

-- The path `0 - 1 - 2`: its vertices take the paths `{0, 1}`, `{1, 2}`, `{2, 3}` of the tree
-- `0 → 1 → 2 → 3`, and the cut `{1}` crosses both edges.
private def tree : List (ℕ × ℕ) := [(1, 0), (2, 1), (3, 2)]

private def rows : List (ℕ × List (ℕ × ℕ)) :=
  [(0, [(0, 0), (1, 1)]), (1, [(1, 0), (2, 1)]), (2, [(2, 0), (3, 1)])]

private def cert : Cert := (tree, [1, 2, 3], rows, [1], [(0, 1), (1, 2)], 2)

-- A cut of exactly `K` edges passes; with `K` one larger the same certificate fails.
example : checkRaw (bitEncode ((3, [(0, 1), (1, 2)], 2) : MaxCutInstance)) (bitEncode cert) =
    true := by
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : checkRaw (bitEncode ((3, [(0, 1), (1, 2)], 3) : MaxCutInstance)) (bitEncode cert) =
    false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- An edge whose paths miss each other: the triangle with the path's certificate.
example : checkRaw (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 2) : MaxCutInstance))
    (bitEncode cert) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Paths that meet without an edge: vertex `2` moved onto node `1`.
example : checkRaw (bitEncode ((3, [(0, 1), (1, 2)], 2) : MaxCutInstance)) (bitEncode
    ((tree, [1, 2, 3], [(0, [(0, 0), (1, 1)]), (1, [(1, 0), (2, 1)]), (2, [(1, 0), (2, 1)])],
      [1], [(0, 1), (1, 2)], 2) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- A path listed upwards, which is no downward path of the tree.
example : checkRaw (bitEncode ((3, [(0, 1), (1, 2)], 2) : MaxCutInstance)) (bitEncode
    ((tree, [1, 2, 3], [(0, [(0, 0), (1, 1)]), (1, [(2, 0), (1, 1)]), (2, [(2, 0), (3, 1)])],
      [1], [(0, 1), (1, 2)], 2) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- A parent that is not below its child, as in a cycle of parents.
example : checkRaw (bitEncode ((3, [(0, 1), (1, 2)], 2) : MaxCutInstance)) (bitEncode
    (([(1, 0), (2, 3), (3, 2)], [1, 2, 3], rows, [1], [(0, 1), (1, 2)], 2) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Cut edges must be edges of the graph and cross the cut.
example : checkRaw (bitEncode ((3, [(0, 1), (1, 2)], 2) : MaxCutInstance)) (bitEncode
    ((tree, [1, 2, 3], rows, [1], [(0, 1), (0, 2)], 2) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : checkRaw (bitEncode ((3, [(0, 1), (1, 2)], 2) : MaxCutInstance)) (bitEncode
    ((tree, [1, 2, 3], rows, [0, 1], [(0, 1), (1, 2)], 2) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- The 4-cycle is not chordal, so it has no representation; this only shows that a certificate
-- with a path for each vertex around the tree's chain fails.
example : checkRaw (bitEncode ((4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2) : MaxCutInstance))
    (bitEncode
    (([(1, 0), (2, 1), (3, 2), (4, 3)], [1, 2, 3, 4],
      [(0, [(0, 0), (1, 1)]), (1, [(1, 0), (2, 1)]), (2, [(2, 0), (3, 1)]), (3, [(3, 0), (4, 1)])],
      [1, 3], [(0, 1), (1, 2)], 2) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- A million vertices in binary, all but two of them isolated: only the edge's ends need rows.
example : checkRaw (bitEncode ((1000000, [(0, 1)], 1) : MaxCutInstance)) (bitEncode
    (([], [], [(0, [(0, 0)]), (1, [(0, 0)])], [0], [(0, 1)], 1) : Cert)) = true := by
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Malformed input: an undecodable string, `K = 0`, and a loop.
example : simpleMaxCutRootedDirectedPathGraphsDec [] = false := by
  have h : bitDecode (α := MaxCutInstance) [] = none := by decide
  simp [simpleMaxCutRootedDirectedPathGraphsDec, h]

example : checkRaw (bitEncode ((2, [(0, 1)], 0) : MaxCutInstance)) (bitEncode
    (([], [], [(0, [(0, 0)]), (1, [(0, 0)])], [0], [(0, 1)], 1) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : checkRaw (bitEncode ((2, [(0, 0)], 1) : MaxCutInstance)) (bitEncode
    (([], [], [(0, [(0, 0)])], [0], [], 1) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutRootedDirectedPathGraphsMemNP
