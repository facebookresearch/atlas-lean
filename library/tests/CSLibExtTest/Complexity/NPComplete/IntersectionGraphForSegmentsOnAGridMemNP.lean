/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGridMemNP

/-!
# Intersection graph for segments on a grid: verifier tests

The verifier is run through its correctness lemma `checkRaw_eq`, and the decoded condition is
then decided.
-/

namespace CSLibExtTest.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGridMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGrid

example : intersectionGraphForSegmentsOnAGridDec ∈ Cslib.Complexity.NP :=
  intersectionGraphForSegmentsOnAGrid_mem_NP

instance (M N : ℕ) (σ : GridSegment) : Decidable (OnGrid M N σ) := by
  delta OnGrid
  infer_instance

instance (σ τ : GridSegment) : Decidable (Overlap σ τ) := by
  delta Overlap
  infer_instance

instance (i : Inst) : Decidable (EdgesOk i) := by
  delta EdgesOk
  infer_instance

set_option synthInstance.maxSize 1024 in
instance (i : Inst) (q : Cert) : Decidable (Valid i q) := by
  delta Valid
  infer_instance

-- `n` vertices on the `2 × 2` grid.
private def inst (n : ℕ) (es : List (ℕ × ℕ)) : Inst := (n, es, 2, 2)

-- Vertex 0 lies on the bottom row and vertex 1 on the left column; they meet at `(1, 1)` and
-- cover three of the four grid points.
private def certA : Cert :=
  ([(0, ((1, 1), (2, 1)), 2, [(1, 1), (2, 1)]), (1, ((1, 1), (1, 2)), 2, [(1, 1), (1, 2)])],
    [(1, 1), (2, 1), (1, 2)], 3, 2, [0, 1])

-- Exactly as many free grid points as isolated vertices passes; one isolated vertex more does
-- not, while a drawing covering only two points makes room for it.
example : verify (bitEncode (inst 3 [(0, 1)]), bitEncode certA) = true := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
    checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode (inst 4 [(0, 1)]), bitEncode certA) = false := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and, Bool.eq_false_iff,
    ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode (inst 4 [(0, 1)]), bitEncode
    (([(0, ((1, 1), (1, 1)), 1, [(1, 1)]), (1, ((1, 1), (2, 1)), 2, [(1, 1), (2, 1)])],
      [(1, 1), (2, 1)], 2, 2, [0, 1]) : Cert)) = true := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
    checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Meeting segments without an edge, an edge whose segments miss each other, a repeated segment
-- and a segment off the grid are rejected.
example : verify (bitEncode (inst 3 []), bitEncode certA) = false := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and, Bool.eq_false_iff,
    ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode (inst 3 [(0, 1)]), bitEncode
    (([(0, ((1, 1), (2, 1)), 2, [(1, 1), (2, 1)]), (1, ((2, 2), (2, 2)), 1, [(2, 2)])],
      [(1, 1), (2, 1), (2, 2)], 3, 2, [0, 1]) : Cert)) = false := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and, Bool.eq_false_iff,
    ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode (inst 3 [(0, 1)]), bitEncode
    (([(0, ((1, 1), (2, 1)), 2, [(1, 1), (2, 1)]), (1, ((1, 1), (2, 1)), 2, [(1, 1), (2, 1)])],
      [(1, 1), (2, 1)], 2, 2, [0, 1]) : Cert)) = false := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and, Bool.eq_false_iff,
    ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode (inst 3 [(0, 1)]), bitEncode
    (([(0, ((1, 1), (3, 1)), 3, [(1, 1), (2, 1), (3, 1)]), (1, ((1, 1), (1, 2)), 2,
      [(1, 1), (1, 2)])], [(1, 1), (2, 1), (3, 1), (1, 2)], 4, 2, [0, 1]) : Cert)) = false := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and, Bool.eq_false_iff,
    ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- A row listing only some grid points of its segment is rejected, whether its count is the
-- segment's or the list's.
example : verify (bitEncode (inst 3 [(0, 1)]), bitEncode
    (([(0, ((1, 1), (2, 1)), 2, [(1, 1)]), (1, ((1, 1), (1, 2)), 2, [(1, 1), (1, 2)])],
      [(1, 1), (1, 2)], 2, 2, [0, 1]) : Cert)) = false := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and, Bool.eq_false_iff,
    ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode (inst 3 [(0, 1)]), bitEncode
    (([(0, ((1, 1), (2, 1)), 1, [(1, 1)]), (1, ((1, 1), (1, 2)), 2, [(1, 1), (1, 2)])],
      [(1, 1), (1, 2)], 2, 2, [0, 1]) : Cert)) = false := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and, Bool.eq_false_iff,
    ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Large binary numbers: a million isolated vertices fit a `1000 × 1000` grid, one more does not.
example : verify (bitEncode ((1000000, [], 1000, 1000) : Inst),
    bitEncode (([], [], 0, 0, []) : Cert)) = true := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
    checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode ((1000001, [], 1000, 1000) : Inst),
    bitEncode (([], [], 0, 0, []) : Cert)) = false := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and, Bool.eq_false_iff,
    ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Malformed input: an undecodable pair of strings, a loop, and an endpoint out of range.
example : verify ([], []) = false := by decide

example : verify (bitEncode (inst 3 [(0, 0)]), bitEncode
    (([(0, ((1, 1), (1, 1)), 1, [(1, 1)])], [(1, 1)], 1, 1, [0]) : Cert)) = false := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and, Bool.eq_false_iff,
    ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode (inst 1 [(0, 1)]), bitEncode certA) = false := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and, Bool.eq_false_iff,
    ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

end CSLibExtTest.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGridMemNP
