/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.EptGraphRecognitionMemNP

/-!
# EPT graph recognition: verifier tests

The raw check is run through its correctness lemma `checkRaw_eq`, and the decoded condition is
then decided.
-/

namespace CSLibExtTest.Complexity.NPComplete.EptGraphRecognitionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.EptGraphRecognition

example : eptGraphRecognitionDec ∈ Cslib.Complexity.NP :=
  eptGraphRecognition_mem_NP

instance (Tr L : List (ℕ × ℕ)) : Decidable (ChainOk Tr L) := by
  delta ChainOk
  infer_instance

-- `Valid` is a long conjunction of bounded quantifiers; deciding it needs a larger instance
-- search than the default `synthInstance.maxSize`.
set_option synthInstance.maxSize 1024 in
instance (i : EptGraphRecognitionInstance) (q : Cert) : Decidable (Valid i q) := by
  delta Valid
  infer_instance

-- The 4-cycle, which is not chordal, is EPT: on the star with centre `0` and leaves `1, …, 4`,
-- vertex `v` takes the path through the leaves `v + 1` and `v + 2` (mod 4), and consecutive
-- vertices share one edge of the star.
private def star : List (ℕ × ℕ) := [(1, 0), (2, 0), (3, 0), (4, 0)]

private def cycleRows : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [(0, [(0, 0), (1, 1)], [(0, 0), (2, 1)]), (1, [(0, 0), (2, 1)], [(0, 0), (3, 1)]),
    (2, [(0, 0), (3, 1)], [(0, 0), (4, 1)]), (3, [(0, 0), (4, 1)], [(0, 0), (1, 1)])]

example : checkRaw (bitEncode ((4, [(0, 1), (1, 2), (2, 3), (3, 0)]) : EptGraphRecognitionInstance))
    (bitEncode ((star, cycleRows) : Cert)) = true := by
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- The same paths with an edge removed (two paths sharing an edge but not adjacent) or added (two
-- adjacent vertices whose paths share no edge) fail.
example : checkRaw (bitEncode ((4, [(1, 2), (2, 3), (3, 0)]) : EptGraphRecognitionInstance))
    (bitEncode ((star, cycleRows) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : checkRaw
    (bitEncode ((4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]) : EptGraphRecognitionInstance))
    (bitEncode ((star, cycleRows) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- On the path `0 - 1 - 2`, vertex `0` takes the edge `{1, 2}` (top `1`) and vertex `1` the edge
-- `{0, 1}` (top `0`): they share the node `1`, the top of one path, but no edge. That is a valid
-- representation of two non-adjacent vertices, and no representation of an edge.
private def path : List (ℕ × ℕ) := [(1, 0), (2, 1)]

private def nodeRows : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [(0, [(1, 0), (2, 1)], [(1, 0)]), (1, [(0, 0), (1, 1)], [(0, 0)])]

example : checkRaw (bitEncode ((2, []) : EptGraphRecognitionInstance))
    (bitEncode ((path, nodeRows) : Cert)) = true := by
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : checkRaw (bitEncode ((2, [(0, 1)]) : EptGraphRecognitionInstance))
    (bitEncode ((path, nodeRows) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- A chain step that is not a parent, a repeated node, two chains meeting below their top, and an
-- edge end without a row fail.
example : checkRaw (bitEncode ((1, []) : EptGraphRecognitionInstance))
    (bitEncode ((path, [(0, [(0, 0), (2, 1)], [(0, 0)])]) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : checkRaw (bitEncode ((1, []) : EptGraphRecognitionInstance))
    (bitEncode ((path, [(0, [(0, 0), (1, 1), (1, 2)], [(0, 0)])]) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : checkRaw (bitEncode ((1, []) : EptGraphRecognitionInstance))
    (bitEncode ((path, [(0, [(0, 0), (1, 1)], [(0, 0), (1, 1)])]) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : checkRaw (bitEncode ((2, [(0, 1)]) : EptGraphRecognitionInstance))
    (bitEncode (([(1, 0)], [(0, [(0, 0), (1, 1)], [(0, 0)])]) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- A million vertices in binary, all but two isolated: only the edge's ends need rows.
example : checkRaw (bitEncode ((1000000, [(0, 1)]) : EptGraphRecognitionInstance))
    (bitEncode (([(1, 0)], [(0, [(0, 0), (1, 1)], [(0, 0)]), (1, [(0, 0), (1, 1)], [(0, 0)])]) :
      Cert)) = true := by
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Malformed input: an undecodable string, a loop, and an edge end out of range.
example : eptGraphRecognitionDec [] = false := by
  have h : bitDecode (α := EptGraphRecognitionInstance) [] = none := by decide
  simp [eptGraphRecognitionDec, h]

example : checkRaw (bitEncode ((1, [(0, 0)]) : EptGraphRecognitionInstance))
    (bitEncode (([], [(0, [(0, 0)], [(0, 0)])]) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : checkRaw (bitEncode ((1, [(0, 1)]) : EptGraphRecognitionInstance))
    (bitEncode (([(1, 0)], [(0, [(0, 0), (1, 1)], [(0, 0)]), (1, [(0, 0), (1, 1)], [(0, 0)])]) :
      Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

end CSLibExtTest.Complexity.NPComplete.EptGraphRecognitionMemNP
