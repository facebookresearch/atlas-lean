/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersectionMemNP

/-!
# GRAPH 3-COLORABILITY of segment intersection graphs: verifier tests

The raw check is run through its correctness lemma `checkRaw_eq`, and the decoded condition is
then decided. A coordinate `(p, q)` stands for the integer `p - q`.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeColorabilitySegmentIntersectionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SegmentIntersectionClique (IntPoint Seg)
open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersection

example : threeColorabilitySegmentIntersectionDec ∈ Cslib.Complexity.NP :=
  threeColorabilitySegmentIntersection_mem_NP

instance (i : ThreeColorabilitySegmentIntersectionInstance) (q : Cert) : Decidable (Valid i q) := by
  delta Valid
  infer_instance

-- The point with nonnegative coordinates `(x, y)`.
private def pt (x y : ℕ) : IntPoint := ((x, 0), (y, 0))

-- A triangle whose sides touch at their endpoints: `K₃`, coloured `0, 1, 2`.
example : checkRaw
    (bitEncode ([(pt 0 0, pt 2 0), (pt 2 0, pt 1 2), (pt 1 2, pt 0 0)] :
      ThreeColorabilitySegmentIntersectionInstance))
    (bitEncode ([(0, 0), (1, 1), (2, 2)] : Cert)) = true := by
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Four segments through the origin form `K₄`; this certificate (some two share a colour) fails.
example : checkRaw
    (bitEncode ([(((0, 1), (0, 0)), pt 1 0), (((0, 0), (0, 1)), pt 0 1),
      (((0, 1), (0, 1)), pt 1 1), (((0, 1), (1, 0)), ((1, 0), (0, 1)))] :
      ThreeColorabilitySegmentIntersectionInstance))
    (bitEncode ([(0, 0), (1, 1), (2, 2), (3, 0)] : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- One colour for two segments meeting at an endpoint, overlapping on a line, or crossing inside.
example : checkRaw
    (bitEncode ([(pt 0 0, pt 1 0), (pt 1 0, pt 2 1)] :
      ThreeColorabilitySegmentIntersectionInstance))
    (bitEncode ([(0, 0), (1, 0)] : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : checkRaw
    (bitEncode ([(pt 0 0, pt 2 0), (pt 1 0, pt 3 0)] :
      ThreeColorabilitySegmentIntersectionInstance))
    (bitEncode ([(0, 0), (1, 0)] : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : checkRaw
    (bitEncode ([(pt 0 0, pt 2 2), (pt 0 2, pt 2 0)] :
      ThreeColorabilitySegmentIntersectionInstance))
    (bitEncode ([(0, 0), (1, 0)] : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Disjoint parallel segments may share a colour, with coordinates in the billions.
example : checkRaw
    (bitEncode ([(pt 0 0, pt 2 0), (pt 0 1, pt 2 1)] :
      ThreeColorabilitySegmentIntersectionInstance))
    (bitEncode ([(0, 0), (1, 0)] : Cert)) = true := by
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : checkRaw
    (bitEncode ([(pt 0 0, pt 1000000000 0), (pt 0 1, pt 1000000000 1)] :
      ThreeColorabilitySegmentIntersectionInstance))
    (bitEncode ([(0, 0), (1, 0)] : Cert)) = true := by
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- A colour `3`, a certificate of the wrong length, and a label used twice fail.
example : checkRaw
    (bitEncode ([(pt 0 0, pt 1 0)] : ThreeColorabilitySegmentIntersectionInstance))
    (bitEncode ([(0, 3)] : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : checkRaw
    (bitEncode ([(pt 0 0, pt 1 0), (pt 0 1, pt 1 1)] :
      ThreeColorabilitySegmentIntersectionInstance))
    (bitEncode ([(0, 0)] : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : checkRaw
    (bitEncode ([(pt 0 0, pt 1 0), (pt 0 1, pt 1 1)] :
      ThreeColorabilitySegmentIntersectionInstance))
    (bitEncode ([(0, 0), (0, 1)] : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Malformed instances: a segment whose endpoints `(1, 0)` and `(2, 1)` are the same integer, and
-- the same point set twice (endpoints swapped, or the same point encoded differently).
example : checkRaw
    (bitEncode ([(((1, 0), (0, 0)), ((2, 1), (0, 0)))] :
      ThreeColorabilitySegmentIntersectionInstance))
    (bitEncode ([(0, 0)] : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : checkRaw
    (bitEncode ([(pt 0 0, pt 2 0), (pt 2 0, pt 0 0)] :
      ThreeColorabilitySegmentIntersectionInstance))
    (bitEncode ([(0, 0), (1, 1)] : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : checkRaw
    (bitEncode ([(pt 0 0, pt 2 0), (((1, 1), (0, 0)), pt 2 0)] :
      ThreeColorabilitySegmentIntersectionInstance))
    (bitEncode ([(0, 0), (1, 1)] : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- An undecodable string is a no-instance.
example : threeColorabilitySegmentIntersectionDec [true] = false := by
  have h : bitDecode (α := ThreeColorabilitySegmentIntersectionInstance) [true] = none := by
    decide
  simp [threeColorabilitySegmentIntersectionDec, h]

end CSLibExtTest.Complexity.NPComplete.ThreeColorabilitySegmentIntersectionMemNP
