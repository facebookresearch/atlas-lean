/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EuclideanPCenterMemNP

/-!
# EUCLIDEAN p-CENTER NP membership tests

The tests check:
* an empty point set with positive parameters (accepted);
* a two-point diameter instance and a three-point right triangle covered by its circumcenter
  (accepted);
* an obtuse triangle whose smallest enclosing disk is centered at the midpoint of two points rather
  than the circumcenter, with radius strictly below the circumradius (accepted);
* an infeasible two-point instance whose distance exceeds the diameter (rejected);
* degenerate parameters (`p = 0`, `num = 0`, `den = 0`) and duplicate points given by different
  signed-coordinate representations (rejected);
* a noncanonical bit-string encoding of a feasible instance and an undecodable bit string;
* extracting the polynomial-time verifier from `euclideanPCenter_mem_NP` and checking it accepts a
  feasible instance and rejects an infeasible one.
-/

namespace CSLibExtTest.Complexity.NPComplete.EuclideanPCenterMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.EuclideanPCenter
open MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman (point toInt)

private abbrev mkPt (x y : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) := (x, y)

-- Empty point set with `p = 1`, `r = 1 / 1` is accepted.
example : euclideanPCenterDec
    (bitEncode (([], 1, (1, 1)) : EuclideanPCenterInstance)) = true := by
  classical
  simp only [euclideanPCenterDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, fun _ => (0, 0), by simp⟩

-- Two-point diameter instance `(-1, -1)` and `(1, 1)` covered by midpoint `(0, 0)` with `r = 3 / 2`.
example : euclideanPCenterDec
    (bitEncode (([mkPt (0, 1) (0, 1), mkPt (1, 0) (1, 0)], 1, (3, 2)) :
      EuclideanPCenterInstance)) = true := by
  classical
  simp only [euclideanPCenterDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed point toInt; decide, fun _ => (0, 0), fun q hq => ?_⟩
  refine ⟨0, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> norm_num [point, toInt, radius]

-- Right triangle `(0, 0)`, `(2, 0)`, `(0, 4)` has circumcenter `(1, 2)` and squared radius `5 < 9`.
private abbrev rightTri : EuclideanPCenterInstance :=
  ([mkPt (0, 0) (0, 0), mkPt (2, 0) (0, 0), mkPt (0, 0) (4, 0)], 1, (3, 1))

private theorem rightTri_accepted : euclideanPCenterDec (bitEncode rightTri) = true := by
  classical
  simp only [euclideanPCenterDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed point toInt; decide, fun _ => (1, 2), fun q hq => ?_⟩
  refine ⟨0, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> norm_num [point, toInt, radius]

-- Obtuse triangle `(-3, 0)`, `(3, 0)`, `(0, 1)` has circumradius `5`, yet is covered by the disk
-- centered at `(0, 0)` of radius `3` (determined by the two-point diameter `(-3, 0)` and `(3, 0)`).
example : euclideanPCenterDec
    (bitEncode (([mkPt (0, 3) (0, 0), mkPt (3, 0) (0, 0), mkPt (0, 0) (1, 0)], 1, (3, 1)) :
      EuclideanPCenterInstance)) = true := by
  classical
  simp only [euclideanPCenterDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed point toInt; decide, fun _ => (0, 0), fun q hq => ?_⟩
  refine ⟨0, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> norm_num [point, toInt, radius]

-- Two points `(0, 0)` and `(3, 0)` cannot be covered by one disk of radius `1`.
private abbrev farPair : EuclideanPCenterInstance :=
  ([mkPt (0, 0) (0, 0), mkPt (3, 0) (0, 0)], 1, (1, 1))

private theorem farPair_rejected : euclideanPCenterDec (bitEncode farPair) = false := by
  classical
  simp only [euclideanPCenterDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, c, hc⟩
  obtain ⟨j, hj⟩ := hc (mkPt (0, 0) (0, 0)) (by simp)
  obtain ⟨k, hk⟩ := hc (mkPt (3, 0) (0, 0)) (by simp)
  rw [Subsingleton.elim k j] at hk
  norm_num [point, toInt, radius] at hj hk
  nlinarith [sq_nonneg (c j).2, sq_nonneg ((c j).1 - 3 / 2)]

-- Zero budget `p = 0`, zero numerator `num = 0`, and zero denominator `den = 0` are rejected.
example : euclideanPCenterDec
    (bitEncode (([], 0, (1, 1)) : EuclideanPCenterInstance)) = false := by
  classical
  simp [euclideanPCenterDec, WellFormed]

example : euclideanPCenterDec
    (bitEncode (([], 1, (0, 1)) : EuclideanPCenterInstance)) = false := by
  classical
  simp [euclideanPCenterDec, WellFormed]

example : euclideanPCenterDec
    (bitEncode (([], 1, (1, 0)) : EuclideanPCenterInstance)) = false := by
  classical
  simp [euclideanPCenterDec, WellFormed]

-- Repeated integer point `(1, 0)` given by two distinct pairs `((1, 0), (0, 0))` and
-- `((2, 1), (0, 0))` makes the instance malformed.
example : euclideanPCenterDec
    (bitEncode (([mkPt (1, 0) (0, 0), mkPt (2, 1) (0, 0)], 1, (1, 1)) :
      EuclideanPCenterInstance)) = false := by
  classical
  simp [euclideanPCenterDec, WellFormed, mkPt, point, toInt]

-- Noncanonical bit-string encoding (`[false]` decodes to `2`) of `([], 2, (1, 1))` is accepted.
example : euclideanPCenterDec
    (delimit [] ++ delimit [false] ++ delimit [true] ++ [true]) = true := by
  classical
  have hd : bitDecode (α := EuclideanPCenterInstance)
      (delimit [] ++ delimit [false] ++ delimit [true] ++ [true]) = some ([], 2, (1, 1)) := by
    decide
  simp only [euclideanPCenterDec, hd, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, fun _ => (0, 0), by simp⟩

-- Undecodable bit string is rejected.
example : euclideanPCenterDec [true] = false := by
  have hd : bitDecode (α := EuclideanPCenterInstance) [true] = none := rfl
  simp [euclideanPCenterDec, hd]

-- Extracting the polynomial-time verifier from `euclideanPCenter_mem_NP`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode rightTri).length ∧
      R (bitEncode rightTri, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode farPair).length →
      R (bitEncode farPair, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := euclideanPCenter_mem_NP
  refine ⟨p, R, hR, (h _).mp rightTri_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode farPair, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [farPair_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.EuclideanPCenterMemNP
