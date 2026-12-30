/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivision

/-!
# Tests for the 2-subdivision certificate for FEEDBACK VERTEX SET
-/

namespace CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetTwoSubdivision

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet (FeedbackVertexSetInstance)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivision
open Cslib.Complexity.PolynomialEncoding.FrameLoop

-- The first path runs from 4 through 1 and 2 to 0. The second shares only endpoint 0.
private def edges : List Edge := [(1, 4), (2, 1), (0, 2), (0, 3), (5, 3), (5, 6)]
private def rows : List Row := [((4, 0), (1, 2)), ((0, 6), (3, 5))]

example : checkRaw (bitEncode edges) (bitEncode rows) = true := by
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Neither an uncovered input edge nor a path with an absent edge is allowed.
example : check ((4, 6) :: edges) rows = false := by decide
example : check edges.tail rows = false := by decide

-- Two paths cannot subdivide parallel copies of the same edge, even in reverse order.
example : check [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]
    [((0, 3), (1, 2)), ((3, 0), (4, 5))] = false := by decide

-- An internal vertex cannot be reused as an endpoint, or in another path's interior.
example : check [(0, 1), (1, 2), (2, 3), (1, 4), (4, 5), (5, 6)]
    [((0, 3), (1, 2)), ((1, 6), (4, 5))] = false := by decide
example : check [(0, 1), (1, 2), (2, 3), (4, 2), (2, 5), (5, 6)]
    [((0, 3), (1, 2)), ((4, 6), (2, 5))] = false := by decide

private def path : FeedbackVertexSetInstance := (4, [(0, 1), (1, 2), (2, 3)], 1)
private def one : List Row := [((0, 3), (1, 2))]
private def cert : Witness := (path.2.1, [1], [((3, 2), (1, 0))])

-- After vertex 1 is deleted, the last edge is oriented towards vertex 2.
example : verify original (bitEncode path, delimit (bitEncode one) ++ bitEncode cert) = true := by
  rw [verify_iff (R := one) (bitDecode_bitEncode _) (by simp), afterFrame_delimit,
    undelimit_delimit, original_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _), ← check_iff]
  decide

-- An uncovered surviving edge, inconsistent ranks or two parents for one vertex fail.
example : forestCheck path.2.1 1 [] cert.2.2 = false := by decide
example : forestCheck [(0, 1), (1, 2)] 1 [] [((0, 1), (3, 1)), ((1, 2), (2, 0))] =
    false := by decide
example : forestCheck [(0, 1), (1, 2)] 1 [] [((1, 0), (1, 0)), ((1, 2), (1, 0))] =
    false := by decide
example : forestCheck [] 1 [0, 1] [] = false := by decide
example : original ([true], []) = false := by decide
example : original (bitEncode path, [true]) = false := by decide

-- Isolate the class and budget checks from the forest certificate.
private def accepts (n k : ℕ) (w : List Bool) : Bool :=
  verify (fun _ => true) (bitEncode ((n, [], k) : FeedbackVertexSetInstance), w)

example : accepts (2 ^ 80) 1 (delimit []) = true := by
  unfold accepts
  rw [verify_iff (R := []) (bitDecode_bitEncode _) (by rfl), ← check_iff]
  decide
example : accepts 1 0 (delimit []) = false := by decide
example : accepts 1 2 (delimit []) = false := by decide
example : accepts 1 1 [true] = false := by decide
example : accepts 1 1 (delimit [true]) = false := by decide

example : feedbackVertexSetTwoSubdivisionDec [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetInstance) [true] = none := rfl
  simp [feedbackVertexSetTwoSubdivisionDec, h]

end CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetTwoSubdivision
