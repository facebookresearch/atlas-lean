/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IndependentSetDuallyChordalMemNP

/-! # INDEPENDENT SET on dually chordal graphs: verifier tests -/

open MetaMathlibExt.Complexity.NPComplete.IndependentSetDuallyChordal
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.NPComplete.DuallyChordalRaw (orderingOK_iff joined_iff)

example : independentSetDuallyChordalDec ∈ Cslib.Complexity.NP :=
  independentSetDuallyChordal_mem_NP

-- The path `0 - 1 - 2` plus the isolated vertex `3`, with bound `K`.
private def inst (K : ℕ) : List Bool :=
  bitEncode ((4, [(0, 1), (1, 2)], K) :
    MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet.TriangleFreeIndependentSetInstance)

-- Colors of the endpoints of each edge, the rows `(p, v, j, u)`, the numbers `a` and `b`, and
-- the listed vertices `S`.
private def cert (rs : List (ℕ × ℕ × ℕ × ℕ)) (a b : ℕ) (S : List ℕ) : List Bool :=
  delimit (bitEncode ([(0, 1), (1, 0)] : List (ℕ × ℕ))) ++ (delimit (bitEncode rs) ++
    (delimit (bitEncode a) ++ (delimit (bitEncode b) ++ bitEncode S)))

-- The ordering `0, 1, 2`: vertex `1` is a maximum neighbour of `0`, and each later vertex is its
-- own.
private def good : List (ℕ × ℕ × ℕ × ℕ) := [(0, 0, 1, 1), (1, 1, 1, 1), (2, 2, 2, 2)]

-- The maximum neighbourhood condition quantifies over three rows; its decision instance is
-- larger than the default instance size.
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 400000

-- The verifier accepts exactly when the decoded certificate passes `Good`.
private theorem run (K a b : ℕ) (rs : List (ℕ × ℕ × ℕ × ℕ)) (S : List ℕ) :
    verify (inst K, cert rs a b S) = true ↔
      Good 4 [(0, 1), (1, 2)] K [(0, 1), (1, 0)] rs a b S := by
  have h := check_iff (N := bitEncode 4) (K := bitEncode K) (A := bitEncode a)
    (B := bitEncode b) (bitDecode_bitEncode ([(0, 1), (1, 2)] : List (ℕ × ℕ)))
    (bitDecode_bitEncode ([(0, 1), (1, 0)] : List (ℕ × ℕ))) (bitDecode_bitEncode rs)
    (bitDecode_bitEncode S)
  have e : ∀ m : ℕ, Computability.decodeNat (bitEncode m) = m := fun m =>
    of_decode (bitDecode_bitEncode m)
  simp only [e] at h
  rw [← h]
  simp only [verify, inst, cert, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  simp only [show bitEncode ((4, [(0, 1), (1, 2)], K) : ℕ × List (ℕ × ℕ) × ℕ) =
      delimit (bitEncode 4) ++ (delimit (bitEncode ([(0, 1), (1, 2)] : List (ℕ × ℕ))) ++
        bitEncode K) from rfl, firstFrame_delimit, afterFrame_delimit]

-- `{0, 2}` with the vertex `3` without a row: an independent set of size 3.
example : verify (inst 3, cert good 1 3 [0, 2]) = true := by
  rw [run]
  unfold Good
  simp only [orderingOK_iff, joined_iff, good]
  decide

-- No independent set of size 4 is certified by these numbers.
example : verify (inst 4, cert good 1 3 [0, 2]) = false := by
  rw [Bool.eq_false_iff, ne_eq, run]
  unfold Good
  simp only [orderingOK_iff, joined_iff, good]
  decide

-- The vertices `0` and `1` are adjacent.
example : verify (inst 3, cert good 1 3 [0, 1]) = false := by
  rw [Bool.eq_false_iff, ne_eq, run]
  unfold Good
  simp only [orderingOK_iff, joined_iff, good]
  decide

-- Vertex `0` is not its own maximum neighbour: vertex `2` is a neighbour of its neighbour `1`.
example : verify (inst 3, cert [(0, 0, 0, 0), (1, 1, 1, 1), (2, 2, 2, 2)] 1 3 [0, 2]) = false := by
  rw [Bool.eq_false_iff, ne_eq, run]
  unfold Good
  simp only [orderingOK_iff, joined_iff]
  decide

-- The rows must cover every vertex on an edge.
example : verify (inst 3, cert [(0, 0, 1, 1), (1, 1, 1, 1)] 2 4 [0, 2]) = false := by
  rw [Bool.eq_false_iff, ne_eq, run]
  unfold Good
  simp only [orderingOK_iff, joined_iff]
  decide
