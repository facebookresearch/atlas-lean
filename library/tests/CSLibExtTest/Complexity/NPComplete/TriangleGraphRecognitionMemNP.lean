/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import all CSLibExt.Complexity.NPComplete.TriangleGraphRecognitionMemNP

/-! # Tests for recognition of triangle graphs -/

namespace MetaMathlibExt.Complexity.NPComplete.TriangleGraphRecognition

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop (decode_pair_fields)

example : triangleGraphRecognitionDec ∈ Cslib.Complexity.NP := triangleGraphRecognition_mem_NP

private def check (n : ℕ) (es : List (ℕ × ℕ)) (rs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) :=
  verify (bitEncode (n, es), bitEncode rs)

-- Rewrite the opaque distinct-pairs test by its public specification, then run the other checks.
local macro "decide_check" : tactic => `(tactic|
  (simp only [check, verify, simple, BanksWinner.nodupRaw_pair
    (decode_pair_fields (bitDecode_bitEncode ((_, _) : TriangleGraphRecognitionInstance))).2]
   decide))

-- Two segments crossing strictly between the lines; the other vertices need no rows.
private def crossing : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 1, 1), (1, 1, 1, 0, 0)]

example : check 1024 [(1, 0)] crossing = true := by decide_check
example : check 2 [] crossing = false := by decide_check
example : check 2 [(0, 1), (1, 0)] crossing = false := by decide_check
example : check 2 [(0, 1), (0, 1)] crossing = false := by decide_check
example : check 1 [(0, 1)] crossing = false := by decide_check
example : check 2 [(0, 0)] crossing = false := by decide_check

-- A second row for vertex 0 cannot contradict the first row's intersection with vertex 1.
example : check 2 [(0, 1)] [(0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 1, 1, 1, 1)] = false := by
  decide_check

-- A noncanonical input label `[false]` and a canonical certificate label both denote 2.
example : verify (delimit (bitEncode (3 : ℕ)) ++ delimit (delimit [false]),
    bitEncode ([(0, 0, 0, 1, 1), (2, 1, 1, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ × ℕ))) = true := by
  have hx : bitDecode (α := TriangleGraphRecognitionInstance)
      (delimit (bitEncode (3 : ℕ)) ++ delimit (delimit [false])) = some (3, [(2, 0)]) := by decide
  simp only [verify, simple, BanksWinner.nodupRaw_pair (decode_pair_fields hx).2]
  decide

-- Opposite apex lines, touching at one top endpoint.
example : check 2 [(0, 1)] [(0, 0, 1, 0, 0), (1, 1, 1, 1, 2)] = true := by decide_check
-- Neither side of the first trapezoid is a point.
example : check 2 [(0, 1)] [(0, 0, 1, 0, 1), (1, 1, 1, 1, 2)] = false := by decide_check
-- An edge cannot be certified by disjoint segments or by omitting an endpoint.
example : check 2 [(0, 1)] [(0, 0, 0, 0, 0), (1, 1, 1, 1, 1)] = false := by decide_check
example : check 2 [(0, 1)] [(0, 0, 0, 0, 0)] = false := by decide_check
example : check 0 [] [] = true := by decide_check
example : verify ([true], []) = false := by decide
example : verify (bitEncode ((0, []) : TriangleGraphRecognitionInstance), [true]) = false := by
  rw [verify, Bool.and_eq_false_iff]
  exact Or.inr (by decide)

end MetaMathlibExt.Complexity.NPComplete.TriangleGraphRecognition
