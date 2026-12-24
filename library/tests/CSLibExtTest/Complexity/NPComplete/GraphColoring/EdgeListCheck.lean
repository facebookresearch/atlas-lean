/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphColoring.EdgeListCheck

/-!
# Checking edge lists with the GRAPH COLORING verifier: tests

The tests decode the instance with one color per vertex of two encoded triples with different
third fields, let GRAPH COLORING accept a well-formed triangle with as many colors as vertices and
with more, reject an edge listed in both orientations under every certificate, and test edges of
an encoded list against two vertices, one of them written in a non-canonical binary form.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphColoring.EdgeListCheck

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.GraphColoring
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.EdgeListCheck
open Cslib.Complexity.PolynomialEncoding.FrameLoop (anyF)

-- The third field is replaced by the vertex count, whatever its type.
example : bitDecode (α := GraphColoringInstance)
    (oneColorPerVertex (bitEncode ((3, [(0, 1)], 7) : ℕ × List (ℕ × ℕ) × ℕ))) =
      some (3, [(0, 1)], 3) :=
  bitDecode_oneColorPerVertex (bitDecode_bitEncode _)

example : bitDecode (α := GraphColoringInstance)
    (oneColorPerVertex (bitEncode ((4, [(1, 2), (2, 3)], [5, 6], true) :
      ℕ × List (ℕ × ℕ) × List ℕ × Bool))) = some (4, [(1, 2), (2, 3)], 4) :=
  bitDecode_oneColorPerVertex (bitDecode_bitEncode _)

-- On a decodable instance the map at most doubles the length.
example : (oneColorPerVertex (bitEncode ((3, [(0, 1)], 7) : ℕ × List (ℕ × ℕ) × ℕ))).length ≤
    2 * (bitEncode ((3, [(0, 1)], 7) : ℕ × List (ℕ × ℕ) × ℕ)).length :=
  length_oneColorPerVertex_le_of_decode (bitDecode_bitEncode _)

-- A triangle is well formed, so GRAPH COLORING accepts it with three colors and with five.
private abbrev triangle : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 2)]

example : graphColoringDec (bitEncode ((3, triangle, 3) : GraphColoringInstance)) = true :=
  (graphColoringDec_iff_wellFormed (bitDecode_bitEncode _) le_rfl).mpr
    (by unfold WellFormed; decide)

example : graphColoringDec (bitEncode ((3, triangle, 5) : GraphColoringInstance)) = true :=
  (graphColoringDec_iff_wellFormed (bitDecode_bitEncode _) (by norm_num)).mpr
    (by unfold WellFormed; decide)

-- An edge listed in both orientations is not well formed, so no certificate passes.
private abbrev both : GraphColoringInstance := (2, [(0, 1), (1, 0)], 2)

example : graphColoringDec (bitEncode both) = false := by
  have h := graphColoringDec_iff_wellFormed (bitDecode_bitEncode both) le_rfl
  have hw : ¬ WellFormed both := by unfold WellFormed; decide
  cases hd : graphColoringDec (bitEncode both) with
  | false => rfl
  | true => exact absurd (h.mp hd) hw

example (w : List Bool) : Verification.gcCheck (bitEncode both) w = false := by
  have hw : ¬ WellFormed both := by unfold WellFormed; decide
  cases hc : Verification.gcCheck (bitEncode both) w with
  | false => rfl
  | true => exact absurd (wellFormed_of_gcCheck (bitDecode_bitEncode both) hc) hw

-- The edge `(0, 1)` joins `1` and `0`, in the other orientation.
example : anyF joinsRaw (delimit (bitEncode (1 : ℕ)) ++ bitEncode (0 : ℕ))
    (bitEncode ([(0, 1)] : List (ℕ × ℕ))) = true := by
  rw [anyF_joinsRaw (bitDecode_bitEncode _)]
  decide

-- `[false]` is a non-canonical form of `2`: the edge `(1, 2)` joins it and `1`, and the edge
-- `(1, 3)` does not.
example : anyF joinsRaw (delimit [false] ++ [true]) (bitEncode ([(1, 2)] : List (ℕ × ℕ))) =
    true := by
  rw [anyF_joinsRaw (bitDecode_bitEncode _)]
  decide

example : anyF joinsRaw (delimit [false] ++ [true]) (bitEncode ([(1, 3)] : List (ℕ × ℕ))) =
    false := by
  rw [anyF_joinsRaw (bitDecode_bitEncode _)]
  decide

end CSLibExtTest.Complexity.NPComplete.GraphColoring.EdgeListCheck
