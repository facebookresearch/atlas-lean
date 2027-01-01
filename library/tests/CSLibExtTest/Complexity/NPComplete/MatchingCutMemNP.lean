/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MatchingCutMemNP

/-!
# MATCHING CUT NP membership tests

The tests run the raw check of the membership proof on encoded instances and certificates. On the
four-cycle through `0, 2, 1, 3`, a red side whose two cut edges are disjoint passes; a red side
whose cut edges meet, a blue vertex that is also listed as red, and a red list that names no vertex
of the graph fail. On the complete graph on `0, 1, 2, 3` with the isolated vertex `4`, the
certificate with the four clique vertices red and `4` blue passes, also with the vertex count
spelled a second way. An edge listed in both orders fails. For the complete graph with the
isolated vertex, `check_sound` on the passing certificate gives a well-formed instance with a
decomposition, and the verifier rejects every bit string as a certificate for the complete graph
on four vertices alone.
-/

namespace CSLibExtTest.Complexity.NPComplete.MatchingCutMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MatchingCut

-- The four-cycle through `0, 2, 1, 3` and back to `0`.
private abbrev fourCycle : MatchingCutInstance := (4, [(0, 2), (2, 1), (1, 3), (3, 0)])

-- Red `{0, 2}`, blue vertex `1`: the edges `2 1` and `3 0` cross and share no vertex. Red `{0}`:
-- the crossing edges `0 2` and `3 0` both end at `0`.
example : checkRaw (bitEncode fourCycle) (bitEncode ((1, [0, 2]) : ℕ × List ℕ)) = true ∧
    checkRaw (bitEncode fourCycle) (bitEncode ((1, [0]) : ℕ × List ℕ)) = false := by
  decide

-- First the vertex `2` is named blue but listed red; then the red list names no vertex below `4`.
example : checkRaw (bitEncode fourCycle) (bitEncode ((2, [0, 2]) : ℕ × List ℕ)) = false ∧
    checkRaw (bitEncode fourCycle) (bitEncode ((0, [7]) : ℕ × List ℕ)) = false := by
  decide

-- The complete graph on `0, 1, 2, 3`, its edges listed by perfect matchings, plus the vertex `4`,
-- which no edge meets.
private abbrev completeFourPlus : MatchingCutInstance :=
  (5, [(0, 3), (1, 2), (0, 1), (2, 3), (0, 2), (1, 3)])

-- The four clique vertices red and `4` blue: no edge crosses.
example :
    checkRaw (bitEncode completeFourPlus) (bitEncode ((4, [2, 0, 3, 1]) : ℕ × List ℕ)) = true := by
  decide

-- `[true, false]` also spells `5`, whose canonical form is `[true, false, true]`: the bit string
-- decodes to the same instance, and the raw check reads it the same way.
example : bitDecode (α := MatchingCutInstance)
      (delimit [true, false] ++ bitEncode completeFourPlus.2) = some completeFourPlus ∧
    checkRaw (delimit [true, false] ++ bitEncode completeFourPlus.2)
      (bitEncode ((4, [2, 0, 3, 1]) : ℕ × List ℕ)) = true := by
  decide

-- The edge `1 2` listed in both orders: GRAPH COLORING's check rejects the edge list.
example : checkRaw (bitEncode ((3, [(1, 2), (2, 1)]) : MatchingCutInstance))
    (bitEncode ((0, [1]) : ℕ × List ℕ)) = false := by
  decide

-- Soundness turns the passing certificate into a well-formed instance with a decomposition.
example : WellFormed completeFourPlus ∧ MatchingCutFeasible completeFourPlus :=
  check_sound (c := (4, [2, 0, 3, 1])) (by decide)

-- The complete graph on four vertices alone.
private abbrev completeFour : MatchingCutInstance :=
  (4, [(0, 3), (1, 2), (0, 1), (2, 3), (0, 2), (1, 3)])

-- The graph of an instance is Mathlib's `SimpleGraph.fromRel` of edge membership, so Mathlib's
-- instance for `fromRel` decides its adjacency.
private instance instDecidableRelAdjCompleteFour : DecidableRel (Graph completeFour).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel
    fun i j : Fin 4 => ((i : ℕ), (j : ℕ)) ∈ completeFour.2).Adj)

-- No certificate passes the verifier, whether or not it decodes: a passing one would, by
-- soundness, give a decomposition, and every coloring of the complete graph with both colors puts
-- two neighbors of some vertex on its other side.
example (w : List Bool) : verify (bitEncode completeFour, w) = false := by
  have hnone : ¬ MatchingCutFeasible completeFour := by
    unfold MatchingCutFeasible IsDecomposition
    decide
  cases hw : bitDecode (α := ℕ × List ℕ) w with
  | none => exact verify_of_decode_none_right hw _
  | some c =>
    rw [verify_of_decode (bitDecode_bitEncode completeFour) hw]
    exact Bool.eq_false_iff.2 fun h => hnone (check_sound h).2

end CSLibExtTest.Complexity.NPComplete.MatchingCutMemNP
