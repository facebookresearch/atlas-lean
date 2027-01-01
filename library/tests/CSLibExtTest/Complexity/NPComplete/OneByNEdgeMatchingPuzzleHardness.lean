/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzleHardness
import CSLibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzleMemNP
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# 1 × n EDGE-MATCHING PUZZLE hardness tests

The tiles of a small formula, the formulas whose tiles fill a strip, the instances of
MONOTONE 3-SAT that the reduction rejects as malformed, and the answers that one map preserves.
-/

namespace CSLibExtTest.Complexity.NPComplete.OneByNEdgeMatchingPuzzleHardness

open MetaMathlibExt.BitstringEncoding Cslib.Complexity Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzle
open MetaMathlibExt.Complexity.NPComplete.EdgeMatchingPuzzle (EdgeMatchingPuzzleFeasible)
open MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat (monotoneThreeSatDec)

/-! ### The tiles of a formula -/

-- The tiles `(top, right, bottom, left)` of `(x ∨ ¬x) ∧ ¬x`: four for the route through the three
-- occurrences of `x`, one for each clause, and one for each end. The clauses have the colors `3`
-- and `5`, and the occurrences the colors `4`, `6` and `8`.
example : puzzle [[(5, true), (5, false)], [(5, false)]] =
    [(4, 3, 0, 0), (3, 6, 4, 3), (5, 8, 3, 6), (0, 0, 5, 8), (3, 3, 3, 3), (5, 5, 5, 5),
      (0, 0, 1, 1), (2, 2, 0, 0)] := by
  decide

-- Each variable has one stretch of the route, whatever the number and order of its occurrences.
example : (vars [[(3, true), (7, false)], [(7, true), (3, true), (3, false)]]).Perm [3, 7] := by
  decide

/-! ### Satisfiable formulas and strips -/

-- The tiles of `(x ∨ ¬x) ∧ ¬x` fill a strip.
example : EdgeMatchingPuzzleFeasible
    (strip (puzzle [[(5, true), (5, false)], [(5, false)]])) :=
  complete ⟨fun _ => false, by simp⟩

-- Those of `x ∧ ¬x` do not: `x` has one value on both of its occurrences.
example : ¬ EdgeMatchingPuzzleFeasible (strip (puzzle [[(5, true)], [(5, false)]])) := by
  intro h
  obtain ⟨v, hv⟩ := sound h
  simp at hv

-- The empty formula gives the two end tiles, which fill a strip; a formula with an empty clause
-- gives no strip.
example : EdgeMatchingPuzzleFeasible (strip (puzzle [])) := complete ⟨fun _ => true, by simp⟩

example : ¬ EdgeMatchingPuzzleFeasible (strip (puzzle [[]])) := by
  intro h
  obtain ⟨v, hv⟩ := sound h
  simp at hv

/-! ### Malformed instances -/

-- One positive and one negative clause on two variables pass the check. A clause of two literals,
-- a variable that is not below the number of variables and a clause of mixed polarity do not.
example : check (2, [[(0, true), (1, true), (1, true)], [(0, false), (0, false), (1, false)]]) ∧
    ¬ check (2, [[(0, true), (1, true)]]) ∧
    ¬ check (1, [[(0, true), (1, true), (1, true)]]) ∧
    ¬ check (2, [[(0, true), (1, false), (1, true)]]) := by
  decide

-- The map answers as MONOTONE 3-SAT does on a satisfiable instance, on the same formula declared
-- with too few variables, and on a bit string that does not decode.
example : oneByNEdgeMatchingPuzzleDec
      (bitEncode (reduce (bitEncode (2, [[(0, true), (1, true), (1, true)]])))) = true ∧
    oneByNEdgeMatchingPuzzleDec
      (bitEncode (reduce (bitEncode (1, [[(0, true), (1, true), (1, true)]])))) = false ∧
    oneByNEdgeMatchingPuzzleDec (bitEncode (reduce [true])) = false := by
  classical
  have hw : ∀ i, monotoneThreeSatDec (bitEncode i) = true ↔ check i = true ∧
      MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat.MonotoneThreeSatFeasible i := by
    intro i
    simp [monotoneThreeSatDec, check_iff]
  simp only [← reduce_correct, Bool.eq_false_iff, ne_eq, hw]
  refine ⟨⟨by decide, (feasible_iff ((check_iff _).mp (by decide))).mpr
    ⟨fun _ => true, by simp⟩⟩, fun h => absurd h.1 (by decide), ?_⟩
  have hd : bitDecode (α := ℕ × Cslib.Logic.LegacyPL.CNF) [true] = none := by decide
  simp [monotoneThreeSatDec, hd]

/-! ### The reduction from SAT -/

-- One polynomial-time map sends the empty formula to a yes-instance, and the formula with one
-- empty clause and the empty bit string, which encodes no formula, to no-instances.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    oneByNEdgeMatchingPuzzleDec (f (encodeCNF [])) = true ∧
    oneByNEdgeMatchingPuzzleDec (f (encodeCNF [[]])) = false ∧
    oneByNEdgeMatchingPuzzleDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_oneByNEdgeMatchingPuzzle
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    exact fun ⟨v, hv⟩ => by simp at hv
  · exact satDec_of_decodeCNF_eq_none (by decide)

-- 1 × n EDGE-MATCHING PUZZLE is NP-complete.
example : NPComplete oneByNEdgeMatchingPuzzleDec :=
  NPComplete.mk oneByNEdgeMatchingPuzzle_mem_NP
    (NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_oneByNEdgeMatchingPuzzle)

end CSLibExtTest.Complexity.NPComplete.OneByNEdgeMatchingPuzzleHardness
