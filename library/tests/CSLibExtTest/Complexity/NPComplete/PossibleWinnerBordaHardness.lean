/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PossibleWinnerBordaHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to POSSIBLE WINNER for Borda -/

namespace MetaMathlibExt.Complexity.NPComplete.PossibleWinnerBorda

open MetaMathlibExt.BitstringEncoding
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary Cslib.Complexity.Karp

-- The decision problem accepts the election of a graph exactly when the graph is 3-colorable.
private theorem dec_graphElection {u : List Bool} {es : List (ℕ × ℕ)} (hu : 0 < u.length)
    (hb : ∀ e ∈ es, e.1 < u.length ∧ e.2 < u.length) :
    possibleWinnerBordaDec (bitEncode (graphElection (u, es))) = true ↔
      ∃ f, ColProper f es := by
  simp only [possibleWinnerBordaDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right (graphElection_wellFormed _), graphElection_feasible_iff hu hb]

-- One edge: 2 selectors, 3 clauses, 10 fillers and `0`, with two voters for each of 6 options.
example : (graphElection ([true, true], [(0, 1)])).1.length = 16 ∧
    (graphElection ([true, true], [(0, 1)])).2.1.length = 12 := by decide

-- Color `1` of vertex `0` meets the clause `4` only. The open voter of this option ranks the clause
-- `3` before the selector `1`, and compares the selector neither with the clause `4` nor with the
-- filler `6`.
example : [3, 4, 5].map (fun a => edgeMet 2 [(0, 1)] a 0 1) = [false, true, false] := by decide

example : (3, 1) ∈ vote 2 3 10 (edgeMet 2 [(0, 1)]) (0, 1, false) ∧
    (4, 1) ∉ vote 2 3 10 (edgeMet 2 [(0, 1)]) (0, 1, false) ∧
    (1, 4) ∉ vote 2 3 10 (edgeMet 2 [(0, 1)]) (0, 1, false) ∧
    (1, 6) ∉ vote 2 3 10 (edgeMet 2 [(0, 1)]) (0, 1, false) := by
  simp only [mem_vote]
  decide

-- The closed voter ranks the selector before `0`, and `0` before the filler.
example : (1, 0) ∈ vote 2 3 10 (edgeMet 2 [(0, 1)]) (0, 1, true) ∧
    (0, 6) ∈ vote 2 3 10 (edgeMet 2 [(0, 1)]) (0, 1, true) := by
  simp only [mem_vote]
  decide

-- A graph without edges, one edge and a triangle are 3-colorable.
example : possibleWinnerBordaDec (bitEncode (graphElection ([true], []))) = true :=
  (dec_graphElection (by decide) (by decide)).mpr ⟨fun _ => 0, by unfold ColProper; decide⟩

example : possibleWinnerBordaDec (bitEncode (graphElection ([true, true], [(0, 1)]))) = true :=
  (dec_graphElection (by decide) (by decide)).mpr
    ⟨fun v => if v = 0 then 0 else 1, by unfold ColProper; decide⟩

example : possibleWinnerBordaDec
    (bitEncode (graphElection ([true, true, true], [(0, 1), (1, 2), (0, 2)]))) = true :=
  (dec_graphElection (by decide) (by decide)).mpr
    ⟨fun v => if v = 0 then 0 else if v = 1 then 1 else 2, by unfold ColProper; decide⟩

-- A loop and the complete graph on four vertices are not.
example : possibleWinnerBordaDec (bitEncode (graphElection ([true], [(0, 0)]))) = false := by
  rw [Bool.eq_false_iff, ne_eq, dec_graphElection (by decide) (by decide)]
  exact fun ⟨f, hf⟩ => hf (0, 0) (by decide) rfl

example : possibleWinnerBordaDec (bitEncode (graphElection ([true, true, true, true],
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]))) = false := by
  rw [Bool.eq_false_iff, ne_eq, dec_graphElection (by decide) (by decide)]
  rintro ⟨f, hf⟩
  have key : ∀ a b c d : Fin 3, ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by decide
  exact key (f 0) (f 1) (f 2) (f 3) ⟨hf (0, 1) (by decide), hf (0, 2) (by decide),
    hf (0, 3) (by decide), hf (1, 2) (by decide), hf (1, 3) (by decide), hf (2, 3) (by decide)⟩

-- One polynomial-time map accepts the empty formula and rejects the empty clause and a bit string
-- that encodes no formula.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    possibleWinnerBordaDec (f (encodeCNF [])) = true ∧
    possibleWinnerBordaDec (f (encodeCNF [[]])) = false ∧
    possibleWinnerBordaDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_possibleWinnerBorda
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.PossibleWinnerBorda
