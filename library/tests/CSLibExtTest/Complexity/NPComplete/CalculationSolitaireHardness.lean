/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CalculationSolitaireHardness
import CSLibExt.Complexity.NPComplete.CalculationSolitaireCalculationSolitaireMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to generalized calculation solitaire -/

namespace MetaMathlibExt.Complexity.NPComplete.CalculationSolitaire

open MetaMathlibExt.BitstringEncoding Cslib.CookLevin Cslib.Complexity.Karp
open Cslib.Complexity.DenseSAT.ToBinary
open GraphColoring (GraphColoringInstance)

-- Membership in NP and the reduction from SAT together give NP-completeness.
example : Cslib.Complexity.NPComplete calculationSolitaireDec :=
  Cslib.Complexity.NPComplete.mk calculationSolitaire_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_calculationSolitaire)

-- One polynomial-time map distinguishes the empty conjunction, an empty clause and a bit string
-- that encodes no formula.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    calculationSolitaireDec (f (encodeCNF [])) = true ∧
    calculationSolitaireDec (f (encodeCNF [[]])) = false ∧
    calculationSolitaireDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_calculationSolitaire
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by rfl)

-- Without edges all seven foundations are complete, and `11` is the least prime above seven.
example : fromGraph (3, [], 3) =
    (11, List.replicate 7 11, List.replicate 7 [], []) := by
  decide +kernel

-- The two ends of a single edge get different colors, so all cards can be played.
example : calculationSolitaireDec (bitEncode (fromGraph (2, [(0, 1)], 3))) = true := by
  rw [fromGraph_correct (by unfold GraphColoring.WellFormed; decide)]
  simp only [GraphColoring.graphColoringDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold GraphColoring.WellFormed; decide, ?_⟩
  change (edgeGraph 2 [(0, 1)]).Colorable 3
  rw [colorable_iff_exists_colProper (by decide)]
  exact ⟨fun v => if v = 0 then 0 else 1, by unfold ColProper; decide⟩

-- The complete graph on four vertices has no proper coloring, so its cards cannot all be played,
-- although they form a complete deck.
example : WellFormed (fromGraph (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 3)) ∧
    calculationSolitaireDec (bitEncode (fromGraph
      (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 3))) = false := by
  refine ⟨(deal_correct (by decide)).1, ?_⟩
  rw [fromGraph_correct (by unfold GraphColoring.WellFormed; decide), Bool.eq_false_iff]
  simp only [GraphColoring.graphColoringDec, bitDecode_bitEncode, ne_eq, decide_eq_true_eq, not_and]
  exact fun _ => not_colorable_noCol

end MetaMathlibExt.Complexity.NPComplete.CalculationSolitaire
