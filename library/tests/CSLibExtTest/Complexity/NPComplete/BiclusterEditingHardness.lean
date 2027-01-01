/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BiclusterEditingHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the VERTEX COVER gadget and the reduction from SAT -/

namespace CSLibExtTest.Complexity.NPComplete.BiclusterEditingHardness

open MetaMathlibExt.Complexity.NPComplete.BiclusterEditing
open Cslib.CookLevin Cslib.Complexity.Karp Cslib.Complexity.DenseSAT.ToBinary

-- No private or edge rows, and a zero budget.
example : target 0 0 [] = (0, 0, [], 0) := by decide

-- One ordinary column and its private mate. The last row is empty.
example : target 1 0 [] = (4, 2, [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1)], 1) := by
  decide

-- On two vertices with one edge, five edits pay only the baseline. Six suffice.
example : ¬ BiclusterEditingFeasible (target 2 0 [(0, 1)]) := by
  rw [feasible_target _ _ _ (by decide)]
  rintro ⟨S, hs, hc⟩
  have := hc 0 1 (by decide)
  simp [Finset.card_eq_zero.mp hs] at this

example : BiclusterEditingFeasible (target 2 1 [(0, 1)]) := by
  rw [feasible_target _ _ _ (by decide)]
  exact ⟨{1}, rfl, by unfold Covers; decide⟩

-- An oversize cover request must not become a yes-instance by increasing the budget.
example : convertGraph noKG = [] := by decide

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    biclusterEditingDec (f (encodeCNF [])) = true ∧
    biclusterEditingDec (f (encodeCNF [[]])) = false ∧ biclusterEditingDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_biclusterEditing
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.BiclusterEditingHardness
