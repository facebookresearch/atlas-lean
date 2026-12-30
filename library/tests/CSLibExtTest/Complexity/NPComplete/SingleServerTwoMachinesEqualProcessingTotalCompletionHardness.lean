/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletionHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Set.Disjoint

/-! # Tests for single-server scheduling with equal processing times and total completion time -/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletion

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

/-- A single polynomial-time map preserves a satisfiable unit clause, contradictory unit clauses,
and a truncated input. -/
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    singleServerTwoMachinesEqualProcessingTotalCompletionDec (f (encodeCNF [[(0, true)]])) = true ∧
    singleServerTwoMachinesEqualProcessingTotalCompletionDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    singleServerTwoMachinesEqualProcessingTotalCompletionDec (f [true]) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_singleServerTwoMachinesEqualProcessingTotalCompletion
  refine ⟨f, hp, ?_⟩
  rw [← hf, ← hf, ← hf, satDec_encodeCNF, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  refine ⟨⟨fun _ => true, ?_⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨0, true, by simp, rfl⟩
  · rintro ⟨v, hv⟩
    have ht := hv [(0, true)] (by simp)
    have hf' := hv [(0, false)] (by simp)
    simp at ht hf'
    simp [ht] at hf'

/-- The empty PARTITION input gives two padding pairs and the final test pair. Swapping the
first pair makes the two final setups touch at time 25, with total completion time 144. -/
example : SingleServerTwoMachinesEqualProcessingTotalCompletionFeasible
    (6, [1, 2, 3, 3, 4, 6, 6], 144) := by
  refine ⟨![0, 0, 1, 1, 0, 1, 0], ![0, 7, 1, 10, 15, 19, 25], ?_, by decide⟩
  simp only [SingleServerTwoMachinesEqualSetupMakespan.IsSingleServerSchedule,
    ← Finset.disjoint_coe, Finset.coe_Ico, Set.Ico_disjoint_Ico]
  decide

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletion
