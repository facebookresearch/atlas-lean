/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletionSatDecPolyManyOneRedBoundedParallelBatchingReleaseCompletion

/-!
# Decision preservation on concrete SAT inputs

The same polynomial-time map sends a satisfiable formula to a feasible batching instance and
rejects an unsatisfiable formula and a bit string without a CNF encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletion

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletion

private def satisfiable : CNF := [[(0, true)], [(0, false), (1, true)]]

private def contradictory : CNF := [[(0, true)], [(1, true)], [(0, false), (1, false)]]

private theorem satisfiable_sat : CNFSat satisfiable := by
  refine ⟨fun _ => true, fun C hC => ?_⟩
  simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact ⟨0, true, by simp, rfl⟩
  · exact ⟨1, true, by simp, rfl⟩

private theorem contradictory_unsat : ¬ CNFSat contradictory := by
  rintro ⟨v, hv⟩
  have hv₀ := hv [(0, true)] (by simp [contradictory])
  have hv₁ := hv [(1, true)] (by simp [contradictory])
  have hv₂ := hv [(0, false), (1, false)] (by simp [contradictory])
  obtain ⟨a, p, ha, hpa⟩ := hv₀
  obtain ⟨b, q, hb, hqb⟩ := hv₁
  obtain ⟨c, r, hc, hrc⟩ := hv₂
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha hb hc
  grind

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    boundedParallelBatchingReleaseCompletionDec (f (encodeCNF satisfiable)) = true ∧
    boundedParallelBatchingReleaseCompletionDec (f (encodeCNF contradictory)) = false ∧
    boundedParallelBatchingReleaseCompletionDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_boundedParallelBatchingReleaseCompletion
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · exact (h _).symm.trans ((satDec_encodeCNF _).mpr satisfiable_sat)
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    exact contradictory_unsat
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletion
