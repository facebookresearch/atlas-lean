/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TardyTasksUnitChainsHardness
import CSLibExt.Complexity.NPComplete.TardyTasksUnitChainsMemNP
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests for the SAT reduction to unit tasks with chain precedences -/

namespace CSLibExtTest.Complexity.NPComplete.TardyTasksUnitChainsHardness

open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.TardyTasksUnitChains

-- With membership in NP, the reduction makes the problem NP-complete.
example : NPComplete tardyTasksUnitChainsDec :=
  ⟨tardyTasksUnitChains_mem_NP, NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_tardyTasksUnitChains⟩

-- With no vertices, only the chain that is never selected is left.
example : fromGraph 0 0 [] = ([2, 1], [(0, 1)], 1) := by decide

-- Select one of two vertices: three chains of three fillers and two check tasks. The last check
-- task of both vertices is due one time unit earlier when they are not adjacent.
example : (fromGraph 1 2 [true]).1 = [20, 20, 20, 5, 6, 20, 20, 20, 5, 6, 20, 20, 20, 1, 1] ∧
    (fromGraph 1 2 [false]).1 = [20, 20, 20, 5, 5, 20, 20, 20, 5, 5, 20, 20, 20, 1, 1] := by
  decide

-- One polynomial-time map sends a satisfiable formula to a yes-instance, and two complementary
-- unit clauses, an empty clause and a string that encodes no formula to no-instances.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    tardyTasksUnitChainsDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    tardyTasksUnitChainsDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    tardyTasksUnitChainsDec (f (encodeCNF [[]])) = false ∧
    tardyTasksUnitChainsDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_tardyTasksUnitChains
  refine ⟨f, hf, ?_⟩
  simp only [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  exact ⟨⟨fun _ => true, by simp⟩, by simp [CNFSat], by simp [CNFSat],
    by simp [satDec_of_decodeCNF_eq_none (x := []) rfl]⟩

end CSLibExtTest.Complexity.NPComplete.TardyTasksUnitChainsHardness
