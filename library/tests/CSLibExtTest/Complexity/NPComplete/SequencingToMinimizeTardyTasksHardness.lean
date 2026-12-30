/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SequencingToMinimizeTardyTasksHardness
import CSLibExt.Complexity.NPComplete.SequencingToMinimizeTardyTasksMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueComplete

/-! # Tests for the CLIQUE reduction to sequencing with a bound on tardy tasks -/

namespace CSLibExtTest.Complexity.NPComplete.SequencingToMinimizeTardyTasksHardness

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeTardyTasks

-- The two parts of NP-completeness use the same decision problem.
example : NPComplete sequencingToMinimizeTardyTasksDec :=
  ⟨sequencingToMinimizeTardyTasks_mem_NP, NPHard.of_polyManyOneRed cliqueDec_npHard
    cliqueDec_polyManyOneRed_sequencingToMinimizeTardyTasks⟩

-- One reduction must distinguish the empty clique from a one-vertex request on the
-- empty graph, and a valid two-vertex clique from an instance missing its adjacency bit.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    sequencingToMinimizeTardyTasksDec (f (encodeKG 0 0 [])) = true ∧
    sequencingToMinimizeTardyTasksDec (f noKG) = false ∧
    sequencingToMinimizeTardyTasksDec (f (encodeKG 2 2 [true])) = true ∧
    sequencingToMinimizeTardyTasksDec (f (encodeKG 2 2 [])) = false ∧
    sequencingToMinimizeTardyTasksDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := cliqueDec_polyManyOneRed_sequencingToMinimizeTardyTasks
  refine ⟨f, hf, ?_, (h noKG).symm.trans cliqueDec_noKG, ?_, ?_, ?_⟩
  · rw [← h, cliqueDec, kgDec_encodeKG_eq_true]
    exact ⟨rfl, ∅, by simp [SimpleGraph.isNClique_iff]⟩
  · rw [← h, cliqueDec, kgDec_encodeKG_eq_true]
    refine ⟨by decide, Finset.univ, ?_⟩
    rw [SimpleGraph.isNClique_iff]
    refine ⟨fun a _ b _ hab => ⟨hab, ?_⟩, by simp⟩
    have hbit : ∀ a b : Fin 2, a ≠ b → adjBits 2 [true] a b = true := by decide
    exact hbit a b hab
  · rw [← h, Bool.eq_false_iff, ne_eq, cliqueDec, kgDec_encodeKG_eq_true]
    exact fun h => (by decide : ([] : List Bool).length ≠ (pairs 2).length) h.1
  · rw [← h, cliqueDec]
    exact kgDec_of_decodeKG_eq_none (by rfl)

end CSLibExtTest.Complexity.NPComplete.SequencingToMinimizeTardyTasksHardness
