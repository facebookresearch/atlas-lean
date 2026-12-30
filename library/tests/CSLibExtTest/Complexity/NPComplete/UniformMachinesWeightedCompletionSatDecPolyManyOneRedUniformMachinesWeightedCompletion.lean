/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UniformMachinesWeightedCompletionSatDecPolyManyOneRedUniformMachinesWeightedCompletion

import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the SAT reduction to uniform-machine weighted completion scheduling -/

namespace CSLibExtTest.Complexity.NPComplete
namespace UniformMachinesWeightedCompletionSatDecPolyManyOneRedUniformMachinesWeightedCompletion

open MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedCompletion
open Cslib.CookLevin Cslib.Complexity

-- The two-machine case preserves a satisfiable clause and a contradictory pair of clauses.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    uniformMachinesWeightedCompletionDec 2 (f (encodeCNF [[(0, true)]])) = true ∧
    uniformMachinesWeightedCompletionDec 2
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_uniformMachinesWeightedCompletion 2 (by decide)
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← he, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← he, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (DenseSAT.ToBinary.satDec_encodeCNF _).mp h
    obtain ⟨x, b, hmem, h₁⟩ := hv [(0, true)] (by simp)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hmem)
    obtain ⟨x, b, hmem, h₂⟩ := hv [(0, false)] (by simp)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hmem)
    exact Bool.noConfusion (h₁.symm.trans h₂)

-- Five machines exercise the slow-machine extension on every encoded CNF formula.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ φ : CNF,
    uniformMachinesWeightedCompletionDec 5 (f (encodeCNF φ)) = true ↔ CNFSat φ := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_uniformMachinesWeightedCompletion 5 (by decide)
  exact ⟨f, hf, fun φ => by rw [← he, DenseSAT.ToBinary.satDec_encodeCNF]⟩

end UniformMachinesWeightedCompletionSatDecPolyManyOneRedUniformMachinesWeightedCompletion
end CSLibExtTest.Complexity.NPComplete
