/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionUnitWeightsSatDecPolyManyOneRedMinimumWeightAndOrGraphSolutionUnitWeights
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT to minimum weight and/or graph solution with unit weights
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionUnitWeightsSatDecPolyManyOneRedMinimumWeightAndOrGraphSolutionUnitWeights

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionUnitWeights

private def satisfiable : CNF := [[(0, true), (1, true)], [(0, false)]]

private def contradictory : CNF := [[(0, true), (1, true)], [(0, false)], [(1, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    minimumWeightAndOrGraphSolutionUnitWeightsDec (f (encodeCNF satisfiable)) = true ∧
    minimumWeightAndOrGraphSolutionUnitWeightsDec (f (encodeCNF contradictory)) = false ∧
    minimumWeightAndOrGraphSolutionUnitWeightsDec (f [true, false]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_minimumWeightAndOrGraphSolutionUnitWeights
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  refine ⟨⟨fun v => v == 1, ?_⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  · intro C hC
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨1, true, by simp, rfl⟩
    · exact ⟨0, false, by simp, rfl⟩
  · rintro ⟨σ, hσ⟩
    have forcesFalse (v : ℕ) (hv : [(v, false)] ∈ contradictory) : σ v = false := by
      obtain ⟨x, b, hx, he⟩ := hσ [(v, false)] hv
      simp only [List.mem_singleton, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact he
    have h0 := forcesFalse 0 (by simp [contradictory])
    have h1 := forcesFalse 1 (by simp [contradictory])
    obtain ⟨v, b, hv, he⟩ := hσ [(0, true), (1, true)] (by simp [contradictory])
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

end CSLibExtTest.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionUnitWeightsSatDecPolyManyOneRedMinimumWeightAndOrGraphSolutionUnitWeights
