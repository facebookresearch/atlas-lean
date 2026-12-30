/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedBHardness

/-!
# SAT reduces to BOUNDED COMPONENT SPANNING FOREST with unit weights: preserved answers

The reduction at the smallest bound, and its answers on three inputs for every bound `B ≥ 3`.
-/

namespace CSLibExtTest.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedBHardness

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedB

example : Cslib.Complexity.PolyManyOneRed satDec (boundedComponentSpanningForestUnitWeightsDec 3) :=
  satDec_polyManyOneRed_boundedComponentSpanningForestUnitWeightsFixedB 3 le_rfl

-- One map sends the formula with no clauses to a yes-instance, and the formula with one empty
-- clause and the empty bit string, which encodes no formula, to no-instances.
example (B : ℕ) (hB : 3 ≤ B) : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    boundedComponentSpanningForestUnitWeightsDec B (f (encodeCNF [])) = true ∧
    boundedComponentSpanningForestUnitWeightsDec B (f (encodeCNF [[]])) = false ∧
    boundedComponentSpanningForestUnitWeightsDec B (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_boundedComponentSpanningForestUnitWeightsFixedB B hB
  have yes : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => true, by simp⟩
  have no : encodeCNF [[]] ∉ SATLang := by
    rintro ⟨φ, he, v, hv⟩
    rw [encodeCNF_injective he] at hv
    simpa using hv [] (by simp)
  have undecodable : [] ∉ SATLang := by
    rintro ⟨φ, he, -⟩
    simp [encodeCNF] at he
  refine ⟨f, hf, ?_⟩
  simp only [← h, satDec, yes, no, undecodable, ↓reduceIte, and_self]

end CSLibExtTest.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedBHardness
