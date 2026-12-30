/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChainsUnitTaskTardinessHardness

/-!
# Tests for the reduction to total tardiness with chains and unit processing times
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitTaskTardiness

open Cslib.CookLevin

-- The reduction goes from SAT to the scheduling problem.
example : Cslib.Complexity.PolyManyOneRed satDec chainsUnitTaskTardinessDec :=
  satDec_polyManyOneRed_chainsUnitTaskTardiness

private theorem satDec_encodeCNF (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  have h : encodeCNF φ ∈ SATLang ↔ CNFSat φ :=
    ⟨fun ⟨_, he, hs⟩ => encodeCNF_injective he ▸ hs, fun hs => ⟨φ, rfl, hs⟩⟩
  simp [satDec, h]

-- One polynomial-time map sends the empty formula and a unit clause to feasible instances, and a
-- contradiction, a formula with an empty clause and an unfinished clause count to instances that
-- the scheduling problem rejects.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    chainsUnitTaskTardinessDec (f (encodeCNF [])) = true ∧
    chainsUnitTaskTardinessDec (f (encodeCNF [[(0, true)]])) = true ∧
    chainsUnitTaskTardinessDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    chainsUnitTaskTardinessDec (f (encodeCNF [[]])) = false ∧
    chainsUnitTaskTardinessDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_chainsUnitTaskTardiness
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h₁ := hv [(0, true)] (by simp)
    have h₂ := hv [(0, false)] (by simp)
    simp_all
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h, Bool.eq_false_iff]
    simp only [satDec, ne_eq, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]
    rintro ⟨φ, hφ, -⟩
    have := decodeCNF_encodeCNF φ
    rw [hφ, show decodeCNF [true] = none from rfl] at this
    contradiction

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitTaskTardiness
