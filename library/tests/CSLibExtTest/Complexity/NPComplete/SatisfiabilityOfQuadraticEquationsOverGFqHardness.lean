/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SatisfiabilityOfQuadraticEquationsOverGFqHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete

/-!
# Tests for `SatisfiabilityOfQuadraticEquationsOverGFqHardness`

Boundary tests for `satDec_polyManyOneRed_quadraticEquations` (empty conjunction, empty clause,
contradictory unit clauses, satisfiable unit clause, and malformed empty input) and NP-hardness
transfer via `NPHard.of_polyManyOneRed`.
-/

namespace CSLibExtTest.Complexity.NPComplete.SatisfiabilityOfQuadraticEquationsOverGFqHardness

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.SatisfiabilityOfQuadraticEquationsOverGFq

/-- A single polynomial-time reduction separates empty conjunction, empty clause, satisfiable and
contradictory unit clauses, and the undecodable empty bitstring. -/
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    quadraticEquationsDec (f (encodeCNF [])) = true ∧
    quadraticEquationsDec (f (encodeCNF [[]])) = false ∧
    quadraticEquationsDec (f (encodeCNF [[(0, true)]])) = true ∧
    quadraticEquationsDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    quadraticEquationsDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_quadraticEquations
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨_, _, hm, _⟩ := hv [] (by simp)
    simp at hm
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
    refine ⟨fun _ => true, fun C hC => ?_⟩
    simp only [List.mem_singleton] at hC
    subst hC
    exact ⟨0, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hm1, he1⟩ := hv [(0, true)] (by simp)
    obtain ⟨y, c, hm2, he2⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hm1 hm2
    rcases hm1 with ⟨rfl, rfl⟩
    rcases hm2 with ⟨rfl, rfl⟩
    simp [he1] at he2
  · rw [← h]
    exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

/-- NP-hardness transfers from SAT via `satDec_polyManyOneRed_quadraticEquations`. -/
example : NPHard quadraticEquationsDec :=
  NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_quadraticEquations

end CSLibExtTest.Complexity.NPComplete.SatisfiabilityOfQuadraticEquationsOverGFqHardness
