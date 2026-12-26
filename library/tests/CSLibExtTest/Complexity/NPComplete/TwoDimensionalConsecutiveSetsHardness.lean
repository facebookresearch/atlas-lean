/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSetsHardness
import CSLibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSetsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT reduces to 2-DIMENSIONAL CONSECUTIVE SETS: tests

Tests in this file:

1. Type check of `satDec_polyManyOneRed_twoDimensionalConsecutiveSets`.
2. Combining the reduction with `satDec_npHard` and `twoDimensionalConsecutiveSets_mem_NP` yields
   `Cslib.Complexity.NPComplete twoDimensionalConsecutiveSetsDec`.
3. Witnessing a single polynomial-time map `f` from the reduction that sends:
   * the empty formula `encodeCNF []` to a yes-instance;
   * a single empty clause `encodeCNF [[]]` to a no-instance;
   * a satisfiable unit clause `encodeCNF [[(0, true)]]` to a yes-instance;
   * contradictory unit clauses `encodeCNF [[(0, true)], [(0, false)]]` to a no-instance;
   * the malformed bit strings `[]` and `[true]` to no-instances.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoDimensionalConsecutiveSetsHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSets

-- 1. Type check of the reduction theorem.
example : Cslib.Complexity.PolyManyOneRed satDec twoDimensionalConsecutiveSetsDec :=
  satDec_polyManyOneRed_twoDimensionalConsecutiveSets

-- 2. Combining the reduction with Cook-Levin hardness and NP membership gives NP-completeness.
example : Cslib.Complexity.NPComplete twoDimensionalConsecutiveSetsDec :=
  ⟨twoDimensionalConsecutiveSets_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_twoDimensionalConsecutiveSets⟩

-- 3. Boundary and malformed SAT inputs preserved by the reduction map.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    twoDimensionalConsecutiveSetsDec (f (encodeCNF [])) = true ∧
    twoDimensionalConsecutiveSetsDec (f (encodeCNF [[]])) = false ∧
    twoDimensionalConsecutiveSetsDec (f (encodeCNF [[(0, true)]])) = true ∧
    twoDimensionalConsecutiveSetsDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    twoDimensionalConsecutiveSetsDec (f []) = false ∧
    twoDimensionalConsecutiveSetsDec (f [true]) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_twoDimensionalConsecutiveSets
  refine ⟨f, hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hf, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← hf, Bool.eq_false_iff]
    intro h
    have := (satDec_encodeCNF [[]]).mp h
    simp [CNFSat] at this
  · rw [← hf, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← hf, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (satDec_encodeCNF [[(0, true)], [(0, false)]]).mp h
    simp at hv
  · rw [← hf]
    exact satDec_of_decodeCNF_eq_none rfl
  · rw [← hf]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.TwoDimensionalConsecutiveSetsHardness
