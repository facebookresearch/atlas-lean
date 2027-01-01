/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityC4C5Free
import CSLibExt.Complexity.NPComplete.ThreeColorabilityC4C5FreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT reduces to 3-COLORABILITY OF (C4,C5)-FREE GRAPHS: tests

With membership in NP, the reduction gives NP-completeness. A single polynomial-time map must send
satisfiable formulas to yes-instances, and unsatisfiable formulas and undecodable bit strings to
no-instances.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeColorabilityC4C5FreeHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC4C5Free

example : Cslib.Complexity.NPComplete threeColorabilityC4C5FreeDec :=
  ⟨threeColorabilityC4C5Free_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_threeColorabilityC4C5Free⟩

-- Accepted: the empty formula, a repeated literal, and two clauses that share a variable.
-- Rejected: the empty clause, contradictory unit clauses, and two undecodable bit strings.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    threeColorabilityC4C5FreeDec (f (encodeCNF [])) = true ∧
    threeColorabilityC4C5FreeDec (f (encodeCNF [[(0, true), (0, true)]])) = true ∧
    threeColorabilityC4C5FreeDec (f (encodeCNF [[(0, false), (1, true)], [(0, true)]])) = true ∧
    threeColorabilityC4C5FreeDec (f (encodeCNF [[]])) = false ∧
    threeColorabilityC4C5FreeDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    threeColorabilityC4C5FreeDec (f []) = false ∧
    threeColorabilityC4C5FreeDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_threeColorabilityC4C5Free
  have reject (φ : CNF) (hφ : ¬ CNFSat φ) :
      threeColorabilityC4C5FreeDec (f (encodeCNF φ)) = false := by
    rwa [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  refine ⟨f, hf, ?_, ?_, ?_, reject _ ?_, reject _ ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · simp [CNFSat]
  · simp [CNFSat]
  · rw [← h, satDec_of_decodeCNF_eq_none rfl]
  · rw [← h, satDec_of_decodeCNF_eq_none rfl]

end CSLibExtTest.Complexity.NPComplete.ThreeColorabilityC4C5FreeHardness
