/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletionSatDecPolyManyOneRedTwoProcessorReleaseTotalCompletion
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Decision preservation for the SAT reduction to two-processor scheduling

The same reduction accepts a satisfiable CNF and rejects both an unsatisfiable CNF
and a bit string with an unterminated clause count.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace TwoProcessorReleaseTotalCompletionSatDecPolyManyOneRedTwoProcessorReleaseTotalCompletion

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletion

private def satisfiableFormula : CNF :=
  [[(1, true), (2, false)], [(1, false)], [(2, false)]]

private def contradictoryFormula : CNF :=
  [[(1, true)], [(1, false)]]

private theorem accepts_satisfiable : satDec (encodeCNF satisfiableFormula) = true := by
  apply (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF satisfiableFormula).mpr
  refine ⟨fun _ => false, ?_⟩
  intro C h
  simp only [satisfiableFormula, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨2, false, by simp, rfl⟩
  · exact ⟨1, false, by simp, rfl⟩
  · exact ⟨2, false, by simp, rfl⟩

private theorem rejects_contradiction : satDec (encodeCNF contradictoryFormula) = false := by
  rw [Bool.eq_false_iff, ne_eq, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
  rintro ⟨v, hv⟩
  obtain ⟨x, b, hmem, ht⟩ := hv [(1, true)] (by simp [contradictoryFormula])
  obtain ⟨y, c, hmem', hf⟩ := hv [(1, false)] (by simp [contradictoryFormula])
  simp only [List.mem_singleton, Prod.mk.injEq] at hmem hmem'
  obtain ⟨rfl, rfl⟩ := hmem
  obtain ⟨rfl, rfl⟩ := hmem'
  rw [ht] at hf
  contradiction

private theorem rejects_unterminated_count : satDec [true] = false := by
  have h : [true] ∉ SATLang := by
    rintro ⟨φ, hφ, _⟩
    have hd := decodeCNF_encodeCNF φ
    rw [hφ] at hd
    change none = some φ at hd
    contradiction
  simp [satDec, h]

example : ∃ reduce : List Bool → List Bool,
    twoProcessorReleaseTotalCompletionDec (reduce (encodeCNF satisfiableFormula)) = true ∧
    twoProcessorReleaseTotalCompletionDec (reduce (encodeCNF contradictoryFormula)) = false ∧
    twoProcessorReleaseTotalCompletionDec (reduce [true]) = false := by
  obtain ⟨reduce, _, h⟩ := satDec_polyManyOneRed_twoProcessorReleaseTotalCompletion
  exact ⟨reduce, (h _).symm.trans accepts_satisfiable, (h _).symm.trans rejects_contradiction,
    (h _).symm.trans rejects_unterminated_count⟩

end TwoProcessorReleaseTotalCompletionSatDecPolyManyOneRedTwoProcessorReleaseTotalCompletion
end CSLibExtTest.Complexity.NPComplete
