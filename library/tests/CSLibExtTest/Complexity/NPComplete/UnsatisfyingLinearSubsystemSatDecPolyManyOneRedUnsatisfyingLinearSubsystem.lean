/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystemSatDecPolyManyOneRedUnsatisfyingLinearSubsystem

/-! # Tests for the reduction to unsatisfying linear subsystem -/

namespace MetaMathlibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystem

open Cslib.CookLevin

private def satisfiableFormula : CNF := [[(0, true), (1, false)], [(0, false)]]

private def contradictoryFormula : CNF := [[(0, true)], [(0, false)]]

private theorem satDec_iff_decode (bits : List Bool) :
    satDec bits = true ↔ ∃ formula, decodeCNF bits = some formula ∧ CNFSat formula := by
  classical
  have he : bits ∈ SATLang ↔
      ∃ formula, decodeCNF bits = some formula ∧ CNFSat formula := by
    change (∃ formula, encodeCNF formula = bits ∧ CNFSat formula) ↔ _
    constructor
    · rintro ⟨formula, hencode, hsat⟩
      exact ⟨formula, (decodeCNF_eq_some_iff bits formula).mpr hencode.symm, hsat⟩
    · rintro ⟨formula, hdecode, hsat⟩
      exact ⟨formula, ((decodeCNF_eq_some_iff bits formula).mp hdecode).symm, hsat⟩
  unfold satDec
  by_cases h : bits ∈ SATLang
  · rw [ite_eq_left h]
    exact ⟨fun _ => he.mp h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun hn => Bool.noConfusion hn, fun hdecode => (h (he.mpr hdecode)).elim⟩

example : ∃ reduce : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime reduce ∧
    unsatisfyingLinearSubsystemDec (reduce (encodeCNF satisfiableFormula)) = true ∧
    unsatisfyingLinearSubsystemDec (reduce (encodeCNF contradictoryFormula)) = false ∧
    unsatisfyingLinearSubsystemDec (reduce [true]) = false := by
  obtain ⟨reduce, hpoly, hpreserves⟩ := satDec_polyManyOneRed_unsatisfyingLinearSubsystem
  refine ⟨reduce, hpoly, ?_, ?_, ?_⟩
  · rw [← hpreserves, satDec_iff_decode]
    refine ⟨satisfiableFormula, decodeCNF_encodeCNF _, fun _ => false, ?_⟩
    intro clause hclause
    simp only [satisfiableFormula, List.mem_cons, List.not_mem_nil, or_false] at hclause
    rcases hclause with rfl | rfl
    · exact ⟨1, false, by simp, rfl⟩
    · exact ⟨0, false, by simp, rfl⟩
  · rw [← hpreserves, Bool.eq_false_iff, ne_eq, satDec_iff_decode]
    rintro ⟨formula, hdecode, assignment, hsat⟩
    rw [decodeCNF_encodeCNF, Option.some.injEq] at hdecode
    subst formula
    obtain ⟨_, _, hlit, ht⟩ := hsat [(0, true)] (by simp [contradictoryFormula])
    obtain ⟨_, _, hlit', hf⟩ := hsat [(0, false)] (by simp [contradictoryFormula])
    simp_all
  · rw [← hpreserves, Bool.eq_false_iff, ne_eq, satDec_iff_decode]
    rintro ⟨_, hdecode, _⟩
    cases hdecode

end MetaMathlibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystem
