/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervalsSat3DecPolyManyOneRedMultipleChoiceSchedulingWithinIntervals

/-!
# Concrete acceptance and rejection for the 3SAT scheduling reduction

A satisfiable 3CNF and an unsatisfiable 3CNF give opposite scheduling decisions.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervals

open MetaMathlibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervals
open Cslib.Complexity.Karp Cslib.CookLevin Cslib.Logic.LegacyPL

private def yesFormula : CNF := [[(0, true), (1, false)], [(0, false)], [(1, false)]]
private def noFormula : CNF := [[(0, true), (1, false)], [(1, true)], [(0, false)]]

private theorem sat3_encode (φ : CNF) :
    sat3Dec (encodeCNF φ) = true ↔ is3 φ = true ∧ CNFSat φ := by
  classical
  rw [sat3Dec, decide_eq_true_iff]
  constructor
  · rintro ⟨ψ, he, hsize, hsat⟩
    have h := congrArg decodeCNF he
    simp only [decodeCNF_encodeCNF, Option.some.injEq] at h
    subst ψ
    exact ⟨hsize, hsat⟩
  · exact fun h => ⟨φ, rfl, h⟩

example : ∃ f : List Bool → List Bool,
    multipleChoiceSchedulingWithinIntervalsDec (f (encodeCNF yesFormula)) = true ∧
    multipleChoiceSchedulingWithinIntervalsDec (f (encodeCNF noFormula)) = false := by
  obtain ⟨f, _, hf⟩ := sat3Dec_polyManyOneRed_multipleChoiceSchedulingWithinIntervals
  refine ⟨f, ?_, ?_⟩
  · rw [← hf, sat3_encode]
    refine ⟨by decide, cnfSat_iff_exists_satisfies.mpr ⟨fun _ => false, ?_⟩⟩
    simp [yesFormula]
  · rw [← hf, ← Bool.not_eq_true, sat3_encode]
    rintro ⟨_, hs⟩
    obtain ⟨v, hv⟩ := cnfSat_iff_exists_satisfies.mp hs
    rw [CNF.satisfies_def] at hv
    have h₀ := hv [(0, false)] (by simp [noFormula])
    have h₁ := hv [(1, true)] (by simp [noFormula])
    have h₂ := hv [(0, true), (1, false)] (by simp [noFormula])
    simp_all

end CSLibExtTest.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervals
