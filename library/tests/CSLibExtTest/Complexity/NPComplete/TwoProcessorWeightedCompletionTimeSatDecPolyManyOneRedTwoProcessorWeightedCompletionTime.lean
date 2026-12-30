/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorWeightedCompletionTimeSatDecPolyManyOneRedTwoProcessorWeightedCompletionTime

/-! # Tests for the SAT reduction to two-processor weighted completion time -/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorWeightedCompletionTime

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    twoProcessorWeightedCompletionTimeDec (f (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
    twoProcessorWeightedCompletionTimeDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    twoProcessorWeightedCompletionTimeDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_twoProcessorWeightedCompletionTime
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h]
    have hsat : IsSATEncoded (encodeCNF [[(0, true)], [(1, false)]]) := by
      refine ⟨_, rfl, fun x => decide (x = 0), ?_⟩
      simp
    simp [satDec, SATLang, hsat]
  · rw [← h]
    have hunsat : ¬ IsSATEncoded (encodeCNF [[(0, true)], [(0, false)]]) := by
      rintro ⟨φ, he, hs⟩
      have := encodeCNF_injective he
      subst φ
      simp [Cslib.Logic.LegacyPL.CNFSat] at hs
    simp [satDec, SATLang, hunsat]
  · rw [← h]
    have hbad : ¬ IsSATEncoded [] := by
      rintro ⟨φ, he, _⟩
      have hl := encodeCNF_length φ
      simp only [he, List.length_nil] at hl
      omega
    simp [satDec, SATLang, hbad]
