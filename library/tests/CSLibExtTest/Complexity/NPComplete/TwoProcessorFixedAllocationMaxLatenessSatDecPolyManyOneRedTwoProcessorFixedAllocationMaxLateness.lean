/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorFixedAllocationMaxLatenessSatDecPolyManyOneRedTwoProcessorFixedAllocationMaxLateness

/-!
# A single scheduling reduction distinguishes consistent and conflicting unit clauses
-/

open Cslib.CookLevin Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationMaxLateness

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    twoProcessorFixedAllocationMaxLatenessDec (f (encodeCNF [[(3, true)], [(7, false)]])) = true ∧
    twoProcessorFixedAllocationMaxLatenessDec (f (encodeCNF [[(3, true)], [(3, false)]])) = false ∧
    twoProcessorFixedAllocationMaxLatenessDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_twoProcessorFixedAllocationMaxLateness
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h]
  have yes : encodeCNF [[(3, true)], [(7, false)]] ∈ SATLang := by
    refine ⟨_, rfl, fun n => decide (n = 3), ?_⟩
    simp
  have no : encodeCNF [[(3, true)], [(3, false)]] ∉ SATLang := by
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    have ht : v 3 = true := by simpa using hv [(3, true)] (by simp)
    have hf' : v 3 = false := by simpa using hv [(3, false)] (by simp)
    exact Bool.noConfusion (ht.symm.trans hf')
  have malformed : [] ∉ SATLang := by
    rintro ⟨φ, he, _⟩
    simp [encodeCNF] at he
  simp [satDec, yes, no, malformed]
