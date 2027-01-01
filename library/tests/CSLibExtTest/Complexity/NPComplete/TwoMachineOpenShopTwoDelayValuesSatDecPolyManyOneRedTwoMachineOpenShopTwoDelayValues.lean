/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValuesSatDecPolyManyOneRedTwoMachineOpenShopTwoDelayValues

/-!
# Testing the reduction on compatible and incompatible unit clauses
-/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValues

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    twoMachineOpenShopTwoDelayValuesDec (f (encodeCNF [[(2, true)], [(3, false)]])) = true ∧
    twoMachineOpenShopTwoDelayValuesDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_twoMachineOpenShopTwoDelayValues
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h]
  have yes : encodeCNF [[(2, true)], [(3, false)]] ∈ SATLang := by
    refine ⟨_, rfl, fun i => decide (i = 2), ?_⟩
    simp
  have no : encodeCNF [[(2, true)], [(2, false)]] ∉ SATLang := by
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    simp at hv
  simp [satDec, yes, no]
