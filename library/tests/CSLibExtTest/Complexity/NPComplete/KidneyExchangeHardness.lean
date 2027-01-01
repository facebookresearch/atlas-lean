/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KidneyExchangeHardness
import CSLibExt.Complexity.NPComplete.KidneyExchangeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete

/-! # Testing the public SAT reduction and its composition with Cook–Levin -/

open Cslib.CookLevin Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.KidneyExchange

example : NPComplete kidneyExchangeDec :=
  NPComplete.mk kidneyExchange_mem_NP
    (NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_kidneyExchange)

-- The empty bit string is malformed, the empty formula is true, and an empty clause is false.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧ kidneyExchangeDec (f []) = false ∧
    kidneyExchangeDec (f (encodeCNF [])) = true ∧
    kidneyExchangeDec (f (encodeCNF [[]])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_kidneyExchange
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h]
  have malformed : [] ∉ SATLang := by
    rintro ⟨φ, he, _⟩
    simp [encodeCNF] at he
  have empty : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
  have impossible : encodeCNF [[]] ∉ SATLang := by
    rintro ⟨φ, he, a, ha⟩
    obtain rfl := encodeCNF_injective he
    simpa using ha [] (by simp)
  simp [satDec, malformed, empty, impossible]
