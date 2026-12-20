/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySat
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete

open MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySat
open Cslib.CookLevin

example : Cslib.Complexity.NPHard independentDominatingSetHereditarySatDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_independentDominatingSetHereditarySat

-- The empty bit string is malformed, unlike the code of the empty conjunction.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    independentDominatingSetHereditarySatDec (f []) = false ∧
    independentDominatingSetHereditarySatDec (f (encodeCNF [])) = true := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_independentDominatingSetHereditarySat
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h]
  have bad : [] ∉ SATLang := by
    rintro ⟨φ, he, _⟩
    have := encodeCNF_length φ
    rw [he, List.length_nil] at this
    omega
  have good : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
  simp [satDec, bad, good]
