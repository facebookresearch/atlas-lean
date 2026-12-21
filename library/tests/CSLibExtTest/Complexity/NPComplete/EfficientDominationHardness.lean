/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EfficientDominationHardness

namespace MetaMathlibExt.Complexity.NPComplete.EfficientDomination

open Cslib.CookLevin

-- The same reduction must distinguish the empty conjunction from a conjunction with
-- an empty clause. The empty *bit string* is neither encoding and must be rejected.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    efficientDominationDec (f (encodeCNF [])) = true ∧
    efficientDominationDec (f (encodeCNF [[]])) = false ∧
    efficientDominationDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_efficientDomination
  have yes : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
  have no : encodeCNF [[]] ∉ SATLang := by
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    simpa using hv [] (by simp)
  have malformed : [] ∉ SATLang := by
    rintro ⟨φ, he, -⟩
    have hl := encodeCNF_length φ
    rw [he, List.length_nil] at hl
    omega
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h]
  simp [satDec, yes, no, malformed]

end MetaMathlibExt.Complexity.NPComplete.EfficientDomination
