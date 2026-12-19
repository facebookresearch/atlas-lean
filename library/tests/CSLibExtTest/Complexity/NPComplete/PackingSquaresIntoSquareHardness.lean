/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PackingSquaresIntoSquareHardness

/-! Tests that a single reduction preserves both answers and rejects malformed input. -/

namespace MetaMathlibExt.Complexity.NPComplete.PackingSquaresIntoSquare

open Cslib.CookLevin

-- The empty conjunction is true, the conjunction of one empty clause is false,
-- and the empty bit string is not a formula encoding.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    packingSquaresIntoSquareDec (f (encodeCNF [])) = true ∧
    packingSquaresIntoSquareDec (f (encodeCNF [[]])) = false ∧
    packingSquaresIntoSquareDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_packingSquaresIntoSquare
  have yes : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
  have no : encodeCNF [[]] ∉ SATLang := by
    rintro ⟨φ, hφ, v, hv⟩
    obtain rfl := encodeCNF_injective hφ
    simpa using hv [] (by simp)
  have malformed : [] ∉ SATLang := by
    rintro ⟨φ, hφ, _⟩
    have h := encodeCNF_length φ
    rw [hφ, List.length_nil] at h
    omega
  refine ⟨f, hf, ?_⟩
  rw [← he, ← he, ← he]
  simp [satDec, yes, no, malformed]

end MetaMathlibExt.Complexity.NPComplete.PackingSquaresIntoSquare
