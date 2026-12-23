/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LobbyingInMultipleReferendaHardness

namespace MetaMathlibExt.Complexity.NPComplete.LobbyingInMultipleReferenda

open Cslib.CookLevin

-- The same map handles the empty conjunction, a single empty clause and every malformed input.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    lobbyingInMultipleReferendaDec (f (encodeCNF [])) = true ∧
    lobbyingInMultipleReferendaDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → lobbyingInMultipleReferendaDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_lobbyingInMultipleReferenda
  refine ⟨f, hf, ?_, ?_, fun x hx => ?_⟩
  · rw [← h]
    unfold satDec
    exact ite_eq_left (show encodeCNF [] ∈ SATLang from ⟨[], rfl, fun _ => true, by simp⟩)
  · rw [← h]
    simp [satDec, SATLang, IsSATEncoded, encodeCNF_injective.eq_iff, CNFSat]
  · rw [← h]
    unfold satDec
    apply ite_eq_right
    rintro ⟨φ, rfl, _⟩
    simp at hx

end MetaMathlibExt.Complexity.NPComplete.LobbyingInMultipleReferenda
