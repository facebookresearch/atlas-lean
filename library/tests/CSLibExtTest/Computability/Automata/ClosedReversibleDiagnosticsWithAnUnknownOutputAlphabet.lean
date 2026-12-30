/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.ClosedReversibleDiagnosticsWithAnUnknownOutputAlphabet
meta import CSLibExt.Computability.Automata.ClosedReversibleDiagnosticsWithAnUnknownOutputAlphabet

import Mathlib.Tactic
open OrbitDiagnostics

-- Two absorbing branches. A single execution chooses just one branch; subsequent commands
-- cannot visit the other. This is deliberately not a reversible transition experiment.
private def firstMap : Bool → Bool := fun _ => false
private def secondMap : Bool → Bool := id
example : (∀ b, ∃ q : Equiv.Perm Bool, ∀ n, (List.replicate n (firstMap b)).map q =
    List.replicate n (secondMap b)) ∧
    ¬ ∃ q : Equiv.Perm Bool, ∀ b, q (firstMap b) = secondMap b := by
  constructor
  · intro b; cases b
    · exact ⟨Equiv.refl _,fun _ => by simp [firstMap,secondMap]⟩
    · exact ⟨Equiv.swap true false,fun _ => by simp [firstMap,secondMap]⟩
  · rintro ⟨q,h⟩; have a := h false; have b := h true; simp [firstMap,secondMap] at a b; grind
