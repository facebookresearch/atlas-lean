/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.SymmetricAlternation

open Cslib.Complexity.Classes Turing

-- At zero budget the encoded input has just two end markers. Pop the first and output
-- the second to reject every input, including the empty string.
private def reject : TM2ComputableAux Bool Bool where
  tm := { idComputer Bool with m := fun _ => .pop () (fun _ _ => ()) .halt }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

example : (fun _ => false) ∈ S2TIME (fun _ => 0) := by
  refine ⟨fun _ _ _ => false, ⟨reject, 1, 0, fun _ => inferInstanceAs (Finite Bool), ?_⟩, ?_⟩
  · intro x a b ha hb
    obtain rfl := List.length_eq_zero_iff.mp ha
    obtain rfl := List.length_eq_zero_iff.mp hb
    refine ⟨{ steps := 1, evals_in_steps := ?_, steps_le_m := le_rfl }⟩
    rw [Nat.zero_mul, List.take_zero]
    rfl
  · intro x
    exact ⟨by simp, fun _ => ⟨[], rfl, fun _ _ => rfl⟩⟩

-- An existential answer depending on the opponent's move is not a winning message.
example : ¬ S2Wins (fun _ => true) (fun _ a b => a == b) [] 1 := by
  intro h
  obtain ⟨a, _, win⟩ := h.1 rfl
  have h₀ : a = [false] := by simpa using win [false] rfl
  have h₁ := win [true] rfl
  simp [h₀] at h₁

-- A referee that ignores advice works at both bit values.
example : S2E ⊆ S2EOneBit := by
  intro L h
  obtain ⟨c, V, ht, hw⟩ := Set.mem_iUnion.mp h
  exact ⟨c, fun _ => false, fun _ => V, fun _ => ht, hw⟩

example : S2P ⊆ PiK 2 := fun _ h => (s2p_subset_sigmaK_inter_piK h).2
