/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.BoundedErrorSpace

open Turing Cslib.Complexity.Classes Cslib.Complexity.Catalytic

-- A machine with no work tape that writes `true` and halts in its first step, whatever the coin.
private def acceptAll (_ : Bool) (_ : Unit) (_ : Option Bool) (_ : Fin 0 → Option Bool) :
    Action 0 Bool Unit := ⟨0, Fin.elim0, some true, none⟩

-- The run of `acceptAll` is halted with output `[true]` after its first step.
example (x : List Bool) (r : ℕ → Bool) :
    (coinRun () acceptAll x r 1).Halted ∧ (coinRun () acceptAll x r 1).output = [true] :=
  ⟨rfl, rfl⟩

-- The decision problem answering `true` on every input lies in every bounded-error space class.
example (S : ℕ → ℕ) : (fun _ ↦ true) ∈ BPSPACE S := by
  refine ⟨0, Unit, inferInstance, (), acceptAll, 0, fun x ↦ ?_⟩
  simp only [zero_mul, add_zero, pow_zero]
  refine ⟨fun r ↦ ⟨rfl, Or.inl rfl, ?_⟩, ?_⟩
  · exact (Set.encard_eq_zero.mpr (Set.eq_empty_of_isEmpty _)).trans_le zero_le
  · have h1 : ∀ c : ℕ → Bool, (coinRun () acceptAll x c 1).output = [true] := fun _ ↦ rfl
    simp [h1, Set.ncard_univ, Nat.card_eq_fintype_card]

-- A catalytic class with work space `d S + d` and catalytic space `d C + d` lies in
-- `CSPACEBigO S C`.
example (S C : ℕ → ℕ) (d : ℕ) :
    CSPACE (fun n ↦ d * S n + d) (fun n ↦ d * C n + d) ⊆ CSPACEBigO S C :=
  Set.subset_iUnion (fun d : ℕ ↦ CSPACE (fun n ↦ d * S n + d) fun n ↦ d * C n + d) d
