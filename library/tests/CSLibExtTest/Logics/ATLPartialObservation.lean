/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.ATLPartialObservation

/-! # Tests for concurrent games with partial observation -/

namespace Cslib.Logic.ATLStrategyContexts.CGSO.Tests

-- Neither a starting state nor an agent is required.
example : CGSO ℕ (Fin 0) Bool (Fin 0) where
  lts := ⟨fun _ _ _ => False⟩
  label := Fin.elim0
  finiteStates := .intro (Equiv.refl _)
  finiteAgents := .intro (Equiv.refl _)
  finiteMoves := inferInstance
  nonemptyMoves := ⟨false⟩
  available := Fin.elim0
  hasMove := fun q => Fin.elim0 q
  edge := Fin.elim0
  edge_rel := fun q => Fin.elim0 q
  observation := Fin.elim0

-- All states look alike to both agents; only the first agent controls the next state.
private def game : CGSO ℕ Bool Bool Bool where
  lts := ⟨fun _ _ _ => True⟩
  label _ := ∅
  finiteStates := inferInstance
  finiteAgents := inferInstance
  finiteMoves := inferInstance
  nonemptyMoves := ⟨false⟩
  available _ _ := Set.univ
  hasMove _ _ := ⟨false, trivial⟩
  edge _ m := m false
  edge_rel _ _ := trivial
  observation _ := ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩

example : game.IsTurnBased := ⟨fun _ => false, fun _ _ _ h => h⟩
example : game.IsUniform := fun _ _ => rfl

private def constantRun (q : Bool) : game.Run := ⟨fun _ => q, fun _ => ⟨(), trivial⟩⟩

private def copyState : game.Strategy false :=
  (game.strategyEquiv (fun _ _ => rfl) false).symm History.last

example : game.IsMemoryless copyState := (game.isMemoryless_iff _).2 ⟨id, fun _ => rfl⟩

-- Even singleton histories with different starts must be compared.
example : ¬game.IsCompatible copyState := by
  intro h
  have e : false = true := h (Run.prefix (constantRun false) 0) (Run.prefix (constantRun true) 0)
    ⟨rfl, fun _ _ _ => trivial⟩
  contradiction

private def firstOnly : game.CoalitionStrategy Set.univ := fun _ h => ⟨h.steps == 0, trivial⟩

example : firstOnly ∈ game.compatibleStrategies Set.univ := by
  intro a h k hk
  exact congrArg (fun n : ℕ => n == 0) (Nat.succ.inj hk.1)

private def two := Run.prefix (constantRun false) 1

example : firstOnly ∉ game.compatibleMemorylessStrategies Set.univ := by
  intro h
  have e : true = false := h.2 ⟨false, trivial⟩ (two.prefix 0) two rfl
  contradiction

-- No move is imposed before the end of the given prefix. Thereafter the strategy still
-- sees both states of that prefix, so it never chooses true again.
example : constantRun false ∈ outcomes two firstOnly := by
  refine ⟨fun _ => rfl, fun i hi => ⟨fun _ => false, fun _ => trivial, ?_, rfl⟩⟩
  intro a
  change false = (i == 0)
  have h : i ≠ 0 := Nat.ne_of_gt hi
  simp [h]

-- For a singleton prefix the transition at index zero is already controlled.
example : constantRun false ∉ outcomes (two.prefix 0) firstOnly := by
  intro h
  obtain ⟨m, _, played, next⟩ := h.2 0 (Nat.le_refl 0)
  have e : false = true := next.trans (played ⟨false, trivial⟩)
  contradiction

-- With only false available, true is still a Kripke successor and even a table entry,
-- but the empty coalition cannot realize that transition with a legal vector.
private def limited : CGSO ℕ Bool Bool Bool :=
  { game with available := fun _ _ => {false}, hasMove := fun _ _ => ⟨false, rfl⟩ }

private def on : limited.Run := ⟨fun _ => true, fun _ => ⟨(), trivial⟩⟩

example : on ∉ outcomes (Run.prefix on 0)
    (show limited.CoalitionStrategy ∅ from fun a => a.property.elim) := by
  intro h
  obtain ⟨m, legal, _, next⟩ := h.2 0 (Nat.le_refl 0)
  have e : true = false := next.trans (legal false)
  contradiction

private def off : game.CoalitionStrategy {false} := fun _ _ => ⟨false, trivial⟩

example : update off firstOnly ⟨false, Or.inl rfl⟩ = off ⟨false, rfl⟩ := by
  unfold update
  rw [dite_eq_left (show false ∈ ({false} : Set Bool) from rfl)]

example : update off firstOnly ⟨true, Or.inr trivial⟩ = firstOnly ⟨true, trivial⟩ := by
  unfold update
  rw [dite_eq_right (show true ∉ ({false} : Set Bool) from Bool.noConfusion)]

example : restrict firstOnly {false} ⟨false, trivial, rfl⟩ = firstOnly ⟨false, trivial⟩ := rfl

example : revoke firstOnly {false} ⟨true, trivial, Bool.noConfusion⟩ =
    firstOnly ⟨true, trivial⟩ := rfl

end Cslib.Logic.ATLStrategyContexts.CGSO.Tests
