/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Foundations.Semantics.PlaceTransitionNet.Monotonicity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin

/-!
# Tests for the monotonicity of firing sequences

A weighted loop (input weight two, output weight three, so not an ordinary net), an ordinary
two-place net moving one token, also taken as a marked net, a self-loop that runs forever from
one token, and a net that creates tokens. The examples compare the shifted runs that the theorem
gives with direct evaluation, check the infinite form on constant and growing executions, and show
that the converse fails: removing tokens can disable a transition.
-/

namespace Cslib.PlaceTransitionNetMonotonicityTest

open PlaceTransitionNet

-- Input weight two, output weight three at the single place.
private def loop : PlaceTransitionNet Unit Unit where
  nonempty := ⟨.inl ()⟩
  input _ _ := 2
  output _ _ := 3

example : ¬loop.IsOrdinary := fun h => by
  have := h (.inl ()) (.inr ()) (by decide : 0 < 2)
  exact (by decide : ¬2 = 1) this

-- From two tokens the loop fires twice and ends with four; with five more tokens it ends with nine.
example : loop.toLTS.MTr (Function.const Unit 2 + Function.const Unit 5) [(), ()]
    (Function.const Unit 4 + Function.const Unit 5) :=
  (firing_monotonicity loop _ _).1 _ _ ((loop.run?_eq_some_iff ..).mp rfl)

example : loop.run? (Function.const Unit 2 + Function.const Unit 5) [(), ()] =
    some (Function.const Unit 4 + Function.const Unit 5) :=
  loop.run?_add _ rfl

example : loop.run? (Function.const Unit 7) [(), ()] = some (Function.const Unit 9) := rfl

-- The converse fails: with two added tokens the loop fires, while the empty marking cannot fire it.
example : loop.run? (Function.const Unit 0 + Function.const Unit 2) [()] =
    some (Function.const Unit 3) ∧ loop.run? (Function.const Unit 0) [()] = none :=
  ⟨rfl, rfl⟩

-- The degenerate case of adding the zero marking.
example {M M' : Marking Unit} {σ : List Unit} (h : loop.toLTS.MTr M σ M') :
    loop.toLTS.MTr (M + 0) σ (M' + 0) :=
  loop.toLTS_MTr_add 0 h

-- An ordinary net with two places whose transition moves one token from place `0` to place `1`.
private def move : PlaceTransitionNet (Fin 2) Unit where
  nonempty := ⟨.inr ()⟩
  input p _ := if p = 0 then 1 else 0
  output _ p := if p = 1 then 1 else 0

example : move.IsOrdinary := by
  intro x y h
  cases x <;> cases y <;> simp_all [PlaceTransitionNet.postset, PlaceTransitionNet.weight, move]
  all_goals split at h <;> simp_all

-- With `(2, 3)` added, the firing from `(1, 0)` to `(0, 1)` becomes one from `(3, 3)` to `(2, 4)`,
-- as direct evaluation confirms.
example : move.run? ![3, 3] [()] = some ![2, 4] := by
  have h : (![1, 0] + ![2, 3] : Marking (Fin 2)) = ![3, 3] ∧
      (![0, 1] + ![2, 3] : Marking (Fin 2)) = ![2, 4] := by decide
  rw [← h.1, ← h.2]
  exact move.run?_add ![2, 3] ((move.run?_eq_some_iff ..).mpr (.stepL ⟨by decide, by decide⟩ .refl))

example : move.run? ![3, 3] [()] = some ![2, 4] := by decide

-- The lemma applies to the underlying net of a marked net, here from its initial marking.
private def markedMove : MarkedPlaceTransitionNet (Fin 2) Unit :=
  { move with initial := ![1, 0] }

example : markedMove.toLTS.MTr (markedMove.initial + ![2, 3]) [()] (![0, 1] + ![2, 3]) :=
  (firing_monotonicity markedMove.toPlaceTransitionNet _ _).1 _ _
    (.stepL ⟨by decide, by decide⟩ .refl)

-- One token keeps a self-loop running forever, along the constant execution, and so do five.
private def selfLoop : PlaceTransitionNet Unit Unit where
  nonempty := ⟨.inl ()⟩
  input _ _ := 1
  output _ _ := 1

example : ∃ ss : ωSequence (Marking Unit), ss 0 = Function.const Unit 1 + Function.const Unit 4 ∧
    selfLoop.toLTS.OmegaExecution ss (ωSequence.const ()) :=
  (firing_monotonicity selfLoop _ _).2 _
    ⟨ωSequence.const (Function.const Unit 1), rfl, fun _ => ⟨fun _ => le_rfl, fun _ => rfl⟩⟩

example : (ωSequence.const (Function.const Unit 1)).map (· + Function.const Unit 4) =
    ωSequence.const (Function.const Unit 5) := rfl

-- A transition without input creates one token at each firing: from `n` tokens it runs forever
-- along `n, n + 1, n + 2, …`, and the shifted run starts at `n + 3`.
private def source : PlaceTransitionNet Unit Unit where
  nonempty := ⟨.inl ()⟩
  input _ _ := 0
  output _ _ := 1

example (n : ℕ) : source.toLTS.OmegaExecution
    ((⟨fun i => Function.const Unit (n + i)⟩ : ωSequence (Marking Unit)).map
      (· + Function.const Unit 3))
    (ωSequence.const ()) :=
  source.toLTS_omegaExecution_add _ fun i => ⟨fun _ => Nat.zero_le _, fun _ => by
    change n + (i + 1) = n + i - 0 + 1
    omega⟩

end Cslib.PlaceTransitionNetMonotonicityTest
