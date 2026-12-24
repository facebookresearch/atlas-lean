/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Foundations.Semantics.PlaceTransitionNetSiphons
import Mathlib.Data.Fintype.Fin

/-!
# Tests for siphons and traps of place/transition nets

In `move`, one transition takes a token from place `0` and puts one on place `1`. There `{0}` is
a siphon but not a trap, `{1}` is a trap but not a siphon, both places together form a siphon and
a trap, and the trap `{1}` becomes marked when the transition fires. Arc weights other than one
change none of this. A transition without input places that fills place `0` keeps `{0}` from
being a siphon. Without transitions every nonempty set of places is both a siphon and a trap,
and without places there is neither.
-/

namespace Cslib.PlaceTransitionNetSiphonsTest

open PlaceTransitionNet

-- One transition takes a token from place `0` and puts one on place `1`.
private def move : PlaceTransitionNet (Fin 2) Unit where
  nonempty := ⟨.inr ()⟩
  input p _ := if p = 0 then 1 else 0
  output _ p := if p = 1 then 1 else 0

example : move.IsSiphon {0} ∧ ¬move.IsTrap {0} := by decide

example : move.IsTrap {1} ∧ ¬move.IsSiphon {1} := by decide

example : move.IsSiphon Set.univ ∧ move.IsTrap Set.univ := by decide

-- The inclusions hold for the empty set, but neither notion admits it.
example : ¬move.IsSiphon ∅ ∧ ¬move.IsTrap ∅ := ⟨not_isSiphon_empty, not_isTrap_empty⟩

-- Unions of siphons and of traps.
example : move.IsSiphon ({0} ∪ Set.univ) :=
  (by decide : move.IsSiphon {0}).union (by decide)

example : move.IsTrap (⋃₀ {{1}, Set.univ}) :=
  isTrap_sUnion ⟨{1}, Or.inl rfl⟩ (by rintro Q (rfl | rfl) <;> decide)

-- The siphon `{0}` restated with the presets and postsets of single places.
example : ∀ t : Unit, (∃ p ∈ ({0} : Set (Fin 2)), .inr t ∈ move.preset (.inl p)) →
    ∃ p ∈ ({0} : Set (Fin 2)), .inr t ∈ move.postset (.inl p) :=
  (isSiphon_iff_preset_postset.1 (by decide : move.IsSiphon {0})).2

-- Firing the transition from one token on place `0` leaves one token on place `1`, which marks
-- the trap `{1}`; the initial marking does not.
private abbrev before : Marking (Fin 2) := fun p => if p = 0 then 1 else 0

private abbrev after : Marking (Fin 2) := fun p => if p = 1 then 1 else 0

example : (move.fire? before ()).map (fun m => (m 0, m 1)) = some (after 0, after 1) := by
  decide

example : ¬move.IsMarkedTrap before {1} ∧ move.IsMarkedTrap after {1} := by decide

-- A marking that puts tokens only outside a trap does not mark it.
example : ¬move.IsMarkedTrap (fun p => if p = 0 then 5 else 0) {1} := by decide

-- The same arcs with weights three and two: the net is not ordinary, and the siphons and traps
-- are those of `move`.
private def heavy : PlaceTransitionNet (Fin 2) Unit where
  nonempty := ⟨.inr ()⟩
  input p _ := if p = 0 then 3 else 0
  output _ p := if p = 1 then 2 else 0

example : ¬heavy.IsOrdinary := fun h => by
  have := h (.inl 0) (.inr ()) (by decide : 0 < 3)
  exact (by decide : ¬3 = 1) this

example : heavy.IsSiphon {0} ∧ ¬heavy.IsTrap {0} ∧ heavy.IsTrap {1} ∧ ¬heavy.IsSiphon {1} := by
  decide

-- Transition `0` has no input place and puts a token on place `0`; transition `1` moves a token
-- from place `0` to place `1`.
private def fed : PlaceTransitionNet (Fin 2) (Fin 2) where
  nonempty := ⟨.inl 0⟩
  input p t := if t = 1 ∧ p = 0 then 1 else 0
  output t p := if t = 0 ∧ p = 0 then 1 else if t = 1 ∧ p = 1 then 1 else 0

example : ¬fed.IsSiphon {0} ∧ ¬fed.IsSiphon Set.univ ∧ fed.IsTrap {1} ∧ fed.IsTrap Set.univ := by
  decide

-- Without transitions, every nonempty set of places is both a siphon and a trap.
private def placesOnly : PlaceTransitionNet (Fin 2) (Fin 0) where
  nonempty := ⟨.inl 0⟩
  input _ := Fin.elim0
  output := Fin.elim0

example (S : Set (Fin 2)) (hS : S.Nonempty) : placesOnly.IsSiphon S ∧ placesOnly.IsTrap S := by
  refine ⟨⟨hS, ?_⟩, ⟨hS, ?_⟩⟩ <;> intro t <;> exact t.elim0

-- Without places, no set of places is a siphon or a trap.
private def transitionsOnly : PlaceTransitionNet (Fin 0) Unit where
  nonempty := ⟨.inr ()⟩
  input := Fin.elim0
  output _ := Fin.elim0

example (S : Set (Fin 0)) : ¬transitionsOnly.IsSiphon S ∧ ¬transitionsOnly.IsTrap S := by
  constructor <;> rintro ⟨⟨p, -⟩, -⟩ <;> exact p.elim0

end Cslib.PlaceTransitionNetSiphonsTest
