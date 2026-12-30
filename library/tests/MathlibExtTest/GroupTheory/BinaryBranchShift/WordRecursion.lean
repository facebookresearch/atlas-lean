/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.WordRecursion

/-! Two loops and two parallel edges with different labels. -/

open MathlibExt.GroupTheory.BinaryBranchShift
open Letter Diagram

private def square : Diagram Bool (Bool × Bool) where
  src _ := false
  dst e := e.1
  lab
    | (true, false) => a
    | (true, true) => b
    | (false, false) => b
    | (false, true) => c

private theorem square_full : square.Full := by
  intro χ f h
  have hb := h (false, false)
  have hc := h (false, true)
  have hp := h (true, true)
  have ha := h (true, false)
  simp [mark, square, Letter.bit] at hb hc hp ha
  obtain ⟨x, y, z⟩ := χ
  simp_all [zeroBits]

example : square.lift.Full := square_full.lift

example : square.lift.Read (true, false) [idle, c] (false, true) :=
  Read.lift (G := square) (w := [a, b])
    (.cons (.rev (true, false)) (.cons (.fwd (false, false)) (.nil _))) false

example : square.lift.cost = 3 := by
  rw [cost_lift, cost, Nat.card_eq_fintype_card]
  decide

example : ∃ e, (square.lift.replace e (false, false) idle).Full ∧
    (square.lift.replace e (false, false) idle).cost < square.cost := by
  have ha : square.Alternates := ⟨id, by decide⟩
  obtain ⟨e, he, h⟩ := square_full.prune_lift ha
  refine ⟨(e, true), h _, ?_⟩
  exact (cost_replace_idle (G := square.lift) (e := (e, true))
    ((part_live _ _).mpr ⟨he, rfl⟩) _).trans_eq (cost_lift square)

example : ∃ v w, square.Read v w v ∧ (∀ x ∈ w, Letter.live x = true) ∧
    wordBit (false, true, true) w = true := by
  apply odd_walk
  rintro ⟨f, h⟩
  have hb := h (false, false) rfl
  simp [square, mark, Letter.bit] at hb

example : square.lift.lift.lift.lift.Full :=
  full_four square_full.lift.active square_full.lift.lift.active
    square_full.lift.lift.lift.active square_full.lift.lift.lift.connected
