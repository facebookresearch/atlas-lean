/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Medial

/-!
# Two wires with a cut on the first

A switch exchanging the two wires allows a spanning path. If the only
allowed matching connects each wire to itself, the second is unreachable.
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Medial
open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization
open Equiv.Perm

private def wires : Wiring (Bool × Fin 4) (1 : Equiv.Perm Bool) where
  first i := (i, 0)
  second i := (i, 3)
  dst := Prod.fst
  next v := (v.1, v.2 + 1)
  rank v := 3 - v.2.val
  cut := (false, 1)
  start _ := rfl
  finish _ := rfl
  disjoint := by decide
  step _ _ := rfl
  decrease := by simp only [Set.mem_range]; decide
  internal := by simp only [Set.mem_range]; decide
  pred := by simp only [Set.mem_range, ExistsUnique]; decide
  bend := by simp
  cutStart := by simp
  cutEnd := by simp

private def swapWires : Equiv.Perm Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

example : Spans (wires.Adj swapWires) (false, 2) := by
  apply wires.complete swapWires (fun _ => .inr rfl)
  rw [one_mul]
  intro i j
  by_cases h : i = j
  · rw [h]
  · have he : j = swapWires i := by cases i <;> cases j <;> first | rfl | contradiction
    rw [he]
    exact sameCycle_apply_right.mpr (.refl _ _)

example : ¬Spans (wires.Adj 1) (false, 2) := by
  intro h
  obtain ⟨k, hk, hc⟩ := Wiring.sound (w := wires) h
  have he : k = 1 := Equiv.ext fun i => (hk i).elim id id
  simpa [he] using hc false true
