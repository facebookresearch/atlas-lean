/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.MessageParitySplitting
import Mathlib.Algebra.Field.ZMod

open Cslib.CodingTheory.MessageParitySplitting Module Finset

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private noncomputable def nodes := nodesAtLength (ZMod 11) 8 5 3 (by decide) (by decide)
  (by decide) (by rw [ZMod.card]; decide)
private theorem width : 0 < 3 := by decide

-- Two unequal repair groups of sizes three and two, with one global parity.
example : finrank (ZMod 11) (code nodes width) = 5 ∧ (code nodes width).minDist = 3 := by
  obtain ⟨_,hd,hm⟩ := parameters nodes (by decide) width
  exact ⟨hd, by norm_num at hm ⊢; exact hm⟩

-- Position four is the last message symbol. Its only helpers are message symbol three and
-- the parity of the final group. Neither the missing symbol nor the global check is read.
example : ∃ f : ZMod 11 → ZMod 11 → ZMod 11, ∀ x : Fin 5 → ZMod 11,
    f (encode nodes width x (.inr (groupOf width (4 : Fin 5))))
      (encode nodes width x (.inl (.inl 3))) = x 4 := by
  let i : Fin 5 := 4
  let B := univ.filter fun j : Fin 5 ↦ groupOf width j = groupOf width i
  obtain ⟨_, repair, h⟩ := repair_message nodes width i
  have onlyThree : ∀ j : B.erase i, j.val = 3 := by decide
  refine ⟨fun z v ↦ repair z (fun _ ↦ v), fun x ↦ ?_⟩
  convert h x using 2
  funext j
  rw [onlyThree j]

-- With precisely k+ceil(k/r) positions there are no unsplit global parities and d=2.
private theorem seven_le_card : 7 ≤ Fintype.card (ZMod 11) := by rw [ZMod.card]; decide

example : let a := nodesAtLength (ZMod 11) 7 5 3 (by decide) width (by decide) seven_le_card
    (code a width).minDist = 2 := by
  intro a
  have h := (parameters a (by decide) width).2.2
  norm_num at h ⊢; exact h
