/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlipping.Fork

/-!
# The two states after one switch call

A call with two empty payloads leaves five entries of the switch interval
outside the store, including the delayed command.
-/

open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

private def toy : Switch := ⟨0, [], []⟩

example : toy.fresh.length = 51 := by decide

example : (toy.pending true).length = 52 := by decide

example : (toy.pending false).length = 52 := by decide

example (x s : List ℕ) (hx : x ≠ []) (hd : Inside (delay 0) x)
    (h : Wins (x ++ toy.pending false ++ s)) : Wins (8 :: (x ++ toy.fresh ++ s)) := by
  have ha : Acts [] [] s (· = s) := by intro v _ _; simp
  exact (toy.entry hx hd (Or.inl List.nil_infix) (Or.inl List.nil_infix) ha ha).mpr
    (Or.inl ⟨s, rfl, h⟩)
