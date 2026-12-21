/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ProjectiveHammingCode
import Mathlib.Algebra.Field.ZMod

open Cslib.CodingTheory Module

-- The four normalized projective columns over the ternary plane give the [4,2,3] code.
example : ProjectiveHamming.length (ZMod 3) 2 = 4 ∧
    finrank (ZMod 3) (ProjectiveHamming.code (ZMod 3) 2) = 2 ∧
    (ProjectiveHamming.code (ZMod 3) 2).minDist = 3 := by
  have hn : ProjectiveHamming.length (ZMod 3) 2 = 4 := by
    rw [ProjectiveHamming.length_eq, Nat.card_eq_fintype_card, ZMod.card]
    decide
  exact ⟨hn, by rw [ProjectiveHamming.finrank_code, hn], ProjectiveHamming.minDist_code _ _ le_rfl⟩

-- The printed distance claim cannot extend to redundancy one: only the zero word remains.
example (F : Type*) [Field F] [Finite F] [DecidableEq F] :
    ProjectiveHamming.code F 1 = ⊥ ∧ (ProjectiveHamming.code F 1).minDist = ⊤ := by
  have hn : ProjectiveHamming.length F 1 = 1 := by
    rw [ProjectiveHamming.length_eq, pow_one, Nat.div_self (Nat.sub_pos_of_lt Finite.one_lt_card)]
  have hb : ProjectiveHamming.code F 1 = ⊥ := Submodule.finrank_eq_zero.mp (by
    rw [ProjectiveHamming.finrank_code, hn, Nat.sub_self])
  refine ⟨hb, top_unique (LinearCode.le_minDist_iff.mpr ?_)⟩
  intro x hx y hy hxy
  rw [hb, Submodule.mem_bot] at hx hy
  exact (hxy (hx.trans hy.symm)).elim
