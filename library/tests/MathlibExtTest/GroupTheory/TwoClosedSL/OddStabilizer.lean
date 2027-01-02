/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TwoClosedSL.OddStabilizer

open MathlibExt.GroupTheory.TwoClosedSL Matrix MulAction Subgroup
open scoped MatrixGroups

local notation "S" => SL(2, ZMod 13)

-- An odd stabilizer of order 21 would satisfy Lagrange's bound but not the subgroup bound.
example (H : Subgroup S) : Nat.card H ≠ 21 := by
  intro h
  have hd := small_order (H := H) (by rw [h]; decide)
  rw [h] at hd
  exact (show ¬(21 ∣ 24 ∨ 21 ∣ 28) by decide) hd

-- The point selected for a faithful action has odd stabilizer even on an infinite set.
example {Ω : Type} [MulAction S Ω] [FaithfulSMul S Ω] :
    ∃ x : Ω, ¬2 ∣ Nat.card (stabilizer S x) := by
  obtain ⟨x, hx⟩ := exists_first_point (Ω := Ω) inferInstance
  refine ⟨x, ?_⟩
  rcases hx with h | h | h | ⟨_, h | h⟩ <;> rw [h] <;> decide
