/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import MathlibExt.NumberTheory.PrimitiveSumSieve

/-!
# Tests for the prime factor bound for primitive sums

Check the contrapositive for coprime `q` and `n` at the first count excluded by the bound,
and the obstruction in the two-element field, where the only generator is its own inverse.
-/

open MetaMathlibExt

example {q n : ℕ} (hcop : q.Coprime n) (hw : (q ^ n - 1).primeFactors.card = 16)
    (L : Type) [Field L] [Fintype L] (hL : Fintype.card L = q ^ n) :
    ∃ x : L, IsPrimitiveRoot x (Fintype.card L - 1) ∧
      IsPrimitiveRoot (x + x⁻¹) (Fintype.card L - 1) := by
  by_contra h
  have := card_primeFactors_le_fifteen_of_not_mem_primitiveSum hcop (fun H => h (H L hL))
  omega

example : (2 ^ 1 - 1 : ℕ).primeFactors.card ≤ 15 := by
  apply card_primeFactors_le_fifteen_of_not_mem_primitiveSum (by decide : Nat.Coprime 2 1)
  intro h
  obtain ⟨x, hx, hy⟩ := h (ZMod 2) (by simp)
  rw [ZMod.card, show 2 - 1 = 1 by rfl, IsPrimitiveRoot.one_right_iff] at hx hy
  rw [hx, inv_one] at hy
  exact (by decide : (1 : ZMod 2) + 1 ≠ 1) hy
