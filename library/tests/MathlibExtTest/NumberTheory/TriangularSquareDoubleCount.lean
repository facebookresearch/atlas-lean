/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TriangularSquareDoubleCount
import Mathlib.Data.Set.Card
import Mathlib.Tactic

-- The signed square contributes two choices at 1, corresponding to the orders of 1 and 0.
example : Nat.card {p : ℤ × ℕ // p.1 ^ 2 + 2 * (Nat.polygonalNumber 3 p.2 : ℤ) = 1} = 2 := by
  have e := Nat.card_two_triangular_eq_square_add_twice 1
  simp only [Nat.cast_one] at e
  rw [← e]
  let A := {p : ℕ × ℕ | Nat.polygonalNumber 3 p.1 + Nat.polygonalNumber 3 p.2 = 1}
  change A.ncard = 2
  have he : A = {(0, 1), (1, 0)} := by
    ext ⟨a, b⟩
    change Nat.polygonalNumber 3 a + Nat.polygonalNumber 3 b = 1 ↔ _
    constructor
    · intro h
      have ha := Nat.le_polygonalNumber 3 a
      have hb := Nat.le_polygonalNumber 3 b
      have ha₁ : a ≤ 1 := by omega
      have hb₁ : b ≤ 1 := by omega
      interval_cases a <;> interval_cases b <;> first | decide +kernel | exfalso; revert h; decide +kernel
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide +kernel
  rw [he, Set.ncard_pair (by decide)]
