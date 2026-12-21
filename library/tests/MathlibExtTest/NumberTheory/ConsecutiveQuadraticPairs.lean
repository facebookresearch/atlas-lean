/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConsecutiveQuadraticPairs

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- The two mixed patterns need not occur equally often when p is 3 modulo 4.
example : (Finset.univ.filter (fun x : ZMod 7 ↦ quadraticChar (ZMod 7) x = 1 ∧
    quadraticChar (ZMod 7) (x + 1) = -1)).card = 2 := by
  have h := ZMod.card_consecutive_quadratic_signs 7 (by decide) 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have hneg : quadraticChar (ZMod 7) (-1) = -1 := by
    rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; decide), ZMod.card,
      ZMod.χ₄_nat_three_mod_four (by decide)]
  dsimp only at h; rw [hneg] at h; omega
