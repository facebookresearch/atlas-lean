/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Nat.Choose.PeriodicMod

/-! Tests for periodic binomial coefficients modulo a natural number. -/

-- The zeroth column has period one.
example (m : ℕ) : Function.Periodic (fun n : ℕ => (n.choose 0 : ZMod m)) 1 := by
  simpa only [pow_zero] using Nat.periodic_choose_zmod 0 m

-- Modulus one gives period one for every column.
example (x : ℕ) : Function.Periodic (fun n : ℕ => (n.choose x : ZMod 1)) 1 := by
  simpa only [one_pow] using Nat.periodic_choose_zmod x 1

-- The period 16 transports a nonzero residue, since C(4, 2) = 6.
example : (Nat.choose 20 2 : ZMod 4) = 2 := by
  calc
    (Nat.choose 20 2 : ZMod 4) = (Nat.choose 4 2 : ZMod 4) := Nat.periodic_choose_zmod 2 4 4
    _ = 2 := by decide

example : ∃ k : ℕ, k ≠ 0 ∧ Function.Periodic (fun n : ℕ => (n.choose 2 : ZMod 4)) k :=
  Nat.exists_periodic_choose_zmod 2 4 (by decide)

-- Period one fails for the same column: C(2, 2) is one and C(1, 2) is zero.
example : ¬ Function.Periodic (fun n : ℕ => (n.choose 2 : ZMod 4)) 1 := by
  intro h
  exact (by decide : (Nat.choose 2 2 : ZMod 4) ≠ (Nat.choose 1 2 : ZMod 4)) (h 1)
