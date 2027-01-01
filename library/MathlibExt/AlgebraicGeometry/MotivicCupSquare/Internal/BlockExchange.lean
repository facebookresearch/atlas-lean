/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Perm.Fin

/-!
# The sign of the exchange of two blocks

The permutation of `Fin (b + a)` which exchanges its first `b` elements with its last `a` ones,
keeping the order inside each of the two blocks, has sign `(-1) ^ (a * b)`.
-/

set_option autoImplicit false

namespace MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

open Equiv.Perm

private theorem val_finRotate_pow (n a : ℕ) (i : Fin (n + 1)) :
    ((finRotate (n + 1) ^ a) i : ℕ) = (i + a) % (n + 1) := by
  induction a with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ a ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one']
    rw [← Nat.add_mod, Nat.add_assoc]

/- The translation of `Fin m` by `a`, modulo `m`, has sign `(-1) ^ ((m - 1) * a)`. -/
private theorem sign_of_val_eq_add_mod {m : ℕ} (a : ℕ) (σ : Equiv.Perm (Fin m))
    (h : ∀ i, (σ i : ℕ) = (i + a) % m) : sign σ = (-1) ^ ((m - 1) * a) := by
  cases m with
  | zero => simp [Subsingleton.elim σ 1]
  | succ n =>
    have : σ = finRotate (n + 1) ^ a := by
      ext i
      rw [h, val_finRotate_pow]
    rw [this, map_pow, sign_finRotate, ← pow_mul, Nat.add_sub_cancel]

-- The permutation of `Fin (b + a)` which exchanges its first `b` elements with its last `a` ones,
-- keeping the order inside each of the two blocks, has sign `(-1) ^ (a * b)`.
public theorem sign_blockExchange (a b : ℕ) :
    sign ((finAddFlip.trans (finCongr (Nat.add_comm a b)) : Equiv.Perm (Fin (b + a)))) =
      (-1) ^ (a * b) := by
  rw [sign_of_val_eq_add_mod a]
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
      have h₁ : (b + (c + 1) - 1) * (c + 1) = (c + 1) * b + c * (c + 1) := by
        have : b + (c + 1) - 1 = b + c := by omega
        rw [this]
        ring
      rw [h₁, pow_add, (Nat.even_mul_succ_self c).neg_one_pow, mul_one]
  · intro j
    induction j using Fin.addCases with
    | left j =>
      have hj := j.2
      rw [Fin.val_castAdd, Nat.mod_eq_of_lt (by omega)]
      simp [Nat.add_comm]
    | right j =>
      have hj := j.2
      rw [Fin.val_natAdd, show b + (j : ℕ) + a = j + (b + a) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      simp

end MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal
