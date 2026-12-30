/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SolvableLERFBaumslagSolitarKourovka16Problem2

open MathlibExt.GroupTheory.SolvableLERFBaumslagSolitarKourovka16Problem2Wanted

-- At the smallest allowed parameter, a zero summand recovers injectivity of powers.
example (x z : ℕ) :
    (PresentedGroup.of 0 : BS1 2) ^ x = (PresentedGroup.of 0 : BS1 2) ^ z ↔ x = z := by
  simpa only [zero_add, pow_zero, one_mul, inv_pow, mul_inv_eq_one] using
    (BS1.add_eq_iff (n := 2) (by decide) 0 x z).symm

-- At the least allowed parameter, consecutive exponents have the witness zero.
example (x : ℕ) : let a : BS1 2 := PresentedGroup.of 0
    ∃ w : ℕ, a ^ x * a ^ w * a * (a⁻¹) ^ (x + 1) = 1 ∧ w = 0 := by
  intro a
  exact ⟨0, by rw [pow_zero, mul_one, ← pow_succ, inv_pow, mul_inv_cancel], rfl⟩

-- A witness cannot make the exponents equal, even when both are zero.
example (x : ℕ) : let a : BS1 2 := PresentedGroup.of 0
    ¬ ∃ w : ℕ, a ^ x * a ^ w * a * (a⁻¹) ^ x = 1 :=
  (BS1.lt_iff_exists_pow_mul_eq_one (q := 2) le_rfl x x).not.mp (lt_irrefl x)

-- Recover the existential version of the negative answer from the public theorem.
example : ∃ (G : Type) (_ : Group G), Group.FG G ∧ Group.IsSolvable G ∧
    ¬ (IsLocallySubgroupSeparable G ↔
      ¬ ∃ n : ℕ, 1 < n ∧ ∃ f : BS1 n →* G, Function.Injective f) := by
  by_contra h
  apply solvableLERFIffNoBaumslagSolitar_refuted
  intro G inst hfg hsol
  by_contra he
  exact h ⟨G, inst, hfg, hsol, he⟩

-- The identity map separates every subgroup of a finite group.
example (G : Type) [Group G] [Finite G] : IsLocallySubgroupSeparable G := by
  intro H _ x hx
  exact ⟨G, inferInstance, inferInstance, MonoidHom.id G, by simpa using hx⟩
