/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeMultiplicative

open MetaMathlibExt.HeckeMultiplicative

-- `heckeSeq x y 2 = x² - y`.
example (x y : ℤ) : heckeSeq x y 2 = x ^ 2 - y := by
  simp [heckeSeq]
  ring

-- `heckeMult` from the factorization `12 = 2² · 3`, with `a p = p` and `b p = 1`:
-- `Λ(12) = heckeSeq 2 1 2 · heckeSeq 3 1 1 = (2² - 1) · 3 = 9`.
example : heckeMult (fun p ↦ (p : ℤ)) (fun _ ↦ 1) 12 = 9 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by norm_num,
    heckeMult_mul _ _ (by norm_num) (by norm_num) (by decide),
    heckeMult_prime_pow _ _ Nat.prime_two, heckeMult_prime_pow _ _ Nat.prime_three]
  simp [heckeSeq]

-- `heckeMult` is the prime-power extension `ArithmeticFunction.ofPrimePowerValues` away from `0`.
example (a b : ℕ → ℤ) :
    heckeMult a b 6 =
      ArithmeticFunction.ofPrimePowerValues (fun p r ↦ heckeSeq (a p) (b p) r) 6 :=
  heckeMult_eq_ofPrimePowerValues a b (by norm_num)

-- `IsHeckeRec` at level `1` and `p = 2`, for `n = 3` with `2 ∤ 3`: the division term vanishes,
-- `c 6 = a 2 * c 3`.
example (a b c : ℕ → ℤ) (hc : IsHeckeRec a b 1 c) : c 6 = a 2 * c 3 := by
  have h := hc 2 Nat.prime_two (by norm_num) 3
  norm_num at h
  exact h

-- `IsHeckeRec` at level `1` and `p = 2`, for `n = 4` with `2 ∣ 4`: the division term is present,
-- `c 8 + b 2 * c 2 = a 2 * c 4`.
example (a b c : ℕ → ℤ) (hc : IsHeckeRec a b 1 c) : c 8 + b 2 * c 2 = a 2 * c 4 := by
  have h := hc 2 Nat.prime_two (by norm_num) 4
  norm_num at h
  exact h
