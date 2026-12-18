/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeRecurrenceMultiplicative

open MetaMathlibExt PowerSeries

-- The constant sequence `1` satisfies the relations with `c = 0`, so it is multiplicative.
example (m n : ℕ) (hmn : m.Coprime n) :
    (fun _ : ℕ => (1 : ℤ)) (m * n) = (fun _ : ℕ => (1 : ℤ)) m * (fun _ : ℕ => (1 : ℤ)) n :=
  HeckeRecursion.mul_of_coprime (a := fun _ => (1 : ℤ)) (c := fun _ => 0) rfl
    (fun _ _ _ => by simp) hmn

-- At level `N = 1`, the primitive-form relations give `a 6 = a 2 · a 3`.
example (k : ℕ) (ε a : ℕ → ℚ) (h1 : a 1 = 1)
    (hT : ∀ p n : ℕ, p.Prime → ¬p ∣ 1 →
      a (p * n) = a p * a n - ε p * (p : ℚ) ^ (k - 1) * if p ∣ n then a (n / p) else 0) :
    a (2 * 3) = a 2 * a 3 :=
  (hecke_relations_multiplicative 1 k ε a h1 hT
    (fun p _ hp hp1 => absurd (Nat.le_of_dvd one_pos hp1) (by have := hp.two_le; omega))).1 2 3
    (by decide)

-- At level `N = 2` and weight `k = 2`, the local factor at the prime `2`, which divides the level,
-- is `1 - a 2 X`.
example (ε a : ℕ → ℚ) (h1 : a 1 = 1)
    (hT : ∀ p n : ℕ, p.Prime → ¬p ∣ 2 →
      a (p * n) = a p * a n - ε p * (p : ℚ) ^ (2 - 1) * if p ∣ n then a (n / p) else 0)
    (hU : ∀ p n : ℕ, p.Prime → p ∣ 2 → a (p * n) = a p * a n) :
    mk (fun r => a (2 ^ r)) * (1 - C (a 2) * X) = 1 :=
  (hecke_relations_multiplicative 2 2 ε a h1 hT hU).2.2 2 Nat.prime_two (dvd_refl 2)

-- At level `N = 2` and weight `k = 2`, with `ε 3 = 1`, the local factor at the prime `3`, which
-- does not divide the level, is `1 - a 3 X + 3 X^2`.
example (ε a : ℕ → ℚ) (h1 : a 1 = 1) (hε : ε 3 = 1)
    (hT : ∀ p n : ℕ, p.Prime → ¬p ∣ 2 →
      a (p * n) = a p * a n - ε p * (p : ℚ) ^ (2 - 1) * if p ∣ n then a (n / p) else 0)
    (hU : ∀ p n : ℕ, p.Prime → p ∣ 2 → a (p * n) = a p * a n) :
    mk (fun r => a (3 ^ r)) * (1 - C (a 3) * X + C 3 * X ^ 2) = 1 := by
  have h := (hecke_relations_multiplicative 2 2 ε a h1 hT hU).2.1 3 Nat.prime_three (by decide)
  rwa [hε, one_mul, Nat.cast_ofNat, pow_one] at h
