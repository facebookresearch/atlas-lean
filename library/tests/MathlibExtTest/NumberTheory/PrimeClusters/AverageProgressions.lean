/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClusters.AverageProgressions

open MathlibExt.NumberTheory.PrimeClusters Finset
open scoped Classical

-- The zero-length interval is permitted, even at level one.
example (a : ℕ → ℂ) :
    (∑ i : Fin 1, ((i.val + 1 : ℕ) : ℝ) / (i.val + 1).totient *
      ∑ χ : DirichletCharacter ℂ (i.val + 1) with χ.IsPrimitive,
        ‖∑ n ∈ range 0, a n * χ n‖ ^ 2) ≤ 0 := by
  simpa only [sum_range_zero, mul_zero] using primitiveCharacterSieve 1 0 (by decide) a

-- Apply the estimate to a two-term sequence, including the coefficient at zero.
example (a : ℕ → ℂ) :
    (∑ i : Fin 3, ((i.val + 1 : ℕ) : ℝ) / (i.val + 1).totient *
      ∑ χ : DirichletCharacter ℂ (i.val + 1) with χ.IsPrimitive,
        ‖a 0 * χ 0 + a 1 * χ 1‖ ^ 2) ≤
      (2 + 3 * (3 : ℝ) ^ 2 / 2) * (‖a 0‖ ^ 2 + ‖a 1‖ ^ 2) := by
  simpa only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] using primitiveCharacterSieve 3 2 (by decide) a

-- A single character at the top level is included in the large-conductor mean.
example {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hn : χ ≠ 1)
    {X : ℝ} (hx : 4 ≤ X) (hL : 1 ≤ Real.log X) :
    ‖triangleTwist χ X‖ / q.totient ≤
      20 * (q : ℝ) ^ 6 * Real.log X ^ 3 + 16 * X * Real.log X ^ 3 / q := by
  simpa only [sum_singleton] using large_character_mean hq {⟨q,χ⟩}
    (by simp [hq, hp]) (by simp [hn]) (P := (q : ℝ)) (Nat.cast_pos.mpr hq)
    (by simp) hx hL

-- The prime weight vanishes on composites and at the open left endpoint.
example (X : ℝ) : primeWeight X 4 = 0 := by
  simp [primeWeight, show ¬Nat.Prime 4 by decide]

example : primeWeight 8 2 = 0 := by
  by_contra h
  have := (primeWeight_support (by norm_num) h).2.1
  norm_num at this

open Filter

-- The modulus one error measures just the discarded higher prime powers.
example (A : ℕ) : ∀ᶠ X : ℝ in atTop, primeError X 1 ≤ X / Real.log X ^ A := by
  filter_upwards [mean_prime_error A 1 0 one_pos, eventually_ge_atTop 1] with X he hx
  obtain ⟨e,hp,_,h⟩ := he
  have h1 : 1 ≤ ⌊X ^ (1 / 25 : ℝ)⌋₊ :=
    Nat.floor_pos.mpr (Real.one_le_rpow hx (by norm_num))
  simpa only [sum_singleton] using h {1}
    (singleton_subset_iff.mpr (mem_Icc.mpr ⟨le_rfl,h1⟩))
    (by simp only [mem_singleton, forall_eq]; exact ⟨1, squarefree_one, hp.not_dvd_one, one_dvd _⟩)

-- A fixed nonsquarefree part of the modulus is allowed independently of the omitted prime.
example : ∀ᶠ X : ℝ in atTop,
    ((4 : ℕ).divisors.card : ℝ) ^ 2 * primeError X 4 ≤ X / Real.log X ^ 3 := by
  filter_upwards [weighted_prime_error 3 2 4 0 (by decide),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/25)).eventually_ge_atTop 4] with X he hx
  obtain ⟨e,hp,_,h⟩ := he
  have h4 : 4 ≤ ⌊X ^ (1 / 25 : ℝ)⌋₊ := Nat.le_floor (by simpa using hx)
  simpa only [sum_singleton] using h {4} (singleton_subset_iff.mpr (mem_Icc.mpr ⟨by decide,h4⟩))
    (by simp only [mem_singleton, forall_eq]; exact ⟨1, squarefree_one, hp.not_dvd_one, by simp⟩)
