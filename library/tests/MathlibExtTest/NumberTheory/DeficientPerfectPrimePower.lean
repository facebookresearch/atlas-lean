/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DeficientPerfectPrimePower

open MathlibExt.NumberTheory.FkPerfectWanted

-- The exceptional prime power occurs: the proper-divisor sum is 1, and d = 1.
example : IsKLDeficientPerfect 3 1 (2 ^ 1) := by
  apply (isKLDeficientPerfect_iff_exists_mem_properDivisors 3 1 (2 ^ 1)).mpr
  exact ⟨1, by decide, by decide⟩

-- The proper divisors of 9 are 1 and 3; neither contribution gives a multiple of 9.
example (l : ℕ) : ¬ IsKLDeficientPerfect 3 l (3 ^ 2) := by
  intro h
  obtain ⟨d, hd, hs⟩ := (isKLDeficientPerfect_iff_exists_mem_properDivisors 3 l (3 ^ 2)).mp h
  have hd' : (3 ^ 2 : ℕ).properDivisors = {1, 3} := by decide
  have hs' : (∑ e ∈ (3 ^ 2 : ℕ).properDivisors, e ^ 3) = 28 := by decide
  simp only [hd', Finset.mem_insert, Finset.mem_singleton] at hd
  rw [hs'] at hs
  rcases hd with rfl | rfl <;> omega

-- The proper divisors of 4 are 1 and 2; neither contribution gives a multiple of 4.
example (l : ℕ) : ¬ IsKLDeficientPerfect 2 l (2 ^ 2) := by
  intro h
  obtain ⟨d, hd, hs⟩ := (isKLDeficientPerfect_iff_exists_mem_properDivisors 2 l (2 ^ 2)).mp h
  have hd' : (2 ^ 2 : ℕ).properDivisors = {1, 2} := by decide
  have hs' : (∑ e ∈ (2 ^ 2 : ℕ).properDivisors, e ^ 2) = 5 := by decide
  simp only [hd', Finset.mem_insert, Finset.mem_singleton] at hd
  rw [hs'] at hs
  rcases hd with rfl | rfl <;> omega

-- Exponent zero has no proper divisor, even when l = 0.
example : ¬ IsKLDeficientPerfect 2 0 (2 ^ 0) := by
  intro h
  obtain ⟨d, hd, -⟩ := (isKLDeficientPerfect_iff_exists_mem_properDivisors 2 0 (2 ^ 0)).mp h
  have hd' : (2 ^ 0 : ℕ).properDivisors = ∅ := by decide
  exact Finset.notMem_empty d (hd' ▸ hd)

-- A client can rule out a concrete odd prime power with the public theorem.
example (l : ℕ) : ¬ IsKLDeficientPerfect 4 l (5 ^ 3) := by
  intro h
  have hp := isKLDeficientPerfect_prime_pow_imp
    (p := 5) (a := 3) (k := 4) (l := l) (hp := by decide) (hk := by decide) h
  exact (by decide : (5 : ℕ) ≠ 2) hp.1
