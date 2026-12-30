/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.Uniform.UniformPrimeCounting

open MathlibExt.NumberTheory.PrimeCounting.UniformPrimeCountingWanted

#print axioms uniform_prime_counting_arithmetic_progression

-- With modulus one and representative zero, this counts every prime.
example : ∃ c C X : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, X ≤ x →
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - (∫ u in (2 : ℝ)..x, (Real.log u)⁻¹)| ≤
      C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, C, X, hc, hC, _, h⟩ := uniform_prime_counting_arithmetic_progression 1 one_pos
  refine ⟨c, C, max X (Real.exp 1), hc, hC, ?_⟩
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := max_le_iff.mp hx
  have hl : 1 ≤ Real.log x := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hx₂)).mpr hx₂
  have he := h x hx₁ 1 0 one_pos (by decide) (by simpa using hl)
  rw [← Nat.primeCountingMod_eq_card_filter_range, Nat.primeCountingMod_one] at he
  simpa using he
