/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AlmostPrimeIndexPrimesOfSemiprimeIndexCountSubSemiprimesOfPrimeIndex

/-! # Arbitrarily large cutoffs and growth of the difference of the two counts -/

namespace MathlibExtTest.NumberTheory
namespace AlmostPrimeIndexPrimesOfSemiprimeIndexCountSubSemiprimesOfPrimeIndex

open Filter MetaMathlibExt

example (a : ℝ) : ∃ x ≥ a,
    Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet 2 [1] ∧ (n : ℝ) ≤ x} + 1 ≤
      Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet 1 [2] ∧ (n : ℝ) ≤ x} := by
  obtain ⟨x, hx, h⟩ := ((eventually_ge_atTop a).and
    primes_of_semiprime_index_count_sub_semiprimes_of_prime_index.1).exists
  exact ⟨x, hx, h⟩

example (a : ℝ) : ∀ᶠ x : ℝ in atTop,
    a * (x * Real.log (Real.log x) / Real.log x ^ 3) ≤
      (Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet 1 [2] ∧ (n : ℝ) ≤ x} : ℝ) -
        Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet 2 [1] ∧ (n : ℝ) ≤ x} := by
  obtain ⟨C, _, h⟩ := primes_of_semiprime_index_count_sub_semiprimes_of_prime_index.2.exists_pos
  have hlog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [h.bound, eventually_gt_atTop (1 : ℝ),
    hlog.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop (a + C)] with x he hx h₂ h₃
  change 0 < Real.log (Real.log x) at h₂
  change a + C ≤ Real.log (Real.log (Real.log x)) at h₃
  have hL := Real.log_pos hx
  have hs : 0 ≤ x * Real.log (Real.log x) / Real.log x ^ 3 := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hs] at he
  let s := x * Real.log (Real.log x) / Real.log x ^ 3
  calc
    _ ≤ (Real.log (Real.log (Real.log x)) - C) * s :=
      mul_le_mul_of_nonneg_right (by linarith only [h₃]) hs
    _ = x * Real.log (Real.log x) * Real.log (Real.log (Real.log x)) / Real.log x ^ 3 - C * s := by
      dsimp only [s]
      ring
    _ ≤ _ := by dsimp only [s]; linarith only [(abs_le.mp he).1]

end AlmostPrimeIndexPrimesOfSemiprimeIndexCountSubSemiprimesOfPrimeIndex
end MathlibExtTest.NumberTheory
