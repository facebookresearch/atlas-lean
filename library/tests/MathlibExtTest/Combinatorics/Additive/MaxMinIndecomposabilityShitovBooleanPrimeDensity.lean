/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityShitovBooleanPrimeDensity

/-! # Consequences of Shitov's density theorem for Boolean lunar primes -/

namespace MathlibExtTest.Combinatorics.Additive.MaxMinIndecomposabilityShitovBooleanPrimeDensity

open MetaMathlibExt Filter Topology

/-- The proportion of Boolean lunar primes among the degree-`n` Boolean polynomials with nonzero
constant term. -/
private noncomputable def primeRatio (n : ℕ) : ℝ :=
  ({a : Fin (n + 1) → Fin 2 | digitSeq a n ≠ 0 ∧ digitSeq a 0 ≠ 0 ∧
      IsLunarPrime 2 (digitSeq a)}.ncard : ℝ) /
    ({a : Fin (n + 1) → Fin 2 | digitSeq a n ≠ 0 ∧ digitSeq a 0 ≠ 0}.ncard : ℝ)

private theorem primeRatio_tendsto : Tendsto primeRatio atTop (𝓝 1) :=
  shitov_boolean_prime_density

-- For large degrees, more than 99% of the Boolean polynomials are lunar primes.
private theorem eventually_ratio_gt : ∀ᶠ n in atTop, (99 : ℝ) / 100 < primeRatio n :=
  primeRatio_tendsto.eventually (lt_mem_nhds (by norm_num))

-- In particular, every large degree has a Boolean lunar prime with nonzero constant term.
private theorem eventually_exists_prime : ∀ᶠ n in atTop, ∃ a : Fin (n + 1) → Fin 2,
    digitSeq a n ≠ 0 ∧ digitSeq a 0 ≠ 0 ∧ IsLunarPrime 2 (digitSeq a) := by
  filter_upwards [eventually_ratio_gt] with n hn
  by_contra hcon
  have hempty : {a : Fin (n + 1) → Fin 2 | digitSeq a n ≠ 0 ∧ digitSeq a 0 ≠ 0 ∧
      IsLunarPrime 2 (digitSeq a)} = ∅ := by
    ext a
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun ha => hcon ⟨a, ha⟩
  rw [primeRatio, hempty, Set.ncard_empty, Nat.cast_zero, zero_div] at hn
  norm_num at hn

-- The non-prime proportion tends to zero.
private theorem nonprime_ratio_tendsto :
    Tendsto (fun n => 1 - primeRatio n) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub primeRatio_tendsto

end MathlibExtTest.Combinatorics.Additive.MaxMinIndecomposabilityShitovBooleanPrimeDensity
