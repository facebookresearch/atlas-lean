/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.DistinctProducts
public import MathlibExt.NumberTheory.CrootUnitFractions.PrimeIntervalMass

/-!
# Seven distinct large primes

The primes between the fortieth and forty-first powers of a common base have positive
limiting reciprocal mass. Each individual reciprocal tends uniformly to zero, so the
sum of the products on seven-element subsets stays bounded away from zero.
-/

open Filter Finset Real Topology

namespace MathlibExt.NumberTheory.CrootUnitFractions

/-- The degree-seven elementary symmetric sum of the prime reciprocals in `(y^40,y^41]`
has a uniform positive lower bound for all sufficiently large natural `y`. -/
public theorem eventually_seven_prime_mass : ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℕ in atTop,
    c ≤ ∑ s ∈ ((y ^ 41).primesLE \ (y ^ 40).primesLE).powersetCard 7, ∏ p ∈ s, (p : ℝ)⁻¹ := by
  let L := log 41 - log 40
  have hL : 0 < L := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  refine ⟨(L / 4) ^ 7 / (Nat.factorial 7 : ℝ), by positivity, ?_⟩
  have hlim : Tendsto (fun y : ℕ ↦ ∑ p ∈ (y ^ 41).primesLE \ (y ^ 40).primesLE, (p : ℝ)⁻¹)
      atTop (𝓝 L) := by
    simpa [L] using tendsto_prime_band_mass (a := 40) (b := 41) (by decide) (by decide)
  filter_upwards [hlim.eventually_const_lt (show L / 2 < L by linarith),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (28 / L)] with y hm hy
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos 7))).mpr
  rw [mul_comm]
  apply pow_le_factorial_mul_sum_distinct_products (u := L / 28) 7 _ _ (by positivity)
    (by positivity) _ (by norm_num; linarith)
  intro p hp
  obtain ⟨hin, hout⟩ := mem_sdiff.mp hp
  have hpr := Nat.prime_of_mem_primesLE hin
  have hpy : y ≤ p := (Nat.le_self_pow (by decide : 40 ≠ 0) y).trans
    (le_of_not_ge fun h ↦ hout (Nat.mem_primesLE.mpr ⟨h, hpr⟩))
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
  have h28 := (div_le_iff₀ hL).mp (hy.trans (Nat.cast_le.mpr hpy))
  refine ⟨by positivity, ?_⟩
  rw [← one_div, div_le_div_iff₀ hp' (by norm_num)]
  linarith

end MathlibExt.NumberTheory.CrootUnitFractions
