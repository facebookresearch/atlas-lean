/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HammingJohnsonRates

namespace InformationTheory

open Filter
open MathlibExt.Combinatorics.Coding.JohnsonBound (johnsonRadius)
open scoped Topology

-- A bit of probability 1/4 has entropy 2 - (3/4) log₂ 3 bits.
example : binaryEntropyBits 4⁻¹ = 2 - 3 / 4 * Real.logb 2 3 := by
  have h : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [binaryEntropyBits_eq_logb, show (1 : ℝ) - 4⁻¹ = 3 / 4 by norm_num, Real.logb_inv,
    Real.logb_div (by norm_num) (by norm_num), h]
  ring

-- Both rates start at one. The Johnson rate vanishes at distance 1/2, the Hamming rate at 1.
private theorem johnson_zero : johnsonRateBound 0 = 1 := by simp [johnsonRateBound_eq]

private theorem johnson_half : johnsonRateBound 2⁻¹ = 0 := by simp [johnsonRateBound_eq]

example : hammingRateBound 0 = 1 ∧ hammingRateBound 1 = 0 := by
  simp [hammingRateBound]

-- Beyond distance 1/2 the square root is read as zero, and the Johnson rate stays zero.
example : johnsonRateBound (3 / 4) = 0 := by
  rw [johnsonRateBound_eq, Real.sqrt_eq_zero_of_nonpos (by norm_num)]
  simp

-- At relative distance 1/2 the Johnson rate is strictly the smaller one.
example : hammingJohnsonRateBound 2⁻¹ = 0 ∧ 0 < hammingRateBound 2⁻¹ := by
  refine ⟨by rw [hammingJohnsonRateBound_eq_johnsonRateBound (by norm_num),
    johnson_half], sub_pos.mpr ?_⟩
  rw [← binaryEntropyBits_two_inv]
  exact strictMonoOn_binaryEntropyBits (by norm_num) (by norm_num) (by norm_num)

private theorem radius_three_eighths : johnsonRadius 2 (3 / 8) = 1 / 4 := by
  rw [johnsonRadius, show max (0 : ℝ) (1 - (2 : ℕ) * (3 / 8) / ((2 : ℕ) - 1)) = (1 / 2) ^ 2 by
    norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

-- The Johnson radius of relative distance 3/8 is 1/4, half of relative distance 1/2.
example : johnsonRateBound (3 / 8) = hammingRateBound (1 / 2) := by
  rw [johnsonRateBound, radius_three_eighths, hammingRateBound]
  norm_num

-- A smaller radius than the Johnson radius gives a weaker bound.
example : johnsonRateBound (3 / 8) ≤ 1 - binaryEntropyBits (1 / 8) :=
  (isLeast_johnsonRateBound (by norm_num)).2
    ⟨1 / 8, by rw [radius_three_eighths]; norm_num, rfl⟩

-- The full binary codes have rate one and relative distance tending to zero, so the bound is
-- attained at relative distance zero.
example : (1 : ℝ) ≤ hammingJohnsonRateBound 0 ∧ hammingJohnsonRateBound 0 = 1 := by
  refine ⟨rate_le_hammingJohnsonRateBound (α := Bool) (n := fun i ↦ i + 1) (d := fun _ ↦ 1)
    rfl (tendsto_add_atTop_nat 1) (fun _ ↦ Finset.univ)
    (fun _ _ _ _ _ h ↦ hammingDist_pos.mpr h) ?_ ?_, ?_⟩
  · refine tendsto_const_nhds.congr fun i ↦ ?_
    have h : ((i : ℝ) + 1) ≠ 0 := by positivity
    simp [Real.logb_pow, h]
  · simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  · rw [hammingJohnsonRateBound_eq_johnsonRateBound le_rfl, johnson_zero]

-- A family of binary codes of relative distance 1/2 has rate zero.
example {n d : ℕ → ℕ} {R : ℝ} (hn : Tendsto n atTop atTop) (C : ∀ i, Finset (Fin (n i) → Bool))
    (hC : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → d i ≤ hammingDist x y)
    (hR : Tendsto (fun i ↦ Real.logb 2 (C i).card / n i) atTop (𝓝 R))
    (hd : Tendsto (fun i ↦ (d i : ℝ) / n i) atTop (𝓝 2⁻¹)) : R ≤ 0 := by
  have h := rate_le_hammingJohnsonRateBound (by simp) hn C hC hR hd
  rwa [hammingJohnsonRateBound_eq_johnsonRateBound (by norm_num), johnson_half] at h

end InformationTheory
