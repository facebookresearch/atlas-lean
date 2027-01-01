/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.BlockAverage
public import MathlibExt.NumberTheory.ShiftedZetaMoments.ShiftFactor

/-!
# Bounds uniform in the shifts and the set of primes

For fixed weights and `L ≥ 1`, the exponential of any finite sum of the prime costs
is controlled by the shift factor times the diagonal power of `L`. The allowance for
prime squares changes only the constant. With nonnegative weights, the block over
primes up to `exp u` has bounded norm uniformly in `u ≤ 32`, the shifts, the height,
and every positive parameter in the coefficients.
-/

public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Finset

variable {m : ℕ} {β : Fin m → ℝ}

/-- For a fixed tuple of real weights there is a positive constant such that for all
real shifts, `L ≥ 1` and finite sets of natural indices, the exponential of the sum of
the prime costs is at most that constant times `L^(∑ β²)` times the shift factor. -/
theorem exists_cost_bound (β : Fin m → ℝ) :
    ∃ E : ℝ, 0 < E ∧ ∀ (α : Fin m → ℝ) (L : ℝ), 1 ≤ L → ∀ S : Finset ℕ,
      Real.exp (∑ p ∈ S, primeCost β α L p) ≤
        E * L ^ (∑ k, β k ^ 2) * shiftFactor β α L := by
  let a := (2 * (∑ k, β k) + (∑ k, β k) ^ 2) ^ 2 / 2
  let V := ∑' n : ℕ, 1 / (n : ℝ) ^ 2
  let d := ∑ k, β k ^ 2
  refine ⟨Real.exp (a * V) * 3 ^ d, by positivity, ?_⟩
  intro α L hL S
  have hs := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  have ha : 0 ≤ a := by unfold a; positivity
  have hv : ∑ n ∈ S, 1 / (n : ℝ) ^ 2 ≤ V := hs.sum_le_tsum S (fun _ _ => by positivity)
  unfold primeCost
  rw [sum_add_distrib, ← mul_sum, add_comm, Real.exp_add]
  refine (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv ha))
    (exp_sum_variance_le hL β α S) (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ L)]
  unfold d
  ring

/-- For fixed nonnegative weights there is a nonnegative bound on twice the norm
of the block of primes up to `exp u`, uniform in `u ≤ 32`, real shifts, height and
positive cutoff parameter `l`. -/
theorem exists_small_block_bound (hβ : ∀ k, 0 ≤ β k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (α : Fin m → ℝ) (l u t : ℝ), 0 < l → u ≤ 32 →
      2 * ‖block (cutCoeff β α l) (Nat.primesLE ⌊Real.exp u⌋₊) t‖ ≤ B := by
  let a := ∑ k, β k
  have ha : 0 ≤ a := sum_nonneg fun k _ => hβ k
  let S := Nat.primesLE ⌊Real.exp 32⌋₊
  refine ⟨2 * ∑ _p ∈ S, (a + a), by positivity, ?_⟩
  intro α l u t hl hu
  have h (n : ℕ) (hn : 0 < n) : ‖cutCoeff β α l n * wave n t‖ ≤ a := by
    rw [norm_mul, norm_wave, mul_one]
    exact (norm_cutCoeff_le hβ α hl n).trans
      (div_le_self ha (Real.one_le_sqrt.mpr (by exact_mod_cast hn)))
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by norm_num)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (Nat.primesLE_mono (Nat.floor_mono (Real.exp_le_exp.mpr hu))) (fun _ _ _ => by positivity))
  refine sum_le_sum fun p hp => ?_
  have hpos := (Nat.prime_of_mem_primesLE hp).pos
  exact (norm_add_le _ _).trans (add_le_add (h _ hpos) (h _ (pow_pos hpos 2)))

end MathlibExt.NumberTheory.ShiftedZetaMoments
