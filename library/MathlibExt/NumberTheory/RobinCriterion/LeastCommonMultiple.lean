/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.LogDivisors

/-!
# The divisor ratio of the initial least common multiple

For each prime up to a real cutoff `x ≥ 1`, the first omitted power exceeds the cutoff and is
at least the prime's square. A shifted telescoping sum bounds the difference between the log
Euler product and the log divisor ratio of the least common multiple through `⌊x⌋` by `8/√x`.
-/

namespace MetaMathlibExt.Robin

private theorem omitted_power {x : ℝ} (hx : 1 ≤ x) {p : ℕ} (hp : p ∈ Nat.primesLE ⌊x⌋₊) :
    -Real.log (1 - (p : ℝ)⁻¹) - primeGain p (Nat.log p ⌊x⌋₊) ≤
      8 * ((p - 1 + Real.sqrt x)⁻¹ - (p + Real.sqrt x)⁻¹ : ℝ) := by
  obtain ⟨hpN, hp⟩ := Nat.mem_primesLE.mp hp
  let a := Nat.log p ⌊x⌋₊
  let t := (p : ℝ) ^ (a + 1)
  have h1 := Nat.log_pos hp.one_lt hpN
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hx0 := zero_lt_one.trans_le hx
  have ht : x < t := by
    have h := (Nat.floor_lt hx0.le).mp (Nat.lt_pow_succ_log_self hp.one_lt ⌊x⌋₊)
    rwa [Nat.cast_pow] at h
  have ht' : (p : ℝ) ^ 2 ≤ t :=
    pow_le_pow_right₀ (by linarith : 1 ≤ (p : ℝ)) (show 2 ≤ a + 1 from Nat.succ_le_succ h1)
  have ht0 : 0 < t := hx0.trans ht
  have ht2 : 2 ≤ t := by nlinarith
  have hq : t⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact (inv_le_inv₀ ht0 (by norm_num)).mpr ht2
  have hr : -Real.log (1 - t⁻¹) ≤ 2 / t := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - t⁻¹))
    rw [Real.log_inv] at h
    refine h.trans (sub_le_iff_le_add.mpr ?_)
    rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - t⁻¹), div_eq_mul_inv]
    nlinarith [inv_pos.mpr ht0]
  rw [primeGain, inv_pow]
  refine le_trans (b := -Real.log (1 - t⁻¹)) (by unfold t a; linarith) (hr.trans ?_)
  have hl : 0 < (p : ℝ) - 1 + Real.sqrt x := by linarith [Real.sqrt_nonneg x]
  have hu : 0 < (p : ℝ) + Real.sqrt x := by positivity
  have hsq : ((p : ℝ) + Real.sqrt x) ^ 2 ≤ 4 * t := by
    nlinarith [sq_nonneg ((p : ℝ) - Real.sqrt x), Real.sq_sqrt hx0.le]
  field_simp
  nlinarith

private theorem telescoping {x : ℝ} (hx : 1 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, 8 * ((p - 1 + Real.sqrt x)⁻¹ - (p + Real.sqrt x)⁻¹ : ℝ) ≤
      8 / Real.sqrt x := by
  let f := fun n : ℕ => -((n : ℝ) + Real.sqrt x)⁻¹
  have hs : Nat.primesLE ⌊x⌋₊ ⊆ Finset.Ioc 0 ⌊x⌋₊ := fun p hp =>
    Finset.mem_Ioc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, (Nat.mem_primesLE.mp hp).1⟩
  have hx0 := zero_lt_one.trans_le hx
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs ?_).trans ?_
  · intro p hp _
    have hp0 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Ioc.mp hp).1
    have ht := Real.sqrt_pos.mpr hx0
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr
      ((inv_le_inv₀ (by positivity) (by linarith)).mpr (by linarith)))
  · rw [← Finset.mul_sum, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine le_trans (b := ∑ n ∈ Finset.range ⌊x⌋₊, (f (n + 1) - f n)) (le_of_eq ?_) ?_
    · symm
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · simp [Finset.mem_Ioc]
      · simp
      · intro i hi
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hi
        exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _
        simp [f, sub_eq_add_neg, add_comm, add_assoc]
    · rw [Finset.sum_range_sub]
      simp only [f, Nat.cast_zero, zero_add]
      linarith [inv_nonneg.mpr (show 0 ≤ (⌊x⌋₊ : ℝ) + Real.sqrt x by positivity)]

/-- At every real `x ≥ 1`, the prime-power sum lies between the log divisor
ratio of the least common multiple through `⌊x⌋` and the log Euler product
over primes at most `x`. The outer values differ by at most `8/√x`. -/
public theorem primePowerSum_sandwich {x : ℝ} (hx : 1 ≤ x) :
    logSigma (Nat.lcmUpto ⌊x⌋₊) ≤ primePowerSum x ∧
    primePowerSum x ≤ (∑ p ∈ Nat.primesLE ⌊x⌋₊, -Real.log (1 - (p : ℝ)⁻¹)) ∧
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, -Real.log (1 - (p : ℝ)⁻¹)) -
      logSigma (Nat.lcmUpto ⌊x⌋₊) ≤ 8 / Real.sqrt x := by
  rw [logSigma_lcmUpto, primePowerSum_eq, ← Finset.sum_sub_distrib]
  exact ⟨Finset.sum_le_sum fun _ hp =>
    sub_nonneg.mp (primePrefix_gap (Nat.two_le_of_mem_primesLE hp) _).1,
    Finset.sum_le_sum fun _ hp => primePrefix_le (Nat.two_le_of_mem_primesLE hp) _,
    (Finset.sum_le_sum fun _ hp => omitted_power hx hp).trans (telescoping hx)⟩

end MetaMathlibExt.Robin
