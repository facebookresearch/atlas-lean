/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmoothPrimePairsEH.Progressions
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic

/-!
# Scales of the sieve and the dyadic mass

The sieve runs up to `N^(49/100)`. Its square, even after multiplication by a fixed
modulus, fits inside the distribution level `99/100`.
-/

namespace MetaMathlibExt.SmoothPrimePairsEH

open Finset Real Filter Topology Asymptotics

noncomputable section

/-- The sieve cutoff `N^(49/100)`. -/
@[expose] public def radius (N : ℕ) : ℝ := (N : ℝ) ^ (49 / 100 : ℝ)

/-- The integral distribution cutoff at level `99/100`. -/
@[expose] public def level (x : ℝ) : ℕ := ⌊x ^ (99 / 100 : ℝ)⌋₊

/-- The sieve cutoff tends to infinity by `tendsto_rpow_atTop`. -/
public theorem radius_atTop : Tendsto radius atTop atTop := by
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 49 / 100)).comp
    tendsto_natCast_atTop_atTop

/-- With any fixed `W`, the combined moduli eventually fit below the distribution cutoff,
which itself is strictly smaller than `N`. -/
public theorem fits (W : ℕ) : ∀ᶠ N : ℕ in atTop, W * ⌊radius N ^ 2⌋₊ ≤ level N ∧ level N < N := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (W : ℝ)), eventually_gt_atTop 1]
    with N hW hN
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  change (W : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) at hW
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_mul]
    apply (mul_le_mul hW (Nat.floor_le (sq_nonneg (radius N))) (Nat.cast_nonneg _)
      (by positivity)).trans
    unfold radius
    rw [← rpow_mul_natCast hn0.le, ← rpow_add hn0]
    norm_num
  · apply (Nat.floor_lt (by positivity : 0 ≤ (N : ℝ) ^ (99 / 100 : ℝ))).mpr
    simpa using rpow_lt_rpow_of_exponent_lt hn (by norm_num : (99 / 100 : ℝ) < 1)

/-- The ratio of the sieve logarithm to `log(2N)` tends to `49/100`. -/
public theorem radius_ratio :
    Tendsto (fun N : ℕ => log (radius N) / log (2 * N)) atTop (𝓝 (49 / 100)) := by
  have ht := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop
    (log 2)
  have hh := (tendsto_const_nhds (x := (49 / 100 : ℝ))).div
    (ht.add_const 1) (by norm_num)
  rw [zero_add, div_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hl := log_pos hn
  simp only [radius, Function.comp_apply, log_rpow (by positivity : (0 : ℝ) < N),
    log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (N : ℝ) ≠ 0)]
  rw [Pi.div_apply, div_add_one hl.ne', div_div_eq_mul_div]

/-- For sufficiently large `N`, the radius exceeds one, `log N ≥ 1`,
`1 + 2 log (radius N) ≤ log N`, and `log (2N) ≤ 2 log N`. -/
public theorem log_bounds : ∀ᶠ N : ℕ in atTop, 1 < radius N ∧ 1 ≤ log N ∧
    1 + 2 * log (radius N) ≤ log N ∧ log (2 * N) ≤ 2 * log N := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop 50), radius_atTop.eventually
    (eventually_gt_atTop 1), eventually_gt_atTop 0] with N hl hx hn
  change 50 ≤ log N at hl
  refine ⟨hx, by linarith, ?_, ?_⟩
  · rw [radius, log_rpow (by positivity)]
    linarith
  · rw [log_mul (by norm_num) (by positivity)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- For `a < 1`, a fixed multiple of `N^a` times any fixed natural power of `log N`,
divided by `N`, tends to zero by `isLittleO_log_rpow_rpow_atTop`. -/
public theorem log_error_limit (C : ℝ) (k : ℕ) {a : ℝ} (ha : a < 1) :
    Tendsto (fun N : ℕ => C * (N : ℝ) ^ a * log N ^ k / N) atTop (𝓝 0) := by
  have ht := ((isLittleO_log_rpow_rpow_atTop k (sub_pos.mpr ha)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [Function.comp_apply, rpow_natCast, rpow_sub (by positivity : (0 : ℝ) < N),
    rpow_one, div_div_eq_mul_div]
  ring

/-- The explicit nonprime mass bound is at most `4 √2 N^(1/2) log N` eventually. -/
public theorem powerLoss_bound : ∀ᶠ N : ℕ in atTop,
    powerLoss N ≤ 4 * √2 * (N : ℝ) ^ (1 / 2 : ℝ) * log N := by
  filter_upwards [log_bounds] with N h
  rw [powerLoss, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_eq_rpow (N : ℝ)]
  apply (mul_le_mul_of_nonneg_left h.2.2.2 (by positivity)).trans
  exact le_of_eq (by ring)

private theorem lambda_eq {N : ℕ} (hN : 1 ≤ N) :
    lambdaSum N = Chebyshev.psi (2 * N) - Chebyshev.psi (N - 1 : ℕ) := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
    show ⌊(2 : ℝ) * N⌋₊ = 2 * N by norm_cast; exact Nat.floor_natCast _]
  rw [lambdaSum, eq_sub_iff_add_eq, add_comm,
    show Icc 0 (N - 1) = Ico 0 N by ext i; simp; omega,
    show Icc N (2 * N) = Ico N (2 * N + 1) from (Ico_succ_right_eq_Icc _ _).symm,
    show Icc 0 (2 * N) = Ico 0 (2 * N + 1) from (Ico_succ_right_eq_Icc _ _).symm,
    sum_Ico_consecutive _ (Nat.zero_le _) (by omega)]

/-- The inclusive dyadic von Mangoldt mass divided by `N` tends to one, by the prime
number theorem `Chebyshev.isEquivalent_psi_id`. -/
public theorem lambda_limit :
    Tendsto (fun N : ℕ => lambdaSum N / N) atTop (𝓝 1) := by
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (v := id) (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using hx.ne')).mp
        Chebyshev.isEquivalent_psi_id
  have hs := (hp.comp (hn.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).mul_const 2
  have ht := hp.comp (tendsto_atTop_add_const_right _ (-1 : ℝ) hn)
  have hu := ht.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.sub (hn.const_div_atTop 1))
  have hh := hs.sub hu
  norm_num only [mul_one, one_mul, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [lambda_eq (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hn' : (1 : ℝ) < N := by exact_mod_cast hN
  simp only [Function.comp_apply, sub_eq_add_neg]
  have he : (N : ℝ) + -1 ≠ 0 := by linarith
  field_simp

end

end MetaMathlibExt.SmoothPrimePairsEH
