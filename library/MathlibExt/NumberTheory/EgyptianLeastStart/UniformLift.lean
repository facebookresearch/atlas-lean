/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EgyptianLeastStart.ReciprocalLift
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# One auxiliary start for an entire interval of primes

For all sufficiently large `t`, the lcm through `u = liftStart t` is at least `200000t`.
Given a bound `U` adequate through `100u`, consider the odd primes through `100t`.
A binary cover handles those at most `height u U`. For the larger ones the rational
interval gives a cover with the same bound.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.EgyptianLeastStart

open Filter Real

/-- For real `C` and natural `k`, eventually `C (log x)^k ≤ x` as `x` tends to
infinity, by `isLittleO_log_rpow_rpow_atTop`. -/
lemma scaled_log_pow_le (C : ℝ) (k : ℕ) : ∀ᶠ x : ℝ in atTop, C * log x ^ k ≤ x := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1)).const_mul_left
    C).def (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with x hx hx'
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs, one_mul, abs_of_nonneg hx'] at hx
  exact (le_abs_self _).trans hx

/-- The start used for a single lift through `100t`, rounding `10 log t` up. -/
def liftStart (t : ℕ) : ℕ := ⌈10 * log (t : ℝ)⌉₊

/-- The auxiliary start tends to infinity by `tendsto_natCast_atTop_atTop`,
`Real.tendsto_log_atTop`, and `tendsto_nat_ceil_atTop`. -/
lemma tendsto_liftStart : Tendsto liftStart atTop atTop :=
  tendsto_nat_ceil_atTop.comp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 10))

/-- Eventually `liftStart t ≤ 11 log t` by `Nat.ceil_lt_add_one`. -/
lemma liftStart_le : ∀ᶠ t : ℕ in atTop, (liftStart t : ℝ) ≤ 11 * log t := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)] with t ht
  change 1 ≤ log (t : ℝ) at ht
  exact (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 10 * log t)).le.trans (by linarith)

/-- At the auxiliary start, apply `Chebyshev.psi_ge` and
`Chebyshev.psi_eq_log_lcmUpto` to obtain the required lcm bound for all large `t`. -/
private lemma lcm_lower : ∀ᶠ t : ℕ in atTop, 200000 * t ≤ Nat.lcmUpto (liftStart t) := by
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (log 200000)), eventually_gt_atTop (0 : ℕ),
    tendsto_liftStart.eventually (eventually_ge_atTop 1),
    (hlim.comp tendsto_liftStart).eventually (scaled_log_pow_le 8 1)] with t ht ht' hu hlog
  change log 200000 ≤ log (t : ℝ) at ht
  let u := liftStart t
  change 8 * log ((u : ℝ) + 1) ^ 1 ≤ (u : ℝ) + 1 at hlog
  rw [pow_one] at hlog
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hlo : 10 * log (t : ℝ) ≤ u := Nat.le_ceil _
  have hψ := Chebyshev.psi_ge u
  rw [Chebyshev.psi_eq_log_lcmUpto] at hψ
  have hD : 0 < (Nat.lcmUpto u : ℝ) := by exact_mod_cast Nat.lcmUpto_pos u
  have h : 200000 * (t : ℝ) ≤ Nat.lcmUpto u := by
    rw [← log_le_log_iff (by positivity) hD, log_mul (by norm_num) (by positivity)]
    linarith only [ht, hlog, hu', hlo, hψ, mul_le_mul_of_nonneg_left
      (show (1 : ℝ) / 2 ≤ log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg u)]
  exact_mod_cast h

/-- For all sufficiently large `t`, putting `u = liftStart t`, any positive bound
`U` adequate through `100u` gives a positive bound `height u U` adequate through `100t`. -/
theorem uniform_lift : ∀ᶠ t : ℕ in atTop, ∀ U, Adequate (100 * liftStart t) U →
    Adequate (100 * t) (height (liftStart t) U) := by
  filter_upwards [lcm_lower, tendsto_liftStart.eventually (eventually_ge_atTop 10000)]
    with t hD hu
  intro U hU
  have hN := le_height (liftStart t) hU.1
  refine ⟨by omega, fun p hp ho ht => ?_⟩
  rcases le_or_gt p (height (liftStart t) U) with h | h
  · exact (binary_cover hp ho).mono h
  · exact lift_cover hu hU hp h (by omega)

end MathlibExt.NumberTheory.EgyptianLeastStart
