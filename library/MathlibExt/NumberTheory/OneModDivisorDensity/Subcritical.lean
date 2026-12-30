/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OneModDivisorDensity.FiniteSubcritical
import MathlibExt.NumberTheory.OneModDivisorDensity.Mertens
import MathlibExt.NumberTheory.TotientLogLowerBound
import MathlibExt.NumberTheory.OneModDivisorDensity.CutoffScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Vanishing density below the critical exponent

A power saving from the divisor budget dominates the logarithmic losses in the
residue-class prime bound.
-/

namespace MathlibExt.NumberTheory.OneModDivisorDensity

open Finset Real Filter OneModDivisorDensityErdosProblem697Wanted
open scoped Topology

private theorem inv_totient_bound {m : ℕ} (hm : 2 ≤ m) :
    (m.totient : ℝ)⁻¹ ≤ (1 + log m / log 2) / m := by
  have hφ : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hm0 : 0 < m := by omega
  have h2 : 0 < log 2 := log_pos one_lt_two
  have hpow := Nat.pow_log_le_self 2 hm0.ne'
  have hle := log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 m)
    (by exact_mod_cast hpow : (2 : ℝ) ^ Nat.log 2 m ≤ m)
  rw [log_pow] at hle
  rw [← one_div, div_le_div_iff₀ hφ (Nat.cast_pos.mpr hm0), one_mul]
  exact (Nat.totient_mul_one_add_log_ge m hm0).trans (mul_le_mul_of_nonneg_right
    (add_le_add_right ((le_div_iff₀ h2).mpr hle) 1) hφ.le)

private theorem marked_bound {m : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ log m) {α c : ℝ} (hα : 0 < α)
    (hc : 0 < c) :
    (2 : ℝ) ^ ⌊c * log m⌋₊ * (4 / (m.totient : ℝ) *
      (1 + log (log (exp ((m : ℝ) ^ α)) / log ((m : ℝ) ^ 4)))) ≤
      (4 * (1 + 1 / log 2) * (1 + α)) * log m ^ 2 * exp (-(1 - c * log 2) * log m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hl0 : 0 < log m := zero_lt_one.trans_le hl
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hw : (2 : ℝ) ^ ⌊c * log m⌋₊ ≤ exp (c * log 2 * log m) := by
    rw [← exp_log (by positivity : 0 < (2 : ℝ) ^ ⌊c * log m⌋₊), exp_le_exp, log_pow]
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hc.le hl0.le)) hl2.le).trans_eq
      (by ring)
  have hlog : log (log (exp ((m : ℝ) ^ α)) / log ((m : ℝ) ^ 4)) ≤ α * log m := by
    rw [log_exp, log_pow, log_div (rpow_pos_of_pos hm0 _).ne' (by positivity), log_rpow hm0]
    have h := log_nonneg (show 1 ≤ (4 : ℝ) * log m by linarith)
    norm_num
    linarith
  have hprod : 4 / (m.totient : ℝ) * (1 + log (log (exp ((m : ℝ) ^ α)) / log ((m : ℝ) ^ 4))) ≤
      (4 * ((1 + 1 / log 2) * log m) / m) * ((1 + α) * log m) := by
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) (by positivity))
    apply mul_le_mul _ (by nlinarith) (by positivity) (by positivity)
    rw [div_eq_mul_inv 4]
    calc
      _ ≤ 4 * ((1 + log m / log 2) / m) :=
        mul_le_mul_of_nonneg_left (inv_totient_bound hm) (by norm_num)
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hm0.le
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [add_mul, one_mul, one_div, div_eq_inv_mul]
        linarith
  apply (mul_le_mul_of_nonneg_left hprod (by positivity)).trans
  apply (mul_le_mul_of_nonneg_right hw (by positivity)).trans_eq
  rw [show -(1 - c * log 2) * log m = c * log 2 * log m + -log m by ring, exp_add, exp_neg,
    exp_log hm0]
  ring

private theorem cutoff_bounds {α c : ℝ} (hα : 1 ≤ α) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ 4 ≤ exp ((m : ℝ) ^ α) ∧
      (((m ^ 4) ^ ⌊c * log m⌋₊ : ℕ) : ℝ) < exp ((m : ℝ) ^ (1 / 2 : ℝ)) := by
  filter_upwards [logpow_eventually_lt 4 1 (zero_lt_one.trans_le hα),
    logpow_eventually_lt (4 * c) 2 (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_ge_atTop (2 : ℕ)] with m h1 h2 hm
  have hpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog := log_natCast_nonneg m
  constructor
  · apply (log_le_iff_le_exp (pow_pos hpos _)).mp
    rw [log_pow]
    simpa using h1.le
  · push_cast
    apply (log_lt_iff_lt_exp (pow_pos (pow_pos hpos _) _)).mp
    rw [log_pow, log_pow]
    have hk := Nat.floor_le (mul_nonneg hc.le hlog)
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right hk hlog]

private theorem mertens_at_scale {α : ℝ} (C : ℝ)
    (hC : ∀ N : ℕ, 2 ≤ N → |(∑ p ∈ N.primesLE, (p : ℝ)⁻¹) - log (log N)| ≤ C)
    {m : ℕ} (hm : 2 ≤ m) (hX : (m : ℝ) ^ 4 ≤ exp ((m : ℝ) ^ α)) :
    (∑ p ∈ (⌊exp ((m : ℝ) ^ α)⌋₊).primesLE, (p : ℝ)⁻¹) ≤ α * log m + C := by
  let X := exp ((m : ℝ) ^ α)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn : 2 ≤ ⌊X⌋₊ := (show 2 ≤ m ^ 4 by nlinarith [Nat.pow_le_pow_left hm 4]).trans
    (Nat.le_floor (by exact_mod_cast hX))
  have hn' : (1 : ℝ) < ⌊X⌋₊ := by exact_mod_cast hn
  have hlog := log_le_log (log_pos hn') (log_le_log (zero_lt_one.trans hn')
    (Nat.floor_le (exp_pos _).le))
  have he : log (log X) = α * log m := by simp only [X, log_exp, log_rpow hm0]
  change _ ≤ log (log X) at hlog
  rw [he] at hlog
  linarith [(abs_le.mp (hC _ hn)).2]

/-- **Vanishing below Hall's exponent.** For each real $\alpha<1/\log 2$, the natural
density of the integers having a divisor $d\equiv1\pmod m$ with $1<d<\exp(m^\alpha)$
tends to zero as $m\to\infty$. -/
public theorem tendsto_oneModDensity_zero {α : ℝ} (hα : α < 1 / log 2) :
    Tendsto (fun m : ℕ ↦ oneModDensity m α) atTop (𝓝 0) := by
  by_cases hsmall : α < 1
  · exact tendsto_oneModDensity_zero_of_lt_one hsmall
  have ha := le_of_not_gt hsmall
  have ha0 := zero_lt_one.trans_le ha
  obtain ⟨b, hab, hb⟩ := exists_between hα
  obtain ⟨c, hbc, hc⟩ := exists_between hb
  have hb0 := ha0.trans hab
  have hc0 := hb0.trans hbc
  let t := log (b / α)
  have ht : 0 < t := log_pos ((one_lt_div ha0).mpr hab)
  have het : exp t = b / α := exp_log (div_pos hb0 ha0)
  let d := t * b - (exp t - 1) * α
  have hd : 0 < d := by
    have h := log_lt_sub_one_of_pos (div_pos ha0 hb0) (ne_of_lt ((div_lt_one hb0).mpr hab))
    have hlog : log (α / b) = -t := by rw [show α / b = (b / α)⁻¹ by simp, log_inv]
    rw [hlog] at h
    dsimp only [d]
    rw [het, sub_mul, div_mul_cancel₀ _ ha0.ne']
    nlinarith [(lt_div_iff₀ hb0).mp (show -t + 1 < α / b by linarith)]
  obtain ⟨C, hC⟩ := prime_reciprocal_sum_bounded_error
  let D := 4 * (1 + 1 / log 2) * (1 + α)
  have hd' : 0 < 1 - c * log 2 := sub_pos.mpr ((lt_div_iff₀ (log_pos one_lt_two)).mp hc)
  have herr := logpow_decay (exp ((exp t - 1) * C)) 0 hd
  have hinv := (log_growth.const_mul_atTop (sub_pos.mpr hbc)).inv_tendsto_atTop
  have hlim := (tendsto_oneModDensity_zero_of_lt_one (by norm_num : (1 / 2 : ℝ) < 1)).add
    (herr.add hinv)
  have hlim' := hlim.add (logpow_decay D 2 hd')
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [pow_zero, mul_one, Pi.add_apply, zero_add, add_zero] using hlim')
  · filter_upwards with m
    rw [oneModDensity_eq_period (Nat.factorial_pos ⌊exp ((m : ℝ) ^ α)⌋₊)
      (fun d _ hd hX ↦ Nat.dvd_factorial (by omega) (Nat.le_floor hX.le))]
    positivity
  · filter_upwards [eventually_ge_atTop (2 : ℕ), log_growth.eventually_ge_atTop 1,
      cutoff_bounds ha hc0] with m hm hl hcut
    have hl0 := zero_lt_one.trans_le hl
    have heq : b * log m + (c - b) * log m = c * log m := by ring
    have hβ := exp_le_exp.mpr (rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ m by omega) : 1 ≤ (m : ℝ)) (by linarith : (1 / 2 : ℝ) ≤ α))
    have hbound := subcritical_finite_bound hm α (1 / 2) (b * log m)
      (mul_pos (sub_pos.mpr hbc) hl0) ht hcut.1 hβ (heq ▸ hcut.2)
    rw [heq] at hbound
    apply hbound.trans
    apply add_le_add _ (marked_bound hm hl ha0 hc0)
    apply add_le_add le_rfl (add_le_add _ (by simp only [one_div, Pi.inv_apply, le_refl]))
    rw [← exp_add]
    apply exp_le_exp.mpr
    have hx := mul_le_mul_of_nonneg_left (mertens_at_scale (α := α) C hC hm hcut.1)
      (sub_nonneg.mpr (one_le_exp ht.le))
    dsimp [d]
    linarith

end MathlibExt.NumberTheory.OneModDivisorDensity
