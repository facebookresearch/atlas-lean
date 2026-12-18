/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LinearBirthDeathTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Expected number of births in the linear birth–death process

In the linear birth–death process every individual independently gives birth at rate `b ≥ 0` and
dies at rate `d ≥ 0`. Started from `x` individuals, the population has mean size
`m(t) = ∑_y y p(x → y, t) = x e^{(b-d)t}` at every time `t ≥ 0`
(`MathlibExt.Probability.LinearBirthDeath.hasSum_mul_transitionProb`). The expected number of
births on `[0, T]` is taken to be the integral `B(T) = ∫₀ᵀ b m(t) dt` of the birth rate `b` times
the mean size (`expectedBirths`).

## Main definitions

* `expectedBirths b d T x`: `B(T) = ∫₀ᵀ b m(t) dt`.

## Main results

In the first four results `0 ≤ b`, `0 ≤ d` and `0 ≤ T`.

* `expectedBirths_eq_integral`: `B(T) = ∫₀ᵀ b x e^{(b-d)t} dt`.
* `expectedBirths_eq_of_ne`: `B(T) = b x (e^{(b-d)T} - 1) / (b - d)` for `b ≠ d`.
* `expectedBirths_self`: `B(T) = b x T` for `b = d`.
* `expectedBirths_eq_mul_one_sub`: `B(T) = (b x e^{(b-d)T} / (b - d)) (1 - e^{-(b-d)T})` for
  `b ≠ d`; for `d < b`, `B(T)` is thus the count `b x e^{(b-d)T} / (b - d)` less the fraction
  `e^{-(b-d)T}` of it.
* `tendsto_expectedBirths_div`: for `0 ≤ d < b` and `x ≥ 1`, the ratio of `B(T)` to
  `b x e^{(b-d)T} / (b - d)` tends to `1` as `T → ∞`.

## References

* D. G. Kendall, *On the generalized "birth-and-death" process*, Ann. Math. Statist. 19 (1948),
  1–15 (the mean size).
* A. N. Hata, M. J. Niederst, H. L. Archibald et al., *Tumor cells can follow distinct
  evolutionary paths to become resistant to epidermal growth factor receptor inhibition*,
  Nat. Med. 22 (2016), 262–269, <https://doi.org/10.1038/nm.4040>, Online Methods ("Mathematical
  modeling of evolution of T790M from drug tolerant cells"), which estimates the number of birth
  events on `[0, T]` by `b x e^{(b-d)T} / (b - d)`.
-/

@[expose] public section

open Real Filter Topology

namespace MathlibExt.Probability.LinearBirthDeath

/-- **Expected number of births on `[0, T]`.** For per-capita birth rate `b`, death rate `d` and
`x` individuals at time `0`, `expectedBirths b d T x` is `B(T) = ∫₀ᵀ b m(t) dt`, where
`m(t) = ∑_y y p(x → y, t)` is the mean size at time `t` and `p(x → y, t)`
(`transitionProb b d t x y`) is the probability that the linear birth–death population started
from `x` individuals has `y` individuals at time `t`; for `0 ≤ b`, `0 ≤ d` and `0 ≤ t`,
`m(t) = x e^{(b-d)t}` (`hasSum_mul_transitionProb`). Each individual gives birth at rate `b`, and
`B(T)` is taken as the expected number of birth events on `[0, T]`. Meaningful for `0 ≤ b`,
`0 ≤ d` and `0 ≤ T`. -/
noncomputable def expectedBirths (b d T : ℝ) (x : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..T, b * ∑' y : ℕ, (y : ℝ) * transitionProb b d t x y

variable {b d T : ℝ}

/-- **The expected number of births as an integral of the mean size.** For `0 ≤ b`, `0 ≤ d`,
`0 ≤ T` and `x` individuals at time `0`, `B(T) = ∫₀ᵀ b x e^{(b-d)t} dt`. -/
theorem expectedBirths_eq_integral (hb : 0 ≤ b) (hd : 0 ≤ d) (hT : 0 ≤ T) (x : ℕ) :
    expectedBirths b d T x = ∫ t in (0 : ℝ)..T, b * (x * exp ((b - d) * t)) := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hT] at ht
  rw [(hasSum_mul_transitionProb hb hd ht.1 x).tsum_eq]

/-- `∫₀ᵀ e^{c t} dt = (e^{c T} - 1) / c` for `c ≠ 0`. -/
private lemma integral_exp_mul {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, exp (c * t) = (exp (c * T) - 1) / c := by
  rw [intervalIntegral.integral_comp_mul_left (fun s ↦ exp s) hc, integral_exp, mul_zero,
    exp_zero, smul_eq_mul, inv_mul_eq_div]

/-- **Closed form of the expected number of births, `b ≠ d`.** For `0 ≤ b`, `0 ≤ d`, `0 ≤ T`,
`b ≠ d` and `x` individuals at time `0`, `B(T) = b x (e^{(b-d)T} - 1) / (b - d)`. -/
theorem expectedBirths_eq_of_ne (hb : 0 ≤ b) (hd : 0 ≤ d) (hT : 0 ≤ T) (hbd : b ≠ d) (x : ℕ) :
    expectedBirths b d T x = b * x * (exp ((b - d) * T) - 1) / (b - d) := by
  have hc : b - d ≠ 0 := sub_ne_zero.2 hbd
  rw [expectedBirths_eq_integral hb hd hT]
  simp_rw [← mul_assoc]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul hc, mul_div_assoc]

/-- **Closed form of the expected number of births, `b = d`.** For `0 ≤ b`, `0 ≤ T` and `x`
individuals at time `0`, with equal birth and death rates `b`, `B(T) = b x T`. -/
theorem expectedBirths_self (hb : 0 ≤ b) (hT : 0 ≤ T) (x : ℕ) :
    expectedBirths b b T x = b * x * T := by
  rw [expectedBirths_eq_integral hb hb hT]
  simp only [sub_self, zero_mul, exp_zero, mul_one, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]
  ring

/-- **The expected number of births against `b x e^{(b-d)T} / (b - d)`.** For `0 ≤ b`, `0 ≤ d`,
`0 ≤ T`, `b ≠ d` and `x` individuals at time `0`,
`B(T) = (b x e^{(b-d)T} / (b - d)) (1 - e^{-(b-d)T})`. When `d < b`, `0 < e^{-(b-d)T} ≤ 1`, so
`B(T)` is the count `b x e^{(b-d)T} / (b - d)` less the fraction `e^{-(b-d)T}` of it, and that
count is the large-time form of `B(T)` (`tendsto_expectedBirths_div`). -/
theorem expectedBirths_eq_mul_one_sub (hb : 0 ≤ b) (hd : 0 ≤ d) (hT : 0 ≤ T) (hbd : b ≠ d)
    (x : ℕ) : expectedBirths b d T x =
      b * x * exp ((b - d) * T) / (b - d) * (1 - exp (-((b - d) * T))) := by
  rw [expectedBirths_eq_of_ne hb hd hT hbd, exp_neg]
  have := exp_pos ((b - d) * T)
  field_simp

/-- **The expected number of births grows like `b x e^{(b-d)T} / (b - d)`.** For `0 ≤ d < b`
and `x ≥ 1` individuals at time `0`, the ratio of `B(T)` to `b x e^{(b-d)T} / (b - d)` tends to
`1` as `T → ∞`. -/
theorem tendsto_expectedBirths_div (hd : 0 ≤ d) (hdb : d < b) {x : ℕ} (hx : x ≠ 0) :
    Tendsto (fun T ↦ expectedBirths b d T x / (b * x * exp ((b - d) * T) / (b - d))) atTop
      (𝓝 1) := by
  have hb : 0 < b := hd.trans_lt hdb
  have hc : 0 < b - d := sub_pos.2 hdb
  have hx' : (0 : ℝ) < x := Nat.cast_pos.2 (Nat.pos_of_ne_zero hx)
  have he : Tendsto (fun T ↦ exp (-((b - d) * T))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  have key : Tendsto (fun T ↦ 1 - exp (-((b - d) * T))) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub he
  rw [sub_zero] at key
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hpos : 0 < b * x * exp ((b - d) * T) / (b - d) := by positivity
  rw [expectedBirths_eq_mul_one_sub hb.le hd hT hdb.ne', mul_div_cancel_left₀ _ hpos.ne']

end MathlibExt.Probability.LinearBirthDeath
