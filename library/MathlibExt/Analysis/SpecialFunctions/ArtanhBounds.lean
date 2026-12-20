/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Elementary bounds for `tanh` and `artanh`

This file collects calculus facts about the hyperbolic tangent `tanh` and its inverse
`artanh` on `(-1, 1)` that are not in Mathlib.

## Main results

* `Real.hasDerivAt_tanh`, `Real.contDiff_tanh`: `tanh' x = 1 - tanh x ^ 2`, and `tanh` is smooth.
* `Real.abs_tanh_le_abs`: `|tanh x| ≤ |x|`.
* `Real.sub_pow_three_div_three_le_tanh`: `x - x ^ 3 / 3 ≤ tanh x` for `x ≥ 0`.
* `Real.artanh_neg_eq_neg_artanh`, `Real.continuousOn_artanh`: `artanh` is odd and continuous on
  `(-1, 1)`.
* `Real.tanh_half_eq`: `tanh (x / 2) = (1 - exp (-x)) / (1 + exp (-x))`.
* `Real.tanh_eq_one_sub_two_div`, `Real.strictMono_tanh`, `Real.tendsto_tanh_atTop`,
  `Real.tendsto_tanh_atBot`: `tanh x = 1 - 2 / (exp (2 x) + 1)`, `tanh` is strictly increasing,
  and `tanh x → 1` as `x → ∞`, `tanh x → -1` as `x → -∞`.
* `Real.add_pow_three_div_three_le_artanh`, `Real.artanh_le_div_one_sub_sq`:
  `x + x ^ 3 / 3 ≤ artanh x ≤ x / (1 - x ^ 2)` for `0 ≤ x < 1`, and
  `Real.artanh_lt_div_one_sub_sq`: `artanh x < x / (1 - x ^ 2)` for `0 < x < 1`.
* `Real.one_add_sq_div_three_le_artanh_div`, `Real.artanh_div_le_one_div_one_sub_sq`:
  `1 + x ^ 2 / 3 ≤ artanh x / x ≤ 1 / (1 - x ^ 2)` for `0 < |x| < 1`.
* `Real.tendsto_artanh_div_self`: `artanh x / x → 1` as `x → 0`, `x ≠ 0`.
* `Real.tendsto_artanh_nhdsLT_one`: `artanh x → ∞` as `x → 1⁻`.

The series bounds come from `artanh x = ∑ₖ x ^ (2k + 1) / (2k + 1)` for `|x| < 1`
(`Real.hasSum_log_sub_log_of_abs_lt_one`).

## References

* F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*,
  https://dlmf.nist.gov/, Release 1.2.8 (2026-09-15): (4.28.4) `tanh = sinh / cosh`,
  (4.34.3) `tanh' = sech²`, (4.35.12) `sech² = 1 - tanh²`, (4.37.12) `artanh` is odd,
  (4.37.24) `artanh z = (1 / 2) ln ((1 + z) / (1 - z))`, (4.38.5) the power series of
  `artanh`.
-/

@[expose] public section

open Set Filter Topology

namespace Real

/-- **Derivative of the hyperbolic tangent.** `tanh' x = 1 - tanh x ^ 2`.

Source: NIST Digital Library of Mathematical Functions (DLMF), https://dlmf.nist.gov/,
Release 1.2.8 (2026-09-15), Eqs. (4.34.3) and (4.35.12). -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have hc : cosh x ≠ 0 := (cosh_pos x).ne'
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) hc
  have hfun : (sinh / cosh : ℝ → ℝ) = tanh :=
    funext fun y => (tanh_eq_sinh_div_cosh y).symm
  rw [hfun] at h
  convert h using 1
  rw [tanh_eq_sinh_div_cosh, eq_div_iff (pow_ne_zero 2 hc)]
  field_simp

/-- **The hyperbolic tangent is smooth.** `tanh = sinh / cosh` with `cosh > 0`.

Source: NIST Digital Library of Mathematical Functions (DLMF), https://dlmf.nist.gov/,
Release 1.2.8 (2026-09-15), Eq. (4.28.4). -/
theorem contDiff_tanh {n : WithTop ℕ∞} : ContDiff ℝ n tanh := by
  have hfun : (fun y => sinh y / cosh y) = tanh :=
    funext fun y => (tanh_eq_sinh_div_cosh y).symm
  rw [← hfun]
  exact contDiff_sinh.div contDiff_cosh fun y => (cosh_pos y).ne'

/-- **The hyperbolic tangent is nonnegative on `[0, ∞)`.** If `0 ≤ x`, then `0 ≤ tanh x`.

Source: NIST Digital Library of Mathematical Functions (DLMF), https://dlmf.nist.gov/,
Release 1.2.8 (2026-09-15), Eq. (4.28.4). -/
theorem tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tanh x := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_iff.2 hx) (cosh_pos x).le

/-- **The hyperbolic tangent at half the argument.** For every real `x`,
`tanh (x / 2) = (1 - exp (-x)) / (1 + exp (-x))`.

Source: derived here, from `tanh = sinh / cosh` with `sinh y = (exp y - exp (-y)) / 2` and
`cosh y = (exp y + exp (-y)) / 2`. -/
theorem tanh_half_eq (x : ℝ) : tanh (x / 2) = (1 - exp (-x)) / (1 + exp (-x)) := by
  have hu : exp (x / 2) * exp (-(x / 2)) = 1 := by rw [← exp_add]; simp
  have hx : exp (-x) = exp (-(x / 2)) ^ 2 := by rw [← exp_nat_mul]; ring_nf
  have hv := exp_pos (-(x / 2))
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, hx,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination exp (-(x / 2)) * hu

private theorem tanh_two_mul_aux (x : ℝ) : exp (2 * x) = exp x * exp x := by
  rw [two_mul, exp_add]

/-- **The hyperbolic tangent through the exponential.** For every real `x`,
`tanh x = 1 - 2 / (exp (2 * x) + 1)`.

Source: derived here, from `tanh x = (exp x - exp (-x)) / (exp x + exp (-x))`. -/
theorem tanh_eq_one_sub_two_div (x : ℝ) : tanh x = 1 - 2 / (exp (2 * x) + 1) := by
  have h0 : exp x ≠ 0 := (exp_pos x).ne'
  have h1 : exp x + (exp x)⁻¹ ≠ 0 := by positivity
  have h2 : exp x * exp x + 1 ≠ 0 := by positivity
  rw [tanh_eq, exp_neg, tanh_two_mul_aux]
  field_simp
  ring

/-- **The hyperbolic tangent is strictly increasing.** `tanh` is strictly monotone on `ℝ`.

Source: NIST Digital Library of Mathematical Functions (DLMF), https://dlmf.nist.gov/,
Release 1.2.8 (2026-09-15), Eqs. (4.34.3) and (4.35.12): `tanh' = sech² = 1 - tanh² > 0`. -/
theorem strictMono_tanh : StrictMono tanh :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_tanh x).deriv]
    nlinarith [abs_tanh_lt_one x, abs_nonneg (tanh x), sq_abs (tanh x)]

/-- **The hyperbolic tangent at `+∞`.** `tanh x → 1` as `x → ∞`.

Source: derived here, from `tanh x = 1 - 2 / (exp (2 x) + 1)`. -/
theorem tendsto_tanh_atTop : Tendsto tanh atTop (𝓝 1) := by
  have hfun : tanh = fun x : ℝ => 1 - 2 / (exp (2 * x) + 1) := funext tanh_eq_one_sub_two_div
  have hlin : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hexp : Tendsto (fun x : ℝ => exp (2 * x) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1
      (by simpa [Function.comp_def] using tendsto_exp_atTop.comp hlin)
  have h : Tendsto (fun x : ℝ => 2 / (exp (2 * x) + 1)) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hexp
  rw [hfun]
  simpa using tendsto_const_nhds.sub h

/-- **The hyperbolic tangent at `-∞`.** `tanh x → -1` as `x → -∞`.

Source: derived here, from `tendsto_tanh_atTop` and `tanh (-x) = -tanh x`. -/
theorem tendsto_tanh_atBot : Tendsto tanh atBot (𝓝 (-1)) := by
  have h := (tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg
  simpa [Function.comp_def, tanh_neg] using h

private theorem monotone_sub_tanh : Monotone fun y : ℝ => y - tanh y := by
  have hd (y : ℝ) : HasDerivAt (fun y : ℝ => y - tanh y) (1 - (1 - tanh y ^ 2)) y :=
    (hasDerivAt_id' y).sub (hasDerivAt_tanh y)
  refine monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt) fun y => ?_
  rw [(hd y).deriv]
  nlinarith [sq_nonneg (tanh y)]

/-- **The hyperbolic tangent is 1-Lipschitz at the origin.** `|tanh x| ≤ |x|` for every real
`x`.

Source: NIST Digital Library of Mathematical Functions (DLMF), https://dlmf.nist.gov/,
Release 1.2.8 (2026-09-15), Eqs. (4.34.3) and (4.35.12) (`0 < tanh' ≤ 1`), integrated
from `tanh 0 = 0`. -/
theorem abs_tanh_le_abs (x : ℝ) : |tanh x| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · have h := monotone_sub_tanh hx
    simp only [tanh_zero, sub_zero] at h
    rw [abs_of_nonneg (tanh_nonneg hx), abs_of_nonneg hx]
    linarith
  · have h := monotone_sub_tanh hx
    have hn : tanh x ≤ 0 := by
      have := tanh_nonneg (neg_nonneg.2 hx)
      rw [tanh_neg] at this
      linarith
    simp only [tanh_zero, sub_zero] at h
    rw [abs_of_nonpos hn, abs_of_nonpos hx]
    linarith

/-- **Cubic lower bound for the hyperbolic tangent.** If `0 ≤ x`, then
`x - x ^ 3 / 3 ≤ tanh x`.

Source: NIST Digital Library of Mathematical Functions (DLMF), https://dlmf.nist.gov/,
Release 1.2.8 (2026-09-15), Eqs. (4.34.3) and (4.35.12) (`tanh' = 1 - tanh² ≥ 1 - x²` by
`|tanh x| ≤ |x|`), integrated from `tanh 0 = 0`. -/
theorem sub_pow_three_div_three_le_tanh {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 3 ≤ tanh x := by
  have hd (y : ℝ) : HasDerivAt (fun y : ℝ => tanh y - (y - y ^ 3 / 3))
      ((1 - tanh y ^ 2) - (1 - (↑3 * y ^ (3 - 1)) / 3)) y :=
    (hasDerivAt_tanh y).sub ((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 3))
  have hmono : Monotone fun y : ℝ => tanh y - (y - y ^ 3 / 3) := by
    refine monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt) fun y => ?_
    rw [(hd y).deriv]
    have h1 : tanh y ^ 2 ≤ y ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (abs_tanh_le_abs y) 2
      rwa [sq_abs, sq_abs] at this
    norm_num
    linarith
  have h := hmono hx
  simp only [tanh_zero] at h
  norm_num at h
  linarith

/-- **`artanh` is odd.** `artanh (-x) = -artanh x` for every real `x` (with Mathlib's
convention `artanh x = log √((1 + x) / (1 - x))`, valid off `(-1, 1)` too).

Source: NIST Digital Library of Mathematical Functions (DLMF), https://dlmf.nist.gov/,
Release 1.2.8 (2026-09-15), Eq. (4.37.12). -/
theorem artanh_neg_eq_neg_artanh (x : ℝ) : artanh (-x) = -artanh x := by
  have h : (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ := by
    rw [inv_div]
    ring
  simp only [artanh, h, sqrt_inv, log_inv]

/-- **`artanh` is continuous on `(-1, 1)`.** On `(-1, 1)`,
`artanh x = (1 / 2) log ((1 + x) / (1 - x))` with a positive argument of the logarithm.

Source: NIST Digital Library of Mathematical Functions (DLMF), https://dlmf.nist.gov/,
Release 1.2.8 (2026-09-15), Eq. (4.37.24). -/
theorem continuousOn_artanh : ContinuousOn artanh (Ioo (-1) 1) := by
  have hc : ContinuousOn (fun x : ℝ => (1 + x) / (1 - x)) (Ioo (-1) 1) :=
    (continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
      fun x hx => by linarith [hx.2]
  have hl : ContinuousOn (fun x : ℝ => 1 / 2 * log ((1 + x) / (1 - x))) (Ioo (-1) 1) :=
    continuousOn_const.mul (hc.log fun x hx => (div_pos (by linarith [hx.1])
      (by linarith [hx.2])).ne')
  exact hl.congr fun x hx => artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩

private theorem artanh_hasSum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ => (1 / (2 * k + 1)) * x ^ (2 * k + 1)) (artanh x) := by
  have h1 : 0 < 1 + x := by linarith [neg_abs_le x]
  have h2 : 0 < 1 - x := by linarith [le_abs_self x]
  have hs := (hasSum_log_sub_log_of_abs_lt_one hx).mul_left (1 / 2)
  rw [artanh_eq_half_log ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩,
    log_div h1.ne' h2.ne']
  convert hs using 1
  funext k
  ring

/-- **Cubic lower bound for `artanh`.** If `0 ≤ x < 1`, then `x + x ^ 3 / 3 ≤ artanh x`.

Source: NIST Digital Library of Mathematical Functions (DLMF), https://dlmf.nist.gov/,
Release 1.2.8 (2026-09-15), Eq. (4.38.5) (`artanh x = x + x ^ 3 / 3 + x ^ 5 / 5 + ⋯`, with
nonnegative terms when `0 ≤ x < 1`). -/
theorem add_pow_three_div_three_le_artanh {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    x + x ^ 3 / 3 ≤ artanh x := by
  have hx : |x| < 1 := by rwa [abs_of_nonneg h0]
  have hle := sum_le_hasSum (Finset.range 2) (fun k _ => by positivity) (artanh_hasSum hx)
  norm_num [Finset.sum_range_succ] at hle
  linarith

/-- **Geometric upper bound for `artanh`.** If `0 ≤ x < 1`, then `artanh x ≤ x / (1 - x ^ 2)`.

Source: NIST Digital Library of Mathematical Functions (DLMF), https://dlmf.nist.gov/,
Release 1.2.8 (2026-09-15), Eq. (4.38.5), compared termwise with `∑ x ^ (2k + 1)`. -/
theorem artanh_le_div_one_sub_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    artanh x ≤ x / (1 - x ^ 2) := by
  have hx : |x| < 1 := by rwa [abs_of_nonneg h0]
  have hsq : x ^ 2 < 1 := by nlinarith
  have hgeo : HasSum (fun k : ℕ => x * (x ^ 2) ^ k) (x * (1 - x ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hsq).mul_left x
  have hle := hasSum_le (fun k => ?_) (artanh_hasSum hx) hgeo
  · rwa [div_eq_mul_inv]
  · have hk : (1 : ℝ) ≤ 2 * k + 1 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hp : 0 ≤ x ^ (2 * k + 1) := by positivity
    have heq : x * (x ^ 2) ^ k = x ^ (2 * k + 1) := by ring
    rw [heq]
    calc 1 / (2 * (k : ℝ) + 1) * x ^ (2 * k + 1) ≤ 1 * x ^ (2 * k + 1) := by
          gcongr
          exact (div_le_one (by linarith)).2 hk
      _ = x ^ (2 * k + 1) := one_mul _

/-- **Strict geometric upper bound for `artanh`.** If `0 < x < 1`, then
`artanh x < x / (1 - x ^ 2)`.

Source: derived here, from the series `artanh x = ∑ x ^ (2k + 1) / (2k + 1)` behind
`artanh_le_div_one_sub_sq`, compared termwise with `∑ x ^ (2k + 1)` and strictly at the term in
`x ^ 3`. -/
theorem artanh_lt_div_one_sub_sq {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    artanh x < x / (1 - x ^ 2) := by
  have hx : |x| < 1 := by rwa [abs_of_pos h0]
  have hsq : x ^ 2 < 1 := by nlinarith
  have hgeo : HasSum (fun k : ℕ => x * (x ^ 2) ^ k) (x * (1 - x ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hsq).mul_left x
  rw [div_eq_mul_inv]
  refine hasSum_lt (i := 1) (fun k => ?_) ?_ (artanh_hasSum hx) hgeo
  · have hk : (1 : ℝ) ≤ 2 * k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hp : 0 ≤ x ^ (2 * k + 1) := by positivity
    rw [show x * (x ^ 2) ^ k = x ^ (2 * k + 1) by ring]
    calc 1 / (2 * (k : ℝ) + 1) * x ^ (2 * k + 1) ≤ 1 * x ^ (2 * k + 1) := by
          gcongr
          exact (div_le_one (by linarith)).2 hk
      _ = x ^ (2 * k + 1) := one_mul _
  · have h3 : 0 < x ^ 3 := pow_pos h0 3
    norm_num
    nlinarith

/-- **Lower bound for `artanh x / x`.** If `x ≠ 0` and `|x| < 1`, then
`1 + x ^ 2 / 3 ≤ artanh x / x`.

Source: NIST Digital Library of Mathematical Functions (DLMF), https://dlmf.nist.gov/,
Release 1.2.8 (2026-09-15), Eqs. (4.38.5) and (4.37.12). -/
theorem one_add_sq_div_three_le_artanh_div {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    1 + x ^ 2 / 3 ≤ artanh x / x := by
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · have h := add_pow_three_div_three_le_artanh (neg_nonneg.2 hneg.le)
      (by rw [abs_of_neg hneg] at hx; exact hx)
    rw [artanh_neg_eq_neg_artanh] at h
    rw [le_div_iff_of_neg hneg]
    nlinarith
  · have h := add_pow_three_div_three_le_artanh hpos.le (by rwa [abs_of_pos hpos] at hx)
    rw [le_div_iff₀ hpos]
    nlinarith

/-- **Upper bound for `artanh x / x`.** If `x ≠ 0` and `|x| < 1`, then
`artanh x / x ≤ 1 / (1 - x ^ 2)`.

Source: NIST Digital Library of Mathematical Functions (DLMF), https://dlmf.nist.gov/,
Release 1.2.8 (2026-09-15), Eqs. (4.38.5) and (4.37.12). -/
theorem artanh_div_le_one_div_one_sub_sq {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    artanh x / x ≤ 1 / (1 - x ^ 2) := by
  have hsq : x ^ 2 < 1 := by
    have := sq_abs x
    nlinarith [abs_nonneg x]
  have hd : 0 < 1 - x ^ 2 := by linarith
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · have h := artanh_le_div_one_sub_sq (neg_nonneg.2 hneg.le)
      (by rw [abs_of_neg hneg] at hx; exact hx)
    rw [artanh_neg_eq_neg_artanh, neg_sq] at h
    rw [div_le_iff_of_neg hneg]
    have heq : 1 / (1 - x ^ 2) * x = -(-x / (1 - x ^ 2)) := by ring
    rw [heq]
    linarith
  · have h := artanh_le_div_one_sub_sq hpos.le (by rwa [abs_of_pos hpos] at hx)
    rw [div_le_iff₀ hpos]
    calc artanh x ≤ x / (1 - x ^ 2) := h
      _ = 1 / (1 - x ^ 2) * x := by ring

/-- **`artanh x / x → 1` at the origin.** As `x → 0` with `x ≠ 0`, `artanh x / x → 1`.

Source: NIST Digital Library of Mathematical Functions (DLMF), https://dlmf.nist.gov/,
Release 1.2.8 (2026-09-15), Eq. (4.38.5) (`artanh x = x + O(x ^ 3)`). -/
theorem tendsto_artanh_div_self :
    Tendsto (fun x => artanh x / x) (𝓝[≠] 0) (𝓝 1) := by
  have hlow : Tendsto (fun x : ℝ => 1 + x ^ 2 / 3) (𝓝[≠] 0) (𝓝 1) := by
    have : Tendsto (fun x : ℝ => 1 + x ^ 2 / 3) (𝓝 0) (𝓝 (1 + 0 ^ 2 / 3)) :=
      ((continuous_const.add ((continuous_pow 2).div_const 3)).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hup : Tendsto (fun x : ℝ => 1 / (1 - x ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
    have : Tendsto (fun x : ℝ => 1 / (1 - x ^ 2)) (𝓝 0) (𝓝 (1 / (1 - 0 ^ 2))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub ((continuous_pow 2).tendsto 0))
        (by norm_num)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ≠ 0 ∧ |x| < 1 := by
    have h1 : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ≠ 0 := self_mem_nhdsWithin
    have h2 : ∀ᶠ x in 𝓝[≠] (0 : ℝ), |x| < 1 := by
      have : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ Ioo (-1) 1 := Ioo_mem_nhds (by norm_num) (by norm_num)
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun x hx => abs_lt.2 ⟨hx.1, hx.2⟩
    exact h1.and h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · exact hev.mono fun x hx => one_add_sq_div_three_le_artanh_div hx.1 hx.2
  · exact hev.mono fun x hx => artanh_div_le_one_div_one_sub_sq hx.1 hx.2

/-- **`artanh` blows up at `1`.** As `x → 1⁻`, `artanh x → ∞`.

Source: NIST Digital Library of Mathematical Functions (DLMF), https://dlmf.nist.gov/,
Release 1.2.8 (2026-09-15), Eq. (4.37.24). -/
theorem tendsto_artanh_nhdsLT_one : Tendsto artanh (𝓝[<] 1) atTop := by
  have hsub : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ => 1 - x) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      simpa using this.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun x hx => by simpa using hx
  have hlog : Tendsto (fun x : ℝ => 1 / 2 * log (1 - x)⁻¹) (𝓝[<] 1) atTop :=
    (tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hsub)).const_mul_atTop
      (by norm_num)
  refine tendsto_atTop_mono' _ ?_ hlog
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo 0 1 := Ioo_mem_nhdsLT (by norm_num)
  refine hev.mono fun x hx => ?_
  have h1 : 0 < 1 - x := by linarith [hx.2]
  rw [artanh_eq_half_log ⟨by linarith [hx.1], hx.2.le⟩]
  refine mul_le_mul_of_nonneg_left (log_le_log (inv_pos.2 h1) ?_) (by norm_num)
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith [hx.1]) h1.le

end Real
