/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ChiSquare
import MathlibExt.Analysis.SpecialFunctions.Log.Inequalities

/-!
# Laurent–Massart tail bounds for the chi-square law

Let `χ²_d` be the chi-square law with `d ≥ 1` degrees of freedom (`chiSquareMeasure d`). For every
`x ≥ 0`,

* the upper tail: `χ²_d {z | z - d ≥ 2 √(d x) + 2 x} ≤ e^{-x}`
  (`measureReal_chiSquare_upper_tail_le`);
* the lower tail: `χ²_d {z | d - z ≥ 2 √(d x)} ≤ e^{-x}`
  (`measureReal_chiSquare_lower_tail_le`).

These hold for every `x ≥ 0`; on the upper side the deviation grows linearly in `x` for large `x`.
The bound `HighDimensionalStatistics.measureReal_abs_chiSq_mean_sub_one_ge_le` has another form: a
two-sided bound `2 e^{-n t² / 8}` for relative deviations `t ∈ (0, 1)` of the mean of `n` squared
standard normal coordinates.

## Implementation notes

* Both proofs apply the Chernoff bound (`measure_ge_le_exp_mul_mgf`,
  `measure_le_le_exp_mul_mgf`) to the moment generating function
  `E e^{t X} = (1 / (1 - 2t))^{d/2}` for `t < 1/2` (`mgf_chiSquareMeasure_of_lt`).
* Upper tail: with `s = √(d x)`, the tilt is `t = s / (d + 2 s)`, so that
  `1 / (1 - 2t) = (d + 2s) / d`. The bound `log b ≤ (b - b⁻¹) / 2` for `b ≥ 1` (from
  `Real.log_lt_half_sub_inv`) makes the exponent exactly `-x`.
* Lower tail: the tilt is `-s / d`, and `u - u² / 2 ≤ log (1 + u)` for `u ≥ 0` (from Mathlib's
  `Real.le_log_one_add_of_nonneg`) makes the exponent exactly `-x`.

## References

* B. Laurent and P. Massart, *Adaptive estimation of a quadratic functional by model selection*,
  Annals of Statistics, 2000 (not read; unverified).
-/

@[expose] public section

open MeasureTheory Real

namespace ProbabilityTheory

/-- The bound `log b ≤ (b - b⁻¹) / 2` for `b ≥ 1`, from its strict form for `b > 1`. -/
private theorem log_le_half_sub_inv_of_one_le {b : ℝ} (hb : 1 ≤ b) : log b ≤ (b - b⁻¹) / 2 := by
  rcases hb.eq_or_lt with rfl | hb
  · simp
  · exact (log_lt_half_sub_inv hb).le

/-- The bound `u - u² / 2 ≤ log (1 + u)` for `u ≥ 0`, from `2u / (u + 2) ≤ log (1 + u)`. -/
private theorem sub_sq_div_two_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ log (1 + u) := by
  refine le_trans ?_ (le_log_one_add_of_nonneg hu)
  rw [le_div_iff₀ (by linarith)]
  nlinarith [pow_nonneg hu 3]

/-- **Upper tail of the chi-square law.** Let $d \ge 1$ be an integer and let $\chi^2_d$ be the
chi-square law with $d$ degrees of freedom, the gamma law on $\mathbb{R}$ with shape $d/2$ and rate
$1/2$. For every real $x \ge 0$, the set of reals $z$ with $z - d \ge 2\sqrt{dx} + 2x$ has
$\chi^2_d$-probability at most $e^{-x}$: if $X$ has law $\chi^2_d$, then

$$\Pr\bigl(X - d \ge 2\sqrt{dx} + 2x\bigr) \le e^{-x}.$$

Source: derived here. Background: B. Laurent and P. Massart, *Adaptive estimation of a quadratic
functional by model selection*, Annals of Statistics, 2000 (not read; unverified). -/
theorem measureReal_chiSquare_upper_tail_le {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    (chiSquareMeasure d).real {z | 2 * √(d * x) + 2 * x ≤ z - d} ≤ exp (-x) := by
  have := isProbabilityMeasure_chiSquareMeasure hd
  set s := √((d : ℝ) * x) with hs_def
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hs2 : s ^ 2 = d * x := sq_sqrt (by positivity)
  have hD : 0 < (d : ℝ) + 2 * s := by positivity
  set t := s / (d + 2 * s) with ht_def
  have ht0 : 0 ≤ t := div_nonneg hs0 hD.le
  have ht1 : t < 1 / 2 := by
    rw [ht_def, div_lt_iff₀ hD]
    linarith
  have hset : {z : ℝ | 2 * s + 2 * x ≤ z - d} = {z | (d : ℝ) + 2 * s + 2 * x ≤ id z} := by
    ext z
    simp only [Set.mem_ofPred_eq, id]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine (measure_ge_le_exp_mul_mgf _ ht0 ?_).trans ?_
  · simpa using integrable_exp_mul_chiSquareMeasure hd ht1
  rw [mgf_chiSquareMeasure_of_lt hd ht1]
  have hdne : (d : ℝ) ≠ 0 := hd'.ne'
  have hDne : (d : ℝ) + 2 * s ≠ 0 := hD.ne'
  have hb : (1 / 2 : ℝ) / (1 / 2 - t) = (d + 2 * s) / d := by
    rw [div_eq_div_iff (ne_of_gt (by linarith)) hdne, ht_def]
    field_simp
    ring
  have hb1 : 1 ≤ ((d : ℝ) + 2 * s) / d := by
    rw [le_div_iff₀ hd']
    linarith
  rw [hb, rpow_def_of_pos (by linarith), ← exp_add, exp_le_exp]
  have hlog := log_le_half_sub_inv_of_one_le hb1
  have key : -t * ((d : ℝ) + 2 * s + 2 * x) +
      ((((d : ℝ) + 2 * s) / d - (((d : ℝ) + 2 * s) / d)⁻¹) / 2) * ((d : ℝ) / 2) = -x := by
    have hx' : x = s ^ 2 / d := by
      rw [hs2, mul_div_cancel_left₀ _ hd'.ne']
    rw [ht_def, hx']
    field_simp
    ring
  have hmul := mul_le_mul_of_nonneg_right hlog (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)
  linarith

/-- **Lower tail of the chi-square law.** Let $d \ge 1$ be an integer and let $\chi^2_d$ be the
chi-square law with $d$ degrees of freedom, the gamma law on $\mathbb{R}$ with shape $d/2$ and rate
$1/2$. For every real $x \ge 0$, the set of reals $z$ with $d - z \ge 2\sqrt{dx}$ has
$\chi^2_d$-probability at most $e^{-x}$: if $X$ has law $\chi^2_d$, then

$$\Pr\bigl(d - X \ge 2\sqrt{dx}\bigr) \le e^{-x}.$$

Source: derived here. Background: B. Laurent and P. Massart, *Adaptive estimation of a quadratic
functional by model selection*, Annals of Statistics, 2000 (not read; unverified). -/
theorem measureReal_chiSquare_lower_tail_le {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    (chiSquareMeasure d).real {z | 2 * √(d * x) ≤ d - z} ≤ exp (-x) := by
  have := isProbabilityMeasure_chiSquareMeasure hd
  set s := √((d : ℝ) * x) with hs_def
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hs2 : s ^ 2 = d * x := sq_sqrt (by positivity)
  set τ := s / d with hτ_def
  have hτ0 : 0 ≤ τ := div_nonneg hs0 hd'.le
  have ht : -τ < 1 / 2 := by linarith
  have hset : {z : ℝ | 2 * s ≤ d - z} = {z | id z ≤ (d : ℝ) - 2 * s} := by
    ext z
    simp only [Set.mem_ofPred_eq, id]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine (measure_le_le_exp_mul_mgf _ (neg_nonpos.2 hτ0) ?_).trans ?_
  · simpa using integrable_exp_mul_chiSquareMeasure hd ht
  rw [mgf_chiSquareMeasure_of_lt hd ht]
  have hdne : (d : ℝ) ≠ 0 := hd'.ne'
  have hb : (1 / 2 : ℝ) / (1 / 2 - -τ) = (1 + 2 * τ)⁻¹ := by
    rw [inv_eq_one_div, div_eq_div_iff (ne_of_gt (by linarith)) (by positivity)]
    ring
  rw [hb, rpow_def_of_pos (by positivity), log_inv, ← exp_add, exp_le_exp]
  have hlog := sub_sq_div_two_le_log_one_add (by positivity : (0 : ℝ) ≤ 2 * τ)
  have key : τ * ((d : ℝ) - 2 * s) - (2 * τ - (2 * τ) ^ 2 / 2) * ((d : ℝ) / 2) = -x := by
    have hx' : x = s ^ 2 / d := by
      rw [hs2, mul_div_cancel_left₀ _ hd'.ne']
    rw [hτ_def, hx']
    field_simp
    ring
  have hmul := mul_le_mul_of_nonneg_right hlog (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)
  nlinarith

end ProbabilityTheory
