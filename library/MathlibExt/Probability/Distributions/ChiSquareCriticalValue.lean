/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ChiSquare
public import MathlibExt.Probability.Quantile
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
import MathlibExt.Probability.CdfContinuityPoints
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Critical values of chi-square tests

For a natural number `p` and a level `α`, the upper critical value `c_{p,α}` of the chi-square
law `χ²_p` is its `(1 - α)`-quantile, `chiSquareCriticalValue p α`. A test that rejects when a
statistic with law `χ²_p` exceeds `c_{p,α}` has size exactly `α`. With two degrees of freedom the
chi-square law is the exponential law with rate `1/2`, so `P(χ²₂ > c) = exp (-c/2)` for `c ≥ 0`
and `c_{2,α} = -2 log α`. In particular `c_{2,5%} = 2 log 20` lies in `(5.99, 5.995)` and
`c_{2,1%} = 2 log 100` in `(9.21, 9.215)`: these are the critical values `5.99` and `9.21` of
likelihood-ratio tests with two degrees of freedom.

## Main results

* `chiSquareCriticalValue`: the upper critical value `c_{p,α}` of `χ²_p`.
* `continuous_cdf_chiSquareMeasure`: the cumulative distribution function of `χ²_p` is
  continuous for `p > 0`.
* `chiSquareSurvival_chiSquareCriticalValue`, `measure_chiSquareCriticalValue_lt_of_hasLaw`:
  `P(χ²_p > c_{p,α}) = α` for `p > 0` and `0 < α < 1`.
* `chiSquareMeasure_two`, `cdf_chiSquareMeasure_two`, `chiSquareSurvival_two`: `χ²₂` is the
  exponential law with rate `1/2`, with survival function `exp (-c/2)` on `c ≥ 0`.
* `chiSquareCriticalValue_two`: `c_{2,α} = -2 log α` for `0 < α < 1`.
* `chiSquareCriticalValue_two_five_percent`, `chiSquareCriticalValue_two_one_percent`: the
  two-decimal values `5.99` and `9.21`.

## References

* S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
  Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection
  of Adaptive Molecular Evolution Under Models of Codon Substitution" and Table 3.
-/

open MeasureTheory Set Real

namespace ProbabilityTheory

@[expose] public section

noncomputable section

/-- **Upper critical value of a chi-square law.** For a natural number $p$ and a level $\alpha$,
the upper critical value $c_{p,\alpha}$ of the chi-square law $\chi^2_p$
(`ProbabilityTheory.chiSquareMeasure p`) is its $(1 - \alpha)$-quantile,
$c_{p,\alpha} = \inf \lbrace x \in \mathbb{R} : 1 - \alpha \le F_p(x) \rbrace$ for
$0 < \alpha < 1$, where $F_p$ is the cumulative distribution function of $\chi^2_p$
(`ProbabilityTheory.cdfQuantile (chiSquareMeasure p) (1 - α)`). For $\alpha \notin (0, 1)$ the
convention of `ProbabilityTheory.cdfQuantile` gives the value $0$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol,
"Site Models With Heterogeneous ω Across Sites", Table 3, note (critical values as chi-square
quantiles, computed with `qchisq` in R). -/
def chiSquareCriticalValue (p : ℕ) (α : ℝ) : ℝ :=
  cdfQuantile (chiSquareMeasure p) (1 - α)

private lemma measure_Ioi_eq_ofReal_one_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) : μ (Ioi x) = ENNReal.ofReal (1 - cdf μ x) := by
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf,
    ENNReal.ofReal_sub _ (cdf_nonneg μ x), ENNReal.ofReal_one]

private lemma one_sub_mem_Ioo {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) : 1 - α ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- **The chi-square cumulative distribution function is continuous.** For every natural number
$p > 0$, the cumulative distribution function $x \mapsto \chi^2_p((-\infty, x])$ of the
chi-square law with $p$ degrees of freedom is continuous on $\mathbb{R}$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol,
"Site Models With Heterogeneous ω Across Sites", Table 3, note (chi-square critical values). -/
theorem continuous_cdf_chiSquareMeasure {p : ℕ} (hp : 0 < p) :
    Continuous (cdf (chiSquareMeasure p)) := by
  have := isProbabilityMeasure_chiSquareMeasure hp
  refine continuous_iff_continuousAt.2 fun x => ?_
  exact (MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero
    _ x).2 (chiSquareMeasure_singleton p x)

/-- **A chi-square critical value is exceeded with probability α.** For every natural number
$p > 0$ and every level $0 < \alpha < 1$, the chi-square law with $p$ degrees of freedom gives
the half-line beyond the upper critical value mass $\alpha$:
$\chi^2_p((c_{p,\alpha}, \infty)) = \alpha$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol,
"Site Models With Heterogeneous ω Across Sites", Table 3, note (critical values at the 5% and
1% significance levels). -/
theorem chiSquareSurvival_chiSquareCriticalValue {p : ℕ} (hp : 0 < p) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    chiSquareSurvival p (chiSquareCriticalValue p α) = ENNReal.ofReal α := by
  have := isProbabilityMeasure_chiSquareMeasure hp
  rw [chiSquareSurvival, chiSquareCriticalValue, measure_Ioi_eq_ofReal_one_sub_cdf,
    cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_chiSquareMeasure hp) (one_sub_mem_Ioo hα),
    sub_sub_cancel]

/-- **Size of a chi-square test.** Let $T$ be a real random variable on a measure space
$(\Omega, P)$ whose law under $P$ is the chi-square law with $p > 0$ degrees of freedom, and let
$0 < \alpha < 1$. The test that rejects when $T$ exceeds the upper critical value $c_{p,\alpha}$
rejects with probability exactly $\alpha$: $P\lbrace c_{p,\alpha} < T \rbrace = \alpha$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section
"Detection of Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph
(chi-square test of the likelihood-ratio statistic). -/
theorem measure_chiSquareCriticalValue_lt_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Ω → ℝ} {p : ℕ} (hT : HasLaw T (chiSquareMeasure p) P) (hp : 0 < p)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    P {ω | chiSquareCriticalValue p α < T ω} = ENNReal.ofReal α := by
  rw [hT.measure_eq (p := fun x => chiSquareCriticalValue p α < x) measurableSet_Ioi]
  exact chiSquareSurvival_chiSquareCriticalValue hp hα

/-- **The chi-square law with two degrees of freedom is exponential.** The chi-square law with
$2$ degrees of freedom, the gamma law with shape $1$ and rate $1/2$, is the exponential law with
rate $1/2$: $\chi^2_2 = \mathrm{Exp}(1/2)$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section
"Detection of Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph
(chi-square tests with 2 degrees of freedom). -/
theorem chiSquareMeasure_two : chiSquareMeasure 2 = expMeasure (1 / 2) := by
  rw [chiSquareMeasure, expMeasure]
  norm_num

/-- **Cumulative distribution function of the chi-square law with two degrees of freedom.** For
every real $x$, $\chi^2_2((-\infty, x]) = 1 - e^{-x/2}$ if $x \ge 0$ and $0$ if $x < 0$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section
"Detection of Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph
(chi-square tests with 2 degrees of freedom). -/
theorem cdf_chiSquareMeasure_two (x : ℝ) :
    cdf (chiSquareMeasure 2) x = if 0 ≤ x then 1 - exp (-(x / 2)) else 0 := by
  rw [chiSquareMeasure_two, cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1 / 2),
    show (1 / 2 : ℝ) * x = x / 2 by ring]

/-- **Survival function of the chi-square law with two degrees of freedom.** For every real
$c \ge 0$, $\chi^2_2((c, \infty)) = e^{-c/2}$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section
"Detection of Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph
(chi-square tests with 2 degrees of freedom). -/
theorem chiSquareSurvival_two {c : ℝ} (hc : 0 ≤ c) :
    chiSquareSurvival 2 c = ENNReal.ofReal (exp (-(c / 2))) := by
  have := isProbabilityMeasure_chiSquareMeasure (p := 2) (by norm_num)
  rw [chiSquareSurvival, measure_Ioi_eq_ofReal_one_sub_cdf, cdf_chiSquareMeasure_two]
  simp only [hc, ↓reduceIte, sub_sub_cancel]

/-- **Critical values of the chi-square law with two degrees of freedom.** For every level
$0 < \alpha < 1$, the upper critical value of $\chi^2_2$ is $c_{2,\alpha} = -2 \log \alpha$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section
"Detection of Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph
(critical values with 2 degrees of freedom). -/
theorem chiSquareCriticalValue_two {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    chiSquareCriticalValue 2 α = -2 * log α := by
  have hu := one_sub_mem_Ioo hα
  have hlog : log α < 0 := log_neg hα.1 hα.2
  have hc : 0 ≤ -2 * log α := by linarith
  have hexp : exp (-(-2 * log α / 2)) = α := by
    rw [show -(-2 * log α / 2) = log α by ring, exp_log hα.1]
  apply le_antisymm
  · rw [chiSquareCriticalValue, cdfQuantile_le_iff _ hu, cdf_chiSquareMeasure_two]
    simp only [hc, ↓reduceIte, hexp, le_refl]
  · by_contra h
    have hlt : chiSquareCriticalValue 2 α < -2 * log α := lt_of_not_ge h
    have hmem : 1 - α ≤ cdf (chiSquareMeasure 2) (chiSquareCriticalValue 2 α) :=
      cdfQuantile_mem (chiSquareMeasure 2) hu
    rw [cdf_chiSquareMeasure_two] at hmem
    split_ifs at hmem with h0
    · have : α < exp (-(chiSquareCriticalValue 2 α / 2)) :=
        calc α = exp (-(-2 * log α / 2)) := hexp.symm
          _ < exp (-(chiSquareCriticalValue 2 α / 2)) := exp_lt_exp.2 (by linarith)
      linarith
    · linarith [hu.1]

private lemma exp_one_pow_three_lt : exp 1 ^ 3 < 20.0856 := by
  have h := exp_one_lt_d9
  calc exp 1 ^ 3 < 2.7182818286 ^ 3 := by gcongr
    _ < 20.0856 := by norm_num

private lemma lt_exp_one_pow_three : 20.0855 < exp 1 ^ 3 := by
  have h := exp_one_gt_d9
  calc (20.0855 : ℝ) < 2.7182818283 ^ 3 := by norm_num
    _ < exp 1 ^ 3 := by gcongr

private lemma exp_one_pow_five_lt : exp 1 ^ 5 < 148.41316 := by
  have h := exp_one_lt_d9
  calc exp 1 ^ 5 < 2.7182818286 ^ 5 := by gcongr
    _ < 148.41316 := by norm_num

private lemma lt_exp_one_pow_five : 148.41315 < exp 1 ^ 5 := by
  have h := exp_one_gt_d9
  calc (148.41315 : ℝ) < 2.7182818283 ^ 5 := by norm_num
    _ < exp 1 ^ 5 := by gcongr

private lemma exp_add_eq_exp_one_pow {x y : ℝ} (n : ℕ) (h : x + y = n) :
    exp x * exp y = exp 1 ^ n := by
  rw [← exp_add, ← exp_nat_mul, h, mul_one]

/-- **The 5% critical value with two degrees of freedom is 5.99.** The upper $5\%$ critical
value of the chi-square law with $2$ degrees of freedom, $c_{2,0.05} = 2 \log 20$, satisfies
$5.99 < c_{2,0.05} < 5.995$, so it is $5.99$ to two decimals.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section
"Detection of Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph,
and Table 3, note ($\chi^2_{2,5\%} = 5.99$). -/
theorem chiSquareCriticalValue_two_five_percent :
    5.99 < chiSquareCriticalValue 2 (5 / 100) ∧ chiSquareCriticalValue 2 (5 / 100) < 5.995 := by
  rw [chiSquareCriticalValue_two ⟨by norm_num, by norm_num⟩,
    show (5 / 100 : ℝ) = 20⁻¹ by norm_num, log_inv]
  have hlow : exp 2.995 < 20 := by
    have h1 := exp_add_eq_exp_one_pow (x := 2.995) (y := 0.005) 3 (by norm_num)
    have h2 : 1.005 ≤ exp 0.005 := by linarith [add_one_le_exp (0.005 : ℝ)]
    have h3 := exp_one_pow_three_lt
    have h4 := exp_pos 2.995
    nlinarith
  have hup : 20 < exp 2.9975 := by
    have h1 := exp_add_eq_exp_one_pow (x := 2.9975) (y := 0.0025) 3 (by norm_num)
    have h2 : exp 0.0025 * 0.9975 ≤ 1 := by
      have h5 : 0.9975 ≤ exp (-0.0025) := by linarith [add_one_le_exp (-0.0025 : ℝ)]
      calc exp 0.0025 * 0.9975 ≤ exp 0.0025 * exp (-0.0025) := by gcongr
        _ = 1 := by rw [← exp_add]; norm_num
    have h3 := lt_exp_one_pow_three
    have h4 := exp_pos 0.0025
    nlinarith
  have h1 := (lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 20)).2 hlow
  have h2 := (log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 20)).2 hup
  constructor <;> linarith

/-- **The 1% critical value with two degrees of freedom is 9.21.** The upper $1\%$ critical
value of the chi-square law with $2$ degrees of freedom, $c_{2,0.01} = 2 \log 100$, satisfies
$9.21 < c_{2,0.01} < 9.215$, so it is $9.21$ to two decimals.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to
Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section
"Detection of Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph,
and Table 3, note ($\chi^2_{2,1\%} = 9.21$). -/
theorem chiSquareCriticalValue_two_one_percent :
    9.21 < chiSquareCriticalValue 2 (1 / 100) ∧ chiSquareCriticalValue 2 (1 / 100) < 9.215 := by
  rw [chiSquareCriticalValue_two ⟨by norm_num, by norm_num⟩,
    show (1 / 100 : ℝ) = 100⁻¹ by norm_num, log_inv]
  have hlow : exp 4.605 < 100 := by
    have h1 := exp_add_eq_exp_one_pow (x := 4.605) (y := 0.395) 5 (by norm_num)
    have h2 : 1.4842984 ≤ exp 0.395 := by
      have h := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.395) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h
      linarith
    have h3 := exp_one_pow_five_lt
    have h4 := exp_pos 4.605
    nlinarith
  have hup : 100 < exp 4.6075 := by
    have h1 := exp_add_eq_exp_one_pow (x := 4.6075) (y := 0.3925) 5 (by norm_num)
    have h2 : exp 0.3925 ≤ 1.4806881 := by
      have h := exp_bound' (x := 0.3925) (by norm_num) (by norm_num) (n := 5) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h
      linarith
    have h3 := lt_exp_one_pow_five
    have h4 := exp_pos 4.6075
    nlinarith
  have h1 := (lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 100)).2 hlow
  have h2 := (log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 100)).2 hup
  constructor <;> linarith

end

end

end ProbabilityTheory
