/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.Probability.Distributions.GaussianErf
import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.Probability.Statistics.Sufficiency.RaoBlackwell
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Which option to test when one test is left

A search for good settings has found the value $b$ so far and can test one more setting. Some
settings are almost sure to be a little better, others are probably worse but may be much better.
Which one should be tested last?

An option has a random value $X$; after testing it one keeps $\max(b, X)$. Its expected
improvement is $I = E (X - b)^+$, where $y^+ = \max(y, 0)$, and its probability of improvement is
$P(X > b)$.

* `expectedImprovement`: the expected improvement $E (X - b)^+$.
* `last_test`: for integrable values on a probability space, $E \max(b, X) = b + E (X - b)^+$; so
  of two options the one of larger expected improvement leaves the larger expected best value, a
  test never lowers the expected best value, it raises it exactly when $P(X > b) > 0$, and with a
  price $c$ it is worth it exactly when $E (X - b)^+ > c$.
* `coin`: the law of a coin on the two outcomes, with the weight $p$ on one of them.
* `probability_of_improvement_misleads`: for $0 < \varepsilon \le 1$ and $M > 0$, an option that
  improves surely by $1$ and an option that improves with probability $\varepsilon$, by
  $M/\varepsilon$: the expected improvements are $1$ and $M$, so choosing by the probability of
  improvement can lose any factor.
* `spread_raises_improvement`: on a probability space, if the conditional mean of an integrable
  $X_2$ given a sub-σ-algebra is $X_1$ almost surely (a spread of $X_1$), then
  $E (X_1 - b)^+ \le E (X_2 - b)^+$ for every real $b$.
* `normal_spread`: for normal values with the same mean and variances $0 < v_1 < v_2$, the
  expected improvement is strictly larger for $v_2$.
* `best_pair_avoids_best_single`: three independent options for which the best single test is not in
  the best pair of tests fixed in advance.
* `second_test_after_first_result`: for the same options, the best single test is not the best first
  test either when the second test is chosen after the result of the first.

**Reading.** With one test left and no testing cost, or a common cost, the option of largest
expected improvement leaves the largest expected best value; if the options have different prices
$c_i$, compare $E (X_i - b)^+ - c_i$. Ask how much an option can improve the best value, weighted by
its probability, not how likely it is to improve it: for $0 < \varepsilon < 1$ the rule that
maximizes the probability of improvement chooses the first option of the example, and for large $M$
it loses an arbitrarily large factor in expected improvement. For an option with normal values and a
fixed mean, the expected improvement grows strictly with the variance, also when the mean is below
the best value so far. With two tests left, testing the options one by one in the order of their
expected improvement need not be optimal, whether the two tests are fixed in advance or the second
is chosen after the result of the first. Independence matters in the example: after the first result
each other option still has its own law. Not claimed: which tests to make first in a longer search,
an optimal choice of two tests for dependent options, models of the values.

## References

* D. R. Jones, M. Schonlau and W. J. Welch, *Efficient Global Optimization of Expensive Black-Box
  Functions*, J. Global Optim. 13 (1998), 455–492 (not read; unverified).
* H. J. Kushner, *A New Method of Locating the Maximum Point of an Arbitrary Multipeak Curve in the
  Presence of Noise*, J. Basic Eng. 86 (1964), 97–106 (not read; unverified).
* C. R. Rao, *Information and the accuracy attainable in the estimation of statistical
  parameters*, Bull. Calcutta Math. Soc. 37 (1945), 81–91 (not read; unverified).
* D. Blackwell, *Conditional expectation and unbiased sequential estimation*, Ann. Math.
  Statist. 18 (1947), 105–110 (not read; unverified).
* G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed., Duxbury (2002), Section 7.3 (not
  read; unverified).
* M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural variation
  via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 3, with the
  change of variables of the proof of Theorem 1 (not read; unverified).
* H. Raiffa and R. Schlaifer, *Applied Statistical Decision Theory* (1961), ch. 4, §5 (not read;
  unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.Decision.ExpectedImprovement

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

/-- **Expected improvement.** For a measure $\mu$, a real function $X$ and a real number $b$, the
integral $\int (X - b)^+ \, d\mu$ with $y^+ = \max(y, 0)$; it is $0$ when $(X - b)^+$ is not
integrable. For a probability measure and the value $X$ of an option for which $(X - b)^+$ is
integrable, it is the expected improvement $E (X - b)^+$ of the option over the best value $b$ so
far; the convention for a positive part that is not integrable does not mean that the expected
improvement is $0$.

Source: introduced here. Background: D. R. Jones, M. Schonlau and W. J. Welch, *Efficient Global
Optimization of Expensive Black-Box Functions*, J. Global Optim. 13 (1998), 455–492 (not read;
unverified), for the expected improvement; H. J. Kushner, *A New Method of Locating the Maximum
Point of an Arbitrary Multipeak Curve in the Presence of Noise*, J. Basic Eng. 86 (1964), 97–106
(not read; unverified), for the probability of improvement. -/
noncomputable def expectedImprovement {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (b : ℝ) : ℝ :=
  ∫ ω, max (X ω - b) 0 ∂μ

/-! ### The last test -/

-- The value kept after a test is the best value so far plus the improvement.
private theorem integral_max_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ) (b : ℝ) :
    ∫ ω, max b (X ω) ∂μ = b + expectedImprovement μ X b := by
  have h : (fun ω => max b (X ω)) = fun ω => b + max (X ω - b) 0 := by
    funext ω
    rcases le_total b (X ω) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hp : Integrable (fun ω => max (X ω - b) 0) μ := (hX.sub (integrable_const b)).pos_part
  rw [h, integral_add (integrable_const b) hp, integral_const, probReal_univ, one_smul,
    expectedImprovement]

/-- **For integrable values $X$ and $Y$ of two options on a probability space and a best value $b$
so far, $E \max(b, X) = b + E (X - b)^+$; so $E \max(b, X) \le E \max(b, Y)$ exactly when
$E (X - b)^+ \le E (Y - b)^+$, $E (X - b)^+ \ge 0$, $E (X - b)^+ > 0$ exactly when $P(X > b) > 0$,
and for every price $c$, $E \max(b, X) - c > b$ exactly when $E (X - b)^+ > c$.** Let $\mu$ be a
probability measure, $X$ and $Y$ integrable real functions, $b$ and $c$ real numbers, and
$y^+ = \max(y, 0)$. Then:

1. $E \max(b, X) = b + E (X - b)^+$;
2. $E \max(b, X) \le E \max(b, Y)$ if and only if $E (X - b)^+ \le E (Y - b)^+$;
3. $0 \le E (X - b)^+$;
4. $0 < E (X - b)^+$ if and only if $0 < P(X > b)$;
5. $b < E \max(b, X) - c$ if and only if $c < E (X - b)^+$.

Source: derived here. For a finite probability law with $E X \le b$, items 3 and 4 also follow from
the value of information for the two actions with payoffs $b$ and $X$ after observing $X$, which is
then $E (X - b)^+$: H. Raiffa and R. Schlaifer, *Applied Statistical Decision Theory* (1961), ch. 4,
§5 (not read; unverified). -/
theorem last_test {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ) (b c : ℝ) :
    ∫ ω, max b (X ω) ∂μ = b + expectedImprovement μ X b ∧
      (∫ ω, max b (X ω) ∂μ ≤ ∫ ω, max b (Y ω) ∂μ ↔
        expectedImprovement μ X b ≤ expectedImprovement μ Y b) ∧
      0 ≤ expectedImprovement μ X b ∧
      (0 < expectedImprovement μ X b ↔ 0 < μ.real {ω | b < X ω}) ∧
      (b < ∫ ω, max b (X ω) ∂μ - c ↔ c < expectedImprovement μ X b) := by
  have hpos : Integrable (fun ω => max (X ω - b) 0) μ := (hX.sub (integrable_const b)).pos_part
  refine ⟨integral_max_eq hX b, ?_, integral_nonneg fun ω => le_max_right _ _, ?_, ?_⟩
  · rw [integral_max_eq hX, integral_max_eq hY]
    constructor <;> intro h <;> linarith
  · have h0 : (0 : Ω → ℝ) ≤ᵐ[μ] fun ω => max (X ω - b) 0 :=
      Filter.Eventually.of_forall fun ω => le_max_right _ _
    rw [expectedImprovement, integral_pos_iff_support_of_nonneg_ae h0 hpos]
    have hs : Function.support (fun ω => max (X ω - b) 0) = {ω | b < X ω} := by
      ext ω
      simp only [Function.mem_support, ne_eq, mem_ofPred_eq]
      constructor
      · intro h
        by_contra h'
        exact h (max_eq_right (by linarith [not_lt.1 h']))
      · intro h h0
        have := le_max_left (X ω - b) 0
        linarith
    rw [hs, measureReal_def, ENNReal.toReal_pos_iff]
    constructor
    · intro h; exact ⟨h, measure_lt_top μ _⟩
    · exact fun h => h.1
  · rw [integral_max_eq hX]
    constructor <;> intro h <;> linarith

/-! ### How likely is not enough -/

/-- **Law of a coin.** For a real number $p$, the measure on the two outcomes true and false with
the weight $p$ on true and $1 - p$ on false, where a negative weight counts as $0$. For
$0 \le p \le 1$ it is the law of a coin that falls on true with probability $p$.

Source: introduced here. -/
noncomputable def coin (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

-- The masses of the two outcomes of a coin.
private theorem coin_real_singleton {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Bool) :
    (coin p).real {x} = if x then p else 1 - p := by
  cases x <;> simp [coin, measureReal_def, hp0, sub_nonneg.2 hp1]

-- A coin is a probability measure.
private theorem isProbabilityMeasure_coin {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (coin p) := by
  constructor
  simp only [coin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0 (by linarith)]
  simp

-- The integral of a function on the two outcomes of a coin.
private theorem integral_coin {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ x, f x ∂coin p = p * f true + (1 - p) * f false := by
  have := isProbabilityMeasure_coin hp0 hp1
  rw [integral_fintype (Integrable.of_finite), Fintype.sum_bool,
    coin_real_singleton hp0 hp1, coin_real_singleton hp0 hp1]
  simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul]

/-- **For $0 < \varepsilon \le 1$, $M > 0$ and a best value $b$ so far, the option of value $b + 1$
improves with probability $1$ and has the expected improvement $1$, while the option of value
$b + M/\varepsilon$ with probability $\varepsilon$ and $b$ otherwise improves with probability
$\varepsilon$ and has the expected improvement $M$.** On a coin that falls on true with probability
$\varepsilon$, let $X_1 = b + 1$ on both outcomes, and $X_2 = b + M/\varepsilon$ on true and
$X_2 = b$ on false; write $y^+ = \max(y, 0)$. Let $0 < \varepsilon \le 1$ and $M > 0$. Then:

1. the law of the coin is a probability measure;
2. $P(X_1 > b) = 1$ and $P(X_2 > b) = \varepsilon$;
3. $E (X_1 - b)^+ = 1$ and $E (X_2 - b)^+ = M$.

Source: derived here. -/
theorem probability_of_improvement_misleads (b : ℝ) {ε M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM : 0 < M) :
    let X₁ : Bool → ℝ := fun _ => b + 1
    let X₂ : Bool → ℝ := fun ω => if ω then b + M / ε else b
    IsProbabilityMeasure (coin ε) ∧
      (coin ε).real {ω | b < X₁ ω} = 1 ∧ (coin ε).real {ω | b < X₂ ω} = ε ∧
      expectedImprovement (coin ε) X₁ b = 1 ∧ expectedImprovement (coin ε) X₂ b = M := by
  intro X₁ X₂
  have hP := isProbabilityMeasure_coin hε0.le hε1
  have hMε : 0 < M / ε := div_pos hM hε0
  have huniv : (coin ε).real univ = 1 := probReal_univ
  refine ⟨hP, ?_, ?_, ?_, ?_⟩
  · simpa [X₁] using huniv
  · have : {ω : Bool | b < X₂ ω} = {true} := by
      ext ω
      cases ω <;> simp [X₂, hMε]
    rw [this, coin_real_singleton hε0.le hε1]
    simp
  · simp only [expectedImprovement, X₁, add_sub_cancel_left]
    rw [integral_coin hε0.le hε1]
    norm_num
  · rw [expectedImprovement, integral_coin hε0.le hε1]
    simp only [X₂]
    simp only [↓reduceIte, Bool.false_eq_true, sub_self, max_self, mul_zero, add_zero,
      add_sub_cancel_left]
    rw [max_eq_left hMε.le]
    field_simp

/-! ### Uncertainty is worth something -/

/-- **On a probability space, if the conditional mean of an integrable $X_2$ given a sub-σ-algebra
equals $X_1$ almost everywhere, then $E (X_1 - b)^+ \le E (X_2 - b)^+$ for every real $b$.** Let
$\mu$ be a probability measure, $m$ a sub-σ-algebra, $X_2$ an integrable real function and $X_1$ a
real function with $E[X_2 \mid m] = X_1$ almost everywhere: $X_2$ is a spread of $X_1$, with the
same mean. Let $b$ be a real number and $y^+ = \max(y, 0)$. Then $E (X_1 - b)^+ \le E (X_2 - b)^+$.

Source: derived here, except that it is a case, with the convex function $x \mapsto (x - b)^+$, of
the Rao–Blackwell inequality for one law: C. R. Rao, *Information and the accuracy attainable in the
estimation of statistical parameters*, Bull. Calcutta Math. Soc. 37 (1945), 81–91 (not read;
unverified); D. Blackwell, *Conditional expectation and unbiased sequential estimation*, Ann. Math.
Statist. 18 (1947), 105–110 (not read; unverified); G. Casella and R. L. Berger, *Statistical
Inference*, 2nd ed., Duxbury (2002), Section 7.3 (not read; unverified). -/
theorem spread_raises_improvement {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] {X₁ X₂ : Ω → ℝ} (hX₂ : Integrable X₂ μ)
    (hspread : μ[X₂ | m] =ᵐ[μ] X₁) (b : ℝ) :
    expectedImprovement μ X₁ b ≤ expectedImprovement μ X₂ b := by
  have hL : ConvexOn ℝ univ (fun x : ℝ => max (x - b) 0) :=
    ((convexOn_id convex_univ).sub (concaveOn_const b convex_univ)).sup
      (convexOn_const 0 convex_univ)
  have hLX : Integrable (fun ω => max (X₂ ω - b) 0) μ := (hX₂.sub (integrable_const b)).pos_part
  have h := MathlibExt.Probability.Statistics.Sufficiency.integral_comp_condExp_le hm μ hL hX₂ hLX
  rw [expectedImprovement, expectedImprovement]
  calc ∫ ω, max (X₁ ω - b) 0 ∂μ = ∫ ω, max (μ[X₂ | m] ω - b) 0 ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hspread] with ω hω
        rw [hω]
    _ ≤ _ := h

-- The expected improvement of a normal value with standard deviation `s`, at the distance `d`
-- of its mean above the best value so far.
private noncomputable def normalImprovement (d s : ℝ) : ℝ :=
  s * ((√(2 * π))⁻¹ * rexp (-(d / s) ^ 2 / 2)) + d * cdf (gaussianReal 0 1) (d / s)

-- The expected improvement of a normal value, through its standard deviation.
private theorem expectedImprovement_gaussianReal (m b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    expectedImprovement (gaussianReal m v) id b = normalImprovement (m - b) √(v : ℝ) := by
  have hv' : (0 : ℝ) < v := by positivity
  have hs : (0 : ℝ) < √(v : ℝ) := Real.sqrt_pos.2 hv'
  rw [expectedImprovement]
  simp only [id]
  rw [integral_max_sub_gaussianReal m b hv, normalImprovement,
    cdf_gaussianReal_std_eq_erf, Real.sqrt_div hv'.le,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2) (v : ℝ)]
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsq : (√(v : ℝ)) ^ 2 = v := Real.sq_sqrt hv'.le
  have e1 : -(m - b) ^ 2 / (2 * (v : ℝ)) = -((m - b) / √(v : ℝ)) ^ 2 / 2 := by
    rw [div_pow, hsq]; field_simp
  have e2 : (m - b) / (√2 * √(v : ℝ)) = (m - b) / √(v : ℝ) / √2 := by
    field_simp
  rw [e1, e2]
  field_simp

-- The derivative of the expected improvement of a normal value in its standard deviation.
private theorem hasDerivAt_normalImprovement (d : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (normalImprovement d) ((√(2 * π))⁻¹ * rexp (-(d / s) ^ 2 / 2)) s := by
  have hq : HasDerivAt (fun y => d / y) (d * -(s ^ 2)⁻¹) s := by
    have := (hasDerivAt_inv hs.ne').const_mul d
    have e : (fun y => d / y) = fun y => d * y⁻¹ := by funext y; rw [div_eq_mul_inv]
    rw [e]; exact this
  have he : HasDerivAt (fun y => rexp (-(d / y) ^ 2 / 2))
      (rexp (-(d / s) ^ 2 / 2) * (-(↑2 * (d / s) ^ (2 - 1) * (d * -(s ^ 2)⁻¹)) / 2)) s :=
    ((hq.pow 2).neg.div_const 2).exp
  have hu := he.const_mul (√(2 * π))⁻¹
  have hprod := (hasDerivAt_id s).mul hu
  have hc := ((hasDerivAt_stdNormal_cdf (d / s)).comp s hq).const_mul d
  have htot := hprod.add hc
  have hφ : gaussianPDFReal 0 1 (d / s) = (√(2 * π))⁻¹ * rexp (-(d / s) ^ 2 / 2) := by
    simp [gaussianPDFReal]
  have e : normalImprovement d = fun y => id y * ((√(2 * π))⁻¹ * rexp (-(d / y) ^ 2 / 2)) +
      d * cdf (gaussianReal 0 1) (d / y) := rfl
  rw [e]
  refine htot.congr_deriv ?_
  rw [hφ]
  simp only [id]
  norm_num
  field_simp
  ring

-- The expected improvement of a normal value grows strictly with its standard deviation.
private theorem strictMonoOn_normalImprovement (d : ℝ) :
    StrictMonoOn (normalImprovement d) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun s hs =>
    (hasDerivAt_normalImprovement d hs).continuousAt.continuousWithinAt) fun s hs => ?_
  rw [interior_Ioi] at hs
  rw [(hasDerivAt_normalImprovement d hs).deriv]
  positivity

/-- **For normal values with the same mean $m$ and variances $0 < v_1 < v_2$, and every best value
$b$ so far, the expected improvement is strictly larger for the variance $v_2$.** Let $X_i$ be
normal with mean $m$ and variance $v_i$, with $0 < v_1 < v_2$, let $b$ be a real number and
$y^+ = \max(y, 0)$. Then $E (X_1 - b)^+ < E (X_2 - b)^+$.

Source: derived here, by differentiating the formula for the expected improvement of a normal value.
The normal positive-part integral and its form with the error function, used in this calculation,
are credited in the library to: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning
indel-type structural variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods,
Proof of Theorem 3, with the change of variables of the proof of Theorem 1 (not read; unverified).
The strict comparison is derived here. -/
theorem normal_spread (m b : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : 0 < v₁) (h12 : v₁ < v₂) :
    expectedImprovement (gaussianReal m v₁) id b <
      expectedImprovement (gaussianReal m v₂) id b := by
  have hv₂ : 0 < v₂ := hv₁.trans h12
  rw [expectedImprovement_gaussianReal m b hv₁.ne', expectedImprovement_gaussianReal m b hv₂.ne']
  have h1 : (0 : ℝ) < √(v₁ : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hv₁)
  have h2 : √(v₁ : ℝ) < √(v₂ : ℝ) :=
    Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast h12)
  exact strictMonoOn_normalImprovement (m - b) h1 (h1.trans h2) h2

/-! ### Two tests -/

-- The masses of the outcomes of two independent coins.
private theorem coin_prod_real_singleton {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (x y : Bool) :
    ((coin p).prod (coin q)).real {(x, y)} =
      (if x then p else 1 - p) * (if y then q else 1 - q) := by
  have := isProbabilityMeasure_coin hp0 hp1
  have := isProbabilityMeasure_coin hq0 hq1
  rw [← Set.singleton_prod_singleton, measureReal_prod_prod, coin_real_singleton hp0 hp1,
    coin_real_singleton hq0 hq1]

-- The integral of a function on the outcomes of two independent coins.
private theorem integral_coin_prod {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂(coin p).prod (coin q) =
      p * q * f (true, true) + p * (1 - q) * f (true, false) +
        (1 - p) * q * f (false, true) + (1 - p) * (1 - q) * f (false, false) := by
  have := isProbabilityMeasure_coin hp0 hp1
  have := isProbabilityMeasure_coin hq0 hq1
  rw [integral_fintype (Integrable.of_finite), Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  simp only [coin_prod_real_singleton hp0 hp1 hq0 hq1, ↓reduceIte, Bool.false_eq_true,
    smul_eq_mul]
  ring

/-- **For three independent options, A paying $3$ surely, B paying $0$ with probability $1/3$ and
$4$ with probability $2/3$, and C paying $2$ with probability $3/4$ and $5$ with probability $1/4$,
and the best value $0$ so far, one test is best spent on A, while two tests fixed in advance,
keeping the best value, are best spent on B and C.** The two coins of B and C are independent: their
joint law is the product law. With $y^+ = \max(y, 0)$:

1. $E (A - 0)^+ = 3$, $E (B - 0)^+ = 8/3$ and $E (C - 0)^+ = 11/4$;
2. $E \max(0, A, B) = 11/3$;
3. $E \max(0, A, C) = 7/2$;
4. $E \max(0, B, C) = 15/4$.

Source: derived here. -/
theorem best_pair_avoids_best_single :
    let μ := (coin (2 / 3)).prod (coin (1 / 4))
    let xA : Bool × Bool → ℝ := fun _ => 3
    let xB : Bool × Bool → ℝ := fun ω => if ω.1 then 4 else 0
    let xC : Bool × Bool → ℝ := fun ω => if ω.2 then 5 else 2
    expectedImprovement μ xA 0 = 3 ∧ expectedImprovement μ xB 0 = 8 / 3 ∧
      expectedImprovement μ xC 0 = 11 / 4 ∧
      ∫ ω, max 0 (max (xA ω) (xB ω)) ∂μ = 11 / 3 ∧
      ∫ ω, max 0 (max (xA ω) (xC ω)) ∂μ = 7 / 2 ∧
      ∫ ω, max 0 (max (xB ω) (xC ω)) ∂μ = 15 / 4 := by
  intro μ xA xB xC
  have h := integral_coin_prod (p := 2 / 3) (q := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [expectedImprovement, μ, xA, xB, xC, h] <;> norm_num

/-- **For three independent options, A paying $3$ surely, B paying $0$ with probability $1/3$ and
$4$ with probability $2/3$, and C paying $2$ with probability $3/4$ and $5$ with probability $1/4$,
the best value $0$ so far, and two tests of which the second is chosen after seeing the result of
the first, starting with B gives the expected best value $23/6$, more than $11/3$ when starting with
A and $15/4$ when starting with C.** For an option $Y$ and a number $x$ let $F_Y(x) = E \max(x, Y)$,
computed with the law of $Y$: the expected best value when $Y$ is tested with the best value $x$ so
far. Since the options are independent, each of the two other options still has its own law after
the first result. Starting with the option $X$ and then testing the better of the two other options
$Y, Z$ for the value seen gives $E \max(F_Y(\max(0, X)), F_Z(\max(0, X)))$. Then:

1. starting with A: $\max(F_B(3), F_C(3)) = 11/3$;
2. starting with B: $E \max(F_A(\max(0, B)), F_C(\max(0, B))) = 23/6$;
3. starting with C: $E \max(F_A(\max(0, C)), F_B(\max(0, C))) = 15/4$;
4. $F_A(4) = 4$, $F_C(4) = 17/4$, $F_A(0) = 3$ and $F_C(0) = 11/4$: after B pays $4$ test C, after B
   pays $0$ test A.

Source: derived here. -/
theorem second_test_after_first_result :
    let fA : ℝ → ℝ := fun x => max x 3
    let fB : ℝ → ℝ := fun x => ∫ ω, max x (if ω then 4 else 0) ∂coin (2 / 3)
    let fC : ℝ → ℝ := fun x => ∫ ω, max x (if ω then 5 else 2) ∂coin (1 / 4)
    max (fB (max 0 3)) (fC (max 0 3)) = 11 / 3 ∧
      ∫ ω, max (fA (max 0 (if ω then 4 else 0))) (fC (max 0 (if ω then 4 else 0)))
        ∂coin (2 / 3) = 23 / 6 ∧
      ∫ ω, max (fA (max 0 (if ω then 5 else 2))) (fB (max 0 (if ω then 5 else 2)))
        ∂coin (1 / 4) = 15 / 4 ∧
      fA 4 = 4 ∧ fC 4 = 17 / 4 ∧ fA 0 = 3 ∧ fC 0 = 11 / 4 := by
  intro fA fB fC
  have hB : ∀ x, fB x = 2 / 3 * max x 4 + (1 - 2 / 3) * max x 0 := fun x => by
    simp only [fB]
    rw [integral_coin (by norm_num) (by norm_num)]
    simp
  have hC : ∀ x, fC x = 1 / 4 * max x 5 + (1 - 1 / 4) * max x 2 := fun x => by
    simp only [fC]
    rw [integral_coin (by norm_num) (by norm_num)]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hB, hC]; norm_num [max_def]
  · rw [integral_coin (by norm_num) (by norm_num)]
    simp only [↓reduceIte, Bool.false_eq_true, hC, fA]
    norm_num [max_def]
  · rw [integral_coin (by norm_num) (by norm_num)]
    simp only [↓reduceIte, Bool.false_eq_true, hB, fA]
    norm_num [max_def]
  · simp only [fA]; norm_num
  · rw [hC]; norm_num [max_def]
  · simp only [fA]; norm_num
  · rw [hC]; norm_num [max_def]

end MathlibExt.Probability.Decision.ExpectedImprovement
