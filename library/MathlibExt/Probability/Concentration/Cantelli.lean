/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Median
public import Mathlib.Probability.Moments.Variance

/-!
# Cantelli's inequality

For a real random variable $X$ with finite variance $\sigma^2$ on a probability space and $t > 0$,
the one-sided deviation $X - \mathbb{E} X \ge t$ has probability at most
$\sigma^2 / (\sigma^2 + t^2)$, and so does $X - \mathbb{E} X \le -t$. As a consequence, every
median of $X$ lies within one standard deviation of its mean.

## Main results

* The upper and the lower one-sided bounds.
* A median $m$ of $X$ satisfies $|m - \mathbb{E} X| \le \sigma$.

## References

* F. P. Cantelli, 1928 (not read; unverified), as background for the one-sided bound.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

-- For a shift `u` with `t + u > 0`, the one-sided deviation `t` has probability at most
-- `(Var X + u²) / (t + u)²`, by Markov's inequality for `(X - E X + u)²`.
private theorem measureReal_le_of_shift (hX : MemLp X 2 μ) {t u : ℝ} (htu : 0 < t + u) :
    μ.real {ω | t ≤ X ω - μ[X]} ≤ (variance X μ + u ^ 2) / (t + u) ^ 2 := by
  have hXint : Integrable X μ := hX.integrable one_le_two
  have hZ : MemLp (fun ω => X ω - μ[X] + u) 2 μ := (hX.sub (memLp_const _)).add (memLp_const _)
  have hEZ : μ[fun ω => X ω - μ[X] + u] = u := by
    rw [integral_add (f := fun ω => X ω - μ[X]) (g := fun _ => u)
        (hXint.sub (integrable_const _)) (integrable_const _),
      integral_sub (f := X) (g := fun _ => μ[X]) hXint (integrable_const _), integral_const,
      integral_const]
    simp
  have hVZ : variance (fun ω => X ω - μ[X] + u) μ = variance X μ := by
    rw [variance_add_const (X := fun ω => X ω - μ[X])
        (hX.aestronglyMeasurable.sub aestronglyMeasurable_const) u,
      variance_sub_const hX.aestronglyMeasurable]
  have hint : ∫ ω, (X ω - μ[X] + u) ^ 2 ∂μ = variance X μ + u ^ 2 := by
    have h := variance_eq_sub hZ
    rw [hVZ, hEZ] at h
    simp only [Pi.pow_apply] at h
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun ω => sq_nonneg (X ω - μ[X] + u)) hZ.integrable_sq ((t + u) ^ 2)
  have hsub : {ω | t ≤ X ω - μ[X]} ⊆ {ω | (t + u) ^ 2 ≤ (X ω - μ[X] + u) ^ 2} :=
    fun ω hω => pow_le_pow_left₀ htu.le (by simp only [mem_ofPred_eq] at hω; linarith) 2
  rw [le_div_iff₀ (pow_pos htu 2), ← hint]
  calc μ.real {ω | t ≤ X ω - μ[X]} * (t + u) ^ 2
      ≤ μ.real {ω | (t + u) ^ 2 ≤ (X ω - μ[X] + u) ^ 2} * (t + u) ^ 2 :=
        mul_le_mul_of_nonneg_right (measureReal_mono hsub) (sq_nonneg _)
    _ ≤ ∫ ω, (X ω - μ[X] + u) ^ 2 ∂μ := by rw [mul_comm]; exact hmarkov

/-- **Cantelli's inequality.** Let $X$ be a real random variable with finite second moment on a
probability space, with mean $\mathbb{E} X$ and variance $\sigma^2$, and let $t > 0$. Then

$$P(X - \mathbb{E} X \ge t) \le \frac{\sigma^2}{\sigma^2 + t^2}.$$

Source: derived here. Background: F. P. Cantelli, 1928 (not read; unverified). -/
theorem cantelli (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ X ω - μ[X]} ≤ variance X μ / (variance X μ + t ^ 2) := by
  have hv := variance_nonneg X μ
  have hu : 0 ≤ variance X μ / t := div_nonneg hv ht.le
  have h := measureReal_le_of_shift hX (t := t) (u := variance X μ / t) (by positivity)
  have hvt : 0 < variance X μ + t ^ 2 := by positivity
  have heq : (variance X μ + (variance X μ / t) ^ 2) / (t + variance X μ / t) ^ 2 =
      variance X μ / (variance X μ + t ^ 2) := by
    field_simp
    ring
  rwa [heq] at h

/-- **Cantelli's inequality, lower tail.** Let $X$ be a real random variable with finite second
moment on a probability space, with mean $\mathbb{E} X$ and variance $\sigma^2$, and let $t > 0$.
Then

$$P(X - \mathbb{E} X \le -t) \le \frac{\sigma^2}{\sigma^2 + t^2}.$$

Source: derived here. Background: F. P. Cantelli, 1928 (not read; unverified). -/
theorem cantelli_lower (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | X ω - μ[X] ≤ -t} ≤ variance X μ / (variance X μ + t ^ 2) := by
  have h := cantelli hX.neg ht
  simp only [Pi.neg_apply] at h
  rw [variance_neg, integral_neg] at h
  have hset : {ω | X ω - μ[X] ≤ -t} = {ω | t ≤ -X ω - -μ[X]} := by
    ext ω
    simp only [mem_ofPred_eq]
    constructor <;> intro h' <;> linarith
  rwa [hset]

/-- **A median lies within one standard deviation of the mean.** Let $X$ be a real random variable
with finite second moment on a probability space, with mean $\mathbb{E} X$ and variance
$\sigma^2$, where $\sigma \ge 0$, and let $m$ be a median of the law of $X$:
$P(X \le m) \ge 1/2$ and $P(X \ge m) \ge 1/2$. Then $|m - \mathbb{E} X| \le \sigma$.

Source: derived here. -/
theorem dist_integral_le_sqrt_variance_of_isMedian (hX : MemLp X 2 μ) {m : ℝ}
    (hm : IsMedian (μ.map X) m) : dist m μ[X] ≤ Real.sqrt (variance X μ) := by
  have hv := variance_nonneg X μ
  have hXm := hX.aemeasurable
  have hσ : Real.sqrt (variance X μ) ^ 2 = variance X μ := Real.sq_sqrt hv
  have hσ0 := Real.sqrt_nonneg (variance X μ)
  -- the Cantelli bound is below one half beyond one standard deviation
  have hhalf : ∀ t, Real.sqrt (variance X μ) < t →
      variance X μ / (variance X μ + t ^ 2) < 1 / 2 := by
    intro t ht
    have ht0 : 0 < t := hσ0.trans_lt ht
    have hlt : variance X μ < t ^ 2 := by nlinarith
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hIci : μ.real {ω | m ≤ X ω} = (μ.map X).real (Ici m) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hXm measurableSet_Ici]
    rfl
  have hIic : μ.real {ω | X ω ≤ m} = (μ.map X).real (Iic m) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hXm measurableSet_Iic]
    rfl
  rw [Real.dist_eq, abs_le]
  constructor
  · by_contra hlt
    push Not at hlt
    have ht : Real.sqrt (variance X μ) < μ[X] - m := by linarith
    have h := cantelli_lower hX (hσ0.trans_lt ht)
    have hset : {ω | X ω - μ[X] ≤ -(μ[X] - m)} = {ω | X ω ≤ m} := by
      ext ω
      simp only [mem_ofPred_eq]
      constructor <;> intro h' <;> linarith
    rw [hset, hIic] at h
    linarith [hm.1, hhalf _ ht]
  · by_contra hlt
    push Not at hlt
    have ht : Real.sqrt (variance X μ) < m - μ[X] := by linarith
    have h := cantelli hX (hσ0.trans_lt ht)
    have hset : {ω | m - μ[X] ≤ X ω - μ[X]} = {ω | m ≤ X ω} := by
      ext ω
      simp only [mem_ofPred_eq]
      constructor <;> intro h' <;> linarith
    rw [hset, hIci] at h
    linarith [hm.2, hhalf _ ht]

end ProbabilityTheory
