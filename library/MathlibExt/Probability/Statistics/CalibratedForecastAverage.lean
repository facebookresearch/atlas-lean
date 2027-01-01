/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteConditioning
public import MathlibExt.Probability.FiniteProbability
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Calibrated forecasts mixed with 0 < w < 1 are calibrated iff equal at each case of positive weight

For two calibrated forecasts $p_1$ and $p_2$ of a real outcome $Y$ on a finite set of cases with
nonnegative weights, and $0 < w < 1$, the forecast $p = w p_1 + (1 - w) p_2$ is calibrated exactly
when $p_1 = p_2$ at every case of positive weight. A forecast is calibrated when the weighted sum of
$Y - v$ over each level set $\{p = v\}$ is $0$. The defect is exact: the weighted sum of
$(Y - p)\,p$ is $w (1 - w)$ times the weighted sum of $(p_1 - p_2)^2$, and so is the weighted
covariance of $Y$ and $p$ minus the weighted variance of $p$. When the weights have total $1$,
these are the covariance and the variance, and $\mathrm{Cov}(Y, p) > \mathrm{Var}(p)$ as soon as
$p_1$ and $p_2$ differ at a case of positive weight; this strict inequality is what we call
underconfidence.

* `IsCalibrated`: the weighted sum of $Y - v$ over each level set $\{p = v\}$ is $0$.
* `average_gap`: for calibrated $p_1$ and $p_2$ and every real $w$, the weighted sum of
  $(Y - p)\,p$, and the weighted covariance of $Y$ and $p$ minus the weighted variance of $p$, are
  both $w (1 - w)$ times the weighted sum of $(p_1 - p_2)^2$.
* `isCalibrated_average_iff`: for calibrated $p_1$ and $p_2$, nonnegative weights and $0 < w < 1$,
  the average is calibrated exactly when $p_1 = p_2$ at every case of positive weight.
* `underconfident_iff`: for calibrated $p_1$ and $p_2$, nonnegative weights and $0 < w < 1$, the
  weighted variance of the average is below its weighted covariance with $Y$ exactly when $p_1$ and
  $p_2$ differ at a case of positive weight.

## References

* R. Ranjan and T. Gneiting, *Combining probability forecasts*, Journal of the Royal Statistical
  Society, Series B 72 (2010).
* S. C. Hora, *Probability judgments for continuous quantities: linear combinations and
  calibration*, Management Science 50 (2004).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.CalibratedForecastAverage

open Finset MathlibExt.Probability.FiniteProbability MathlibExt.Probability.FiniteConditioning

variable {Ω : Type*} [Fintype Ω]

/-- **A forecast is calibrated when the weighted sum of $Y - v$ over each level set $\{p = v\}$ is
$0$.** Let $\Omega$ be a finite set of cases with real weights $P(\omega)$, a real outcome
$Y(\omega)$ and a real forecast $p(\omega)$. The forecast is calibrated when, for every real $v$,

$$\sum_{\omega : p(\omega) = v} P(\omega)\,(Y(\omega) - v) = 0.$$

When the weights are nonnegative with total $1$, this says that the conditional mean of $Y$ on
every level set $\{p = v\}$ of positive probability is $v$.

Source: the calibration of a probability forecast, in substance in R. Ranjan and T. Gneiting,
*Combining probability forecasts*, Journal of the Royal Statistical Society, Series B 72 (2010). -/
def IsCalibrated (P Y p : Ω → ℝ) : Prop :=
  ∀ v : ℝ, ∑ ω ∈ univ.filter (fun ω => p ω = v), P ω * (Y ω - v) = 0

-- A calibrated forecast leaves no weighted error against any function of itself: the level sets
-- of the forecast are the cells of `sum_mul_comp_eq_sum_cellMass_mul`.
private theorem sum_mul_comp_eq_zero {P Y p : Ω → ℝ} (h : IsCalibrated P Y p) (g : ℝ → ℝ) :
    ∑ ω, P ω * (Y ω - p ω) * g (p ω) = 0 := by
  classical
  let G : Ω → Set.range p := fun ω => ⟨p ω, Set.mem_range_self ω⟩
  have hcell := sum_mul_comp_eq_sum_cellMass_mul (fun ω => P ω * (Y ω - p ω)) G
    (fun c => g c.1)
  simp only [G] at hcell
  rw [hcell]
  refine sum_eq_zero fun c _ => ?_
  have hmass : cellMass (fun ω => P ω * (Y ω - p ω)) G c = 0 := by
    rw [← h c.1, cellMass]
    have hfilter : univ.filter (fun ω => G ω = c) = univ.filter (fun ω => p ω = c.1) := by
      ext ω
      simp [G, Subtype.ext_iff]
    rw [hfilter]
    exact sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2]
  rw [hmass, zero_mul]

/-- **For calibrated forecasts $p_1$ and $p_2$ and every real $w$, the average
$p = w p_1 + (1 - w) p_2$ has a weighted sum of $(Y - p)\,p$, and a weighted covariance with $Y$
minus its weighted variance, both equal to $w (1 - w)$ times the weighted sum of
$(p_1 - p_2)^2$.** Let $\Omega$ be a finite set of cases with real weights $P(\omega)$, a real
outcome $Y$ and real forecasts $p_1$ and $p_2$, each calibrated, and let $w$ be real. Then, with
every function evaluated at $\omega$,

$$\sum_\omega P\,(Y - p)\,p = w (1 - w) \sum_\omega P\,(p_1 - p_2)^2,$$

and the weighted covariance $\sum_\omega P\,(Y - \bar Y)(p - \bar p)$ minus the weighted variance
$\sum_\omega P\,(p - \bar p)^2$, where $\bar Y = \sum_\omega P\,Y$ and
$\bar p = \sum_\omega P\,p$, has the same value. When the weights are nonnegative with total $1$,
these are the covariance and the variance.

Source: in substance, R. Ranjan and T. Gneiting, *Combining probability forecasts*, Journal of
the Royal Statistical Society, Series B 72 (2010); derived here: this finite form, with real
weights. -/
theorem average_gap {P Y p₁ p₂ : Ω → ℝ} (h₁ : IsCalibrated P Y p₁) (h₂ : IsCalibrated P Y p₂)
    (w : ℝ) :
    ∑ ω, P ω * (Y ω - (w * p₁ ω + (1 - w) * p₂ ω)) * (w * p₁ ω + (1 - w) * p₂ ω) =
        w * (1 - w) * ∑ ω, P ω * (p₁ ω - p₂ ω) ^ 2 ∧
      covariance P Y (fun ω => w * p₁ ω + (1 - w) * p₂ ω) -
          variance P (fun ω => w * p₁ ω + (1 - w) * p₂ ω) =
        w * (1 - w) * ∑ ω, P ω * (p₁ ω - p₂ ω) ^ 2 := by
  set p : Ω → ℝ := fun ω => w * p₁ ω + (1 - w) * p₂ ω with hp
  have e₁ := sum_mul_comp_eq_zero h₁ id
  have e₂ := sum_mul_comp_eq_zero h₂ id
  have m₁ := sum_mul_comp_eq_zero h₁ fun _ => 1
  have m₂ := sum_mul_comp_eq_zero h₂ fun _ => 1
  simp only [id, mul_one] at e₁ e₂ m₁ m₂
  have gap : ∑ ω, P ω * (Y ω - p ω) * p ω = w * (1 - w) * ∑ ω, P ω * (p₁ ω - p₂ ω) ^ 2 := by
    have hpt : ∀ ω ∈ (univ : Finset Ω), P ω * (Y ω - p ω) * p ω =
        w * (P ω * (Y ω - p₁ ω) * p₁ ω) + (1 - w) * (P ω * (Y ω - p₂ ω) * p₂ ω) +
          w * (1 - w) * (P ω * (p₁ ω - p₂ ω) ^ 2) := fun ω _ => by
      simp only [hp]
      ring
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      e₁, e₂]
    ring
  refine ⟨gap, ?_⟩
  have hmean : ∑ ω, P ω * (Y ω - p ω) = 0 := by
    have hpt : ∀ ω ∈ (univ : Finset Ω), P ω * (Y ω - p ω) =
        w * (P ω * (Y ω - p₁ ω)) + (1 - w) * (P ω * (Y ω - p₂ ω)) := fun ω _ => by
      simp only [hp]
      ring
    rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum, ← mul_sum, m₁, m₂]
    ring
  have hE : expectation P Y = expectation P p := by
    rw [expectation, expectation, ← sub_eq_zero, ← sum_sub_distrib, ← hmean]
    exact sum_congr rfl fun ω _ => by ring
  rw [← gap, covariance, variance, hE]
  set E := expectation P p with hEdef
  change (∑ ω, P ω * ((Y ω - E) * (p ω - E))) - ∑ ω, P ω * (p ω - E) ^ 2 = _
  rw [← sum_sub_distrib]
  have hpt : ∀ ω ∈ (univ : Finset Ω),
      P ω * ((Y ω - E) * (p ω - E)) - P ω * (p ω - E) ^ 2 =
        P ω * (Y ω - p ω) * p ω - E * (P ω * (Y ω - p ω)) := fun ω _ => by ring
  rw [sum_congr rfl hpt, sum_sub_distrib, ← mul_sum, hmean, mul_zero, sub_zero]

/-- **For calibrated forecasts $p_1$ and $p_2$, nonnegative weights and $0 < w < 1$, the average
$w p_1 + (1 - w) p_2$ is calibrated exactly when $p_1 = p_2$ at every case of positive weight.** Let
$\Omega$ be a finite set of cases with nonnegative weights $P(\omega)$, a real outcome $Y$ and real
forecasts $p_1$ and $p_2$, each calibrated, and let $0 < w < 1$. Then $w p_1 + (1 - w) p_2$ is
calibrated if and only if $p_1(\omega) = p_2(\omega)$ for every $\omega$ with $P(\omega) > 0$.

Source: in substance, R. Ranjan and T. Gneiting, *Combining probability forecasts*, Journal of
the Royal Statistical Society, Series B 72 (2010); derived here: this finite form, with real
weights. -/
theorem isCalibrated_average_iff {P Y p₁ p₂ : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (h₁ : IsCalibrated P Y p₁) (h₂ : IsCalibrated P Y p₂) {w : ℝ} (hw₀ : 0 < w) (hw₁ : w < 1) :
    IsCalibrated P Y (fun ω => w * p₁ ω + (1 - w) * p₂ ω) ↔ ∀ ω, 0 < P ω → p₁ ω = p₂ ω := by
  constructor
  · intro h ω hω
    have e := sum_mul_comp_eq_zero h id
    simp only [id] at e
    rw [(average_gap h₁ h₂ w).1] at e
    have hsum : ∑ ω, P ω * (p₁ ω - p₂ ω) ^ 2 = 0 := by
      have hw : w * (1 - w) ≠ 0 := mul_ne_zero hw₀.ne' (by linarith)
      exact (mul_eq_zero.1 e).resolve_left hw
    have hterm := (sum_eq_zero_iff_of_nonneg fun ω _ => mul_nonneg (hP ω) (sq_nonneg _)).1 hsum ω
      (mem_univ ω)
    have := (mul_eq_zero.1 hterm).resolve_left hω.ne'
    nlinarith [sq_nonneg (p₁ ω - p₂ ω)]
  · intro h v
    classical
    rw [← h₁ v, sum_filter, sum_filter]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hP ω).lt_or_eq with hω | hω
    · have hpool : w * p₁ ω + (1 - w) * p₂ ω = p₁ ω := by
        rw [h ω hω]
        ring
      simp only [hpool]
    · simp [← hω]

/-- **For calibrated forecasts $p_1$ and $p_2$, nonnegative weights and $0 < w < 1$, the weighted
variance of the average $p = w p_1 + (1 - w) p_2$ is below its weighted covariance with $Y$ exactly
when $p_1$ and $p_2$ differ at a case of positive weight.** Let $\Omega$ be a finite set of cases
with nonnegative weights $P(\omega)$, a real outcome $Y$ and real forecasts $p_1$ and $p_2$, each
calibrated, and let $0 < w < 1$. With $\bar Y = \sum_\omega P\,Y$ and
$\bar p = \sum_\omega P\,p$, the weighted variance $\sum_\omega P\,(p - \bar p)^2$ is less than the
weighted covariance $\sum_\omega P\,(Y - \bar Y)(p - \bar p)$ if and only if
$p_1(\omega) \ne p_2(\omega)$ for some $\omega$ with $P(\omega) > 0$. When the weights have total
$1$, this strict inequality $\mathrm{Var}(p) < \mathrm{Cov}(Y, p)$ is what we call
underconfidence.

Source: in substance, R. Ranjan and T. Gneiting, *Combining probability forecasts*, Journal of
the Royal Statistical Society, Series B 72 (2010); derived here: this finite form, with real
weights. -/
theorem underconfident_iff {P Y p₁ p₂ : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (h₁ : IsCalibrated P Y p₁)
    (h₂ : IsCalibrated P Y p₂) {w : ℝ} (hw₀ : 0 < w) (hw₁ : w < 1) :
    variance P (fun ω => w * p₁ ω + (1 - w) * p₂ ω) <
        covariance P Y (fun ω => w * p₁ ω + (1 - w) * p₂ ω) ↔
      ∃ ω, 0 < P ω ∧ p₁ ω ≠ p₂ ω := by
  rw [← sub_pos, (average_gap h₁ h₂ w).2]
  have hw : 0 < w * (1 - w) := mul_pos hw₀ (by linarith)
  rw [mul_pos_iff_of_pos_left hw]
  constructor
  · intro hpos
    by_contra hne
    push Not at hne
    refine hpos.ne' (sum_eq_zero fun ω _ => ?_)
    rcases (hP ω).lt_or_eq with hω | hω
    · rw [hne ω hω, sub_self]
      ring
    · rw [← hω, zero_mul]
  · rintro ⟨ω, hω, hne⟩
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun ω => P ω * (p₁ ω - p₂ ω) ^ 2)
      (fun ω _ => mul_nonneg (hP ω) (sq_nonneg _)) (mem_univ ω))
    have hd : p₁ ω - p₂ ω ≠ 0 := sub_ne_zero.2 hne
    have : 0 < (p₁ ω - p₂ ω) ^ 2 := by positivity
    exact mul_pos hω this

end MathlibExt.Probability.Statistics.CalibratedForecastAverage
