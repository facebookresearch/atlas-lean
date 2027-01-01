/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Information gain, prediction gain and pseudo-counts of a Bayesian mixture

A belief `w` over a class `Θ` of models predicts an event `x` with the mixture probability `ξ = ∫ ρ
dw > 0`, where `ρ θ` is the probability that the model `θ` gives `x`. Observing `x` turns `w` into
the posterior `mixturePosterior w ρ`, with density `ρ / ξ`, and after the observation the model `θ`
gives `x` the probability `ρ' θ ≥ ρ θ`, so the mixture gives it `ξ' = ∫ ρ' d(mixturePosterior w ρ)`.
The information gain of the observation is `klDiv (mixturePosterior w ρ) w`, its prediction gain is
`log ξ' - log ξ`, and, when `ξ < ξ' < 1`, its pseudo-count is `N = ξ (1 - ξ') / (ξ' - ξ)`.

## Main results

* `informationGain_le_predictionGain`: `ξ ≤ ξ' ≤ 1`; the information gain is at most
  `log (∫ ρ² dw / ξ²)`, which is at most the prediction gain; and, when `ξ < ξ' < 1`, the
  prediction gain is at most `log (1 + 1 / N)`, hence at most `1 / N` and `1 / √N`.

## Implementation notes

The posterior is the measure `mixturePosterior`, Mathlib's `Measure.withDensity` of
`ρ / ξ`. Like `bayesPosterior`, it reweights the prior by the likelihood of the observation; the
event is given here by the function `ρ` alone, so no kernel is built. Mathlib's
`InformationTheory.klDiv_eq_lintegral_klFun_of_ac` writes the information gain as the integral of
`klFun (ρ / ξ)` against `w`; the bound compares `klFun (ρ / ξ)` pointwise with a quadratic
polynomial in `ρ`, using `log t ≤ t - 1`. The bound `log (1 + z) ≤ √z` follows from
`1 + s² ≤ e^s`, a consequence of `Real.sum_le_exp_of_nonneg`.

## References

* M. G. Bellemare, S. Srinivasan, G. Ostrovski, T. Schaul, D. Saxton and R. Munos, *Unifying
  Count-Based Exploration and Intrinsic Motivation*, Advances in Neural Information Processing
  Systems 29, 2016, Theorem 1 (Section 4), proof in Appendix A, Lemmas 1 and 2 (not read;
  unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bayesian.PredictionGain

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

variable {Θ : Type*} {mΘ : MeasurableSpace Θ}

/-- **Posterior of a mixture after one observation.** Let $w$ be a measure on a measurable space
$\Theta$ of models and let $\rho(\theta)$ be the probability that the model $\theta$ gives to an
observation. The posterior is the measure with density $\rho(\theta) / \int \rho \, dw$ with respect
to $w$. It is defined for every measure $w$ and every real function $\rho$, with a negative density
replaced by $0$, a division by $0$ read as $0$ and the integral of a function that is not integrable
read as $0$; it is Bayes' rule when $w$ is a probability measure, $\rho \ge 0$ is integrable and
$\int \rho \, dw > 0$.

Source: the posterior of M. G. Bellemare, S. Srinivasan, G. Ostrovski, T. Schaul, D. Saxton and R.
Munos, *Unifying Count-Based Exploration and Intrinsic Motivation*, Advances in Neural Information
Processing Systems 29, 2016, Section 4 (not read; unverified). -/
noncomputable def mixturePosterior (w : Measure Θ) (ρ : Θ → ℝ) : Measure Θ :=
  w.withDensity fun θ => ENNReal.ofReal (ρ θ / ∫ θ', ρ θ' ∂w)

/-- **Integral with respect to the posterior of a mixture.** Let $w$ be a measure on a measurable
space $\Theta$, $\rho : \Theta \to \mathbb{R}$ a nonnegative measurable function and $g : \Theta \to
\mathbb{R}$ any function. The integral of $g$ with respect to the measure with density $\rho / \int
\rho \, dw$ with respect to $w$ is $$\int \frac{\rho(\theta)}{\int \rho \, dw} \, g(\theta) \,
dw(\theta),$$ where a division by $0$ is read as $0$, and so is the integral of a function that is
not integrable.

Source: derived here. -/
theorem integral_mixturePosterior (w : Measure Θ) {ρ : Θ → ℝ} (hρ : Measurable ρ)
    (h0 : ∀ θ, 0 ≤ ρ θ) (g : Θ → ℝ) :
    ∫ θ, g θ ∂mixturePosterior w ρ = ∫ θ, ρ θ / (∫ θ', ρ θ' ∂w) * g θ ∂w := by
  have hm : Measurable fun θ => (ρ θ / ∫ θ', ρ θ' ∂w).toNNReal :=
    (hρ.div_const _).real_toNNReal
  rw [mixturePosterior, show (fun θ => ENNReal.ofReal (ρ θ / ∫ θ', ρ θ' ∂w)) =
    fun θ => ((ρ θ / ∫ θ', ρ θ' ∂w).toNNReal : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul hm]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _
    (div_nonneg (h0 θ) (integral_nonneg h0))]

-- Bounded measurable functions are integrable for a finite measure.
private theorem integrable_of_abs_le {μ : Measure Θ} [IsFiniteMeasure μ] {f : Θ → ℝ}
    (hf : Measurable f) (C : ℝ) (h : ∀ θ, |f θ| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun θ => by
    rw [Real.norm_eq_abs]; exact h θ)

-- `1 + s² ≤ e^s` for `s ≥ 0`, from the first four terms of the exponential series.
private theorem one_add_sq_le_exp {s : ℝ} (hs : 0 ≤ s) : 1 + s ^ 2 ≤ Real.exp s := by
  have h := Real.sum_le_exp_of_nonneg hs 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  nlinarith [sq_nonneg (s - 3 / 2), mul_nonneg hs (sq_nonneg (s - 3 / 2))]

-- `log (1 + z) ≤ √z` for `z ≥ 0`.
private theorem log_one_add_le_sqrt {z : ℝ} (hz : 0 ≤ z) : Real.log (1 + z) ≤ Real.sqrt z := by
  rw [Real.log_le_iff_le_exp (by linarith)]
  have h := one_add_sq_le_exp (Real.sqrt_nonneg z)
  rwa [Real.sq_sqrt hz] at h

/-- **For a belief that is a probability measure on a class of models, each giving an event a
probability that does not decrease when the event is observed, with a positive mixture probability
of the event, the information gain of the observation is at most its prediction gain, which is at
most the inverse of the pseudo-count and the inverse of its square root when the pseudo-count is
defined.**

Let $\Theta$ be a measurable space of models and $w$ a probability measure on $\Theta$, the current
belief. Let $\rho$ and $\rho'$ be measurable functions on $\Theta$ with
$0 \le \rho(\theta) \le \rho'(\theta) \le 1$ for every $\theta$: the model $\theta$ gives an event
$x$ the probability $\rho(\theta)$, and the probability $\rho'(\theta)$ once $x$ has been observed.
Suppose that $\xi = \int \rho \, dw > 0$, the probability that the mixture gives $x$. Observing $x$
changes the belief to the posterior $w^+$, with $w^+(s) = \int_s \rho / \xi \, dw$ for every
measurable $s \subseteq \Theta$, and the mixture then gives $x$ the probability
$\xi' = \int \rho' \, dw^+$. Let
$\mathrm{IG} = \mathrm{KL}(w^+ \,\|\, w) = \int \log (\rho / \xi) \, dw^+ \in [0, \infty]$ be the
information gain of the observation and $\mathrm{PG} = \log \xi' - \log \xi$ its prediction gain,
with the natural logarithm. Then:

1. $\xi \le \xi' \le 1$;
2. $\mathrm{IG} \le \log \bigl( \int \rho^2 \, dw / \xi^2 \bigr) \le \mathrm{PG}$; in particular
   the information gain is finite, and at most the prediction gain;
3. if $\xi < \xi' < 1$, then the pseudo-count $N = \xi (1 - \xi') / (\xi' - \xi)$ is positive and
   $\mathrm{PG} \le \log (1 + 1 / N)$, which is at most $1 / N$ and at most $1 / \sqrt{N}$.

Source: the bounds $\mathrm{IG} \le \mathrm{PG} \le 1/N$ and $\mathrm{PG} \le 1/\sqrt{N}$ of items 2
and 3 are M. G. Bellemare, S. Srinivasan, G. Ostrovski, T. Schaul, D. Saxton and R. Munos, *Unifying
Count-Based Exploration and Intrinsic Motivation*, Advances in Neural Information Processing Systems
29, 2016, Theorem 1 (Section 4), proof in Appendix A through Lemmas 1 and 2 (not read; unverified),
there for a mixture over learning-positive models, with the same posterior, recoding probability and
pseudo-count. Derived here: the intermediate bound $\log \bigl( \int \rho^2 \, dw / \xi^2 \bigr)$ of
item 2, with its proof. -/
theorem informationGain_le_predictionGain (w : Measure Θ) [IsProbabilityMeasure w]
    {ρ ρ' : Θ → ℝ} (hρ : Measurable ρ) (hρ' : Measurable ρ') (h0 : ∀ θ, 0 ≤ ρ θ)
    (hρρ' : ∀ θ, ρ θ ≤ ρ' θ) (h1 : ∀ θ, ρ' θ ≤ 1) (hξ : 0 < ∫ θ, ρ θ ∂w) :
    let ξ := ∫ θ, ρ θ ∂w
    let ξ' := ∫ θ, ρ' θ ∂mixturePosterior w ρ
    let N := ξ * (1 - ξ') / (ξ' - ξ)
    (ξ ≤ ξ' ∧ ξ' ≤ 1) ∧
      (klDiv (mixturePosterior w ρ) w ≤ ENNReal.ofReal (Real.log ((∫ θ, ρ θ ^ 2 ∂w) / ξ ^ 2)) ∧
        Real.log ((∫ θ, ρ θ ^ 2 ∂w) / ξ ^ 2) ≤ Real.log ξ' - Real.log ξ) ∧
      (ξ < ξ' → ξ' < 1 →
        0 < N ∧ Real.log ξ' - Real.log ξ ≤ Real.log (1 + 1 / N) ∧
          Real.log (1 + 1 / N) ≤ 1 / N ∧ Real.log (1 + 1 / N) ≤ 1 / Real.sqrt N) := by
  intro ξ ξ' N
  have hξd : ∫ θ, ρ θ ∂w = ξ := rfl
  have hξ'd : ξ' = ∫ θ, ρ' θ ∂mixturePosterior w ρ := rfl
  have hNd : N = ξ * (1 - ξ') / (ξ' - ξ) := rfl
  clear_value ξ ξ' N
  rw [hξd] at hξ
  have hρ1 : ∀ θ, ρ θ ≤ 1 := fun θ => (hρρ' θ).trans (h1 θ)
  have hρ'0 : ∀ θ, 0 ≤ ρ' θ := fun θ => (h0 θ).trans (hρρ' θ)
  -- integrability of the bounded functions involved
  have iρ : Integrable ρ w := integrable_of_abs_le hρ 1 fun θ => by
    rw [abs_of_nonneg (h0 θ)]; exact hρ1 θ
  have iρ2 : Integrable (fun θ => ρ θ ^ 2) w :=
    integrable_of_abs_le (f := fun θ => ρ θ ^ 2) (hρ.pow_const 2) 1
    fun θ => by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [h0 θ, hρ1 θ]
  have iρρ' : Integrable (fun θ => ρ θ * ρ' θ) w :=
    integrable_of_abs_le (f := fun θ => ρ θ * ρ' θ) (hρ.mul hρ') 1
    fun θ => by
      rw [abs_of_nonneg (mul_nonneg (h0 θ) (hρ'0 θ))]
      nlinarith [h0 θ, hρ'0 θ, h1 θ, hρ1 θ]
  -- the second moment `S` of `ρ`, and `c = S / ξ ≤ ξ'`
  set S := ∫ θ, ρ θ ^ 2 ∂w with hS
  have hξ'eq : ξ' = (∫ θ, ρ θ * ρ' θ ∂w) / ξ := by
    rw [hξ'd, integral_mixturePosterior w hρ h0, hξd, ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun θ => by ring)
  have hSξ : ξ ^ 2 ≤ S := by
    have hvar : 0 ≤ ∫ θ, (ρ θ - ξ) ^ 2 ∂w := integral_nonneg fun θ => sq_nonneg _
    have hexp : ∫ θ, (ρ θ - ξ) ^ 2 ∂w = S - ξ ^ 2 := by
      have e : (fun θ => (ρ θ - ξ) ^ 2) = fun θ => ρ θ ^ 2 + (-(2 * ξ) * ρ θ + ξ ^ 2) := by
        funext θ; ring
      have i1 : Integrable (fun θ => -(2 * ξ) * ρ θ + ξ ^ 2) w :=
        (iρ.const_mul _).add (integrable_const _)
      rw [e, integral_add iρ2 i1, integral_add (iρ.const_mul _) (integrable_const _),
        integral_const_mul, integral_const, hξd]
      simp only [probReal_univ, one_smul]
      ring
    linarith
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hSξ
  set c := S / ξ with hc
  have hc0 : 0 < c := div_pos hS0 hξ
  have hcξ' : c ≤ ξ' := by
    rw [hξ'eq, hc]
    refine div_le_div_of_nonneg_right ?_ hξ.le
    exact integral_mono iρ2 iρρ' fun θ => by
      change ρ θ ^ 2 ≤ ρ θ * ρ' θ
      nlinarith [h0 θ, hρρ' θ]
  have hξc : ξ ≤ c := by
    rw [hc, le_div_iff₀ hξ]
    nlinarith
  have hξξ' : ξ ≤ ξ' := hξc.trans hcξ'
  have hξ'1 : ξ' ≤ 1 := by
    rw [hξ'eq, div_le_one hξ, ← hξd]
    exact integral_mono iρρ' iρ fun θ => by
      change ρ θ * ρ' θ ≤ ρ θ
      nlinarith [h0 θ, h1 θ]
  have hSc : Real.log (S / ξ ^ 2) = Real.log c - Real.log ξ := by
    rw [hc, ← Real.log_div (div_pos hS0 hξ).ne' hξ.ne', div_div, sq]
  refine ⟨⟨hξξ', hξ'1⟩, ⟨?_, by rw [hSc]; linarith [Real.log_le_log hc0 hcξ']⟩,
    fun hlt hlt1 => ?_⟩
  · -- the information gain is at most `log c - log ξ`
    have hfm : Measurable fun θ => ENNReal.ofReal (ρ θ / ξ) := (hρ.div_const _).ennreal_ofReal
    have hpost : mixturePosterior w ρ = w.withDensity fun θ => ENNReal.ofReal (ρ θ / ξ) := by
      rw [mixturePosterior, hξd]
    have hfin : IsFiniteMeasure (mixturePosterior w ρ) := by
      rw [hpost]
      exact isFiniteMeasure_withDensity_ofReal (iρ.div_const _).hasFiniteIntegral
    -- the quadratic upper bound `g` of `klFun (ρ / ξ)`
    have hle : ∀ θ, klFun (ρ θ / ξ) ≤
        ρ θ ^ 2 / (ξ * c) + ((Real.log (c / ξ) - 2) / ξ * ρ θ + 1) := by
      intro θ
      rw [klFun_apply]
      rcases (h0 θ).eq_or_lt with h | h
      · rw [← h]
        simp
      · have ht : 0 < ρ θ / ξ := div_pos h hξ
        have hlog : Real.log (ρ θ / ξ) = Real.log (ρ θ / c) + Real.log (c / ξ) := by
          rw [← Real.log_mul (div_pos h hc0).ne' (div_pos hc0 hξ).ne']
          congr 1
          field_simp
        have hl := Real.log_le_sub_one_of_pos (div_pos h hc0)
        have key : ρ θ / ξ * Real.log (ρ θ / ξ) ≤
            ρ θ / ξ * (ρ θ / c - 1) + ρ θ / ξ * Real.log (c / ξ) := by
          rw [hlog, mul_add]
          linarith [mul_le_mul_of_nonneg_left hl ht.le]
        have e1 : ρ θ / ξ * (ρ θ / c - 1) + ρ θ / ξ * Real.log (c / ξ) + 1 - ρ θ / ξ =
            ρ θ ^ 2 / (ξ * c) + ((Real.log (c / ξ) - 2) / ξ * ρ θ + 1) := by
          field_simp
          ring
        linarith
    have i1 : Integrable (fun θ => (Real.log (c / ξ) - 2) / ξ * ρ θ + 1) w :=
      (iρ.const_mul _).add (integrable_const _)
    have i2 : Integrable (fun θ => ρ θ ^ 2 / (ξ * c)) w := iρ2.div_const _
    have ig : Integrable
        (fun θ => ρ θ ^ 2 / (ξ * c) + ((Real.log (c / ξ) - 2) / ξ * ρ θ + 1)) w := i2.add i1
    have hint : ∫ θ, ρ θ ^ 2 / (ξ * c) + ((Real.log (c / ξ) - 2) / ξ * ρ θ + 1) ∂w =
        Real.log c - Real.log ξ := by
      rw [integral_add i2 i1, integral_add (iρ.const_mul _) (integrable_const _), integral_div,
        integral_const_mul, integral_const, hξd, ← hS]
      simp only [probReal_univ, one_smul]
      rw [Real.log_div hc0.ne' hξ.ne', hc]
      field_simp
      ring
    have hrn : ∀ᵐ θ ∂w, ((mixturePosterior w ρ).rnDeriv w θ).toReal = ρ θ / ξ := by
      filter_upwards [Measure.rnDeriv_withDensity w hfm] with θ hθ
      rw [hpost, hθ, ENNReal.toReal_ofReal (div_nonneg (h0 θ) hξ.le)]
    calc klDiv (mixturePosterior w ρ) w
        = ∫⁻ θ, ENNReal.ofReal (klFun ((mixturePosterior w ρ).rnDeriv w θ).toReal) ∂w :=
          klDiv_eq_lintegral_klFun_of_ac (hpost ▸ withDensity_absolutelyContinuous _ _)
      _ = ∫⁻ θ, ENNReal.ofReal (klFun (ρ θ / ξ)) ∂w :=
          lintegral_congr_ae (hrn.mono fun θ hθ => by simp only [hθ])
      _ ≤ ∫⁻ θ, ENNReal.ofReal
            (ρ θ ^ 2 / (ξ * c) + ((Real.log (c / ξ) - 2) / ξ * ρ θ + 1)) ∂w :=
          lintegral_mono fun θ => ENNReal.ofReal_le_ofReal (hle θ)
      _ = ENNReal.ofReal
            (∫ θ, ρ θ ^ 2 / (ξ * c) + ((Real.log (c / ξ) - 2) / ξ * ρ θ + 1) ∂w) :=
          (ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ fun θ =>
            (klFun_nonneg (div_nonneg (h0 θ) hξ.le)).trans (hle θ))).symm
      _ = ENNReal.ofReal (Real.log (S / ξ ^ 2)) := by rw [hint, hSc]
  · -- the pseudo-count bounds
    have hξ'0 : 0 < ξ' := hξ.trans hlt
    have hN : 0 < N := hNd ▸ div_pos (mul_pos hξ (by linarith)) (by linarith)
    set z := ξ' / ξ - 1 with hz
    have hz0 : 0 ≤ z := by
      rw [hz, sub_nonneg, le_div_iff₀ hξ, one_mul]
      exact hlt.le
    have hzN : z ≤ 1 / N := by
      have e : 1 / N = (ξ' - ξ) / (ξ * (1 - ξ')) := by
        rw [hNd, one_div, inv_div]
      rw [e, hz, div_sub_one hξ.ne']
      exact div_le_div_of_nonneg_left (by linarith) (mul_pos hξ (by linarith))
        (by nlinarith)
    have hPG : Real.log ξ' - Real.log ξ = Real.log (1 + z) := by
      rw [hz, ← Real.log_div hξ'0.ne' hξ.ne', add_sub_cancel]
    have hN1 : 0 < 1 / N := one_div_pos.2 hN
    refine ⟨hN, ?_, ?_, ?_⟩
    · rw [hPG]
      exact Real.log_le_log (by linarith) (by linarith)
    · linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / N by linarith)]
    · refine (log_one_add_le_sqrt hN1.le).trans_eq ?_
      rw [Real.sqrt_div' 1 hN.le, Real.sqrt_one]

end Cslib.MachineLearning.Bayesian.PredictionGain
