/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import MathlibExt.InformationTheory.FiniteEntropy

/-!
# The cost of a misestimated reward under KL regularization

Fix a reference policy $\pi_{\mathrm{ref}}$ on a finite set of responses and $\beta > 0$. For a
reward $r$, the KL-regularized objective at a prompt $x$ is
$J_x(\delta) = \sum_y \delta(y)\, r(x, y) - \beta\, \mathrm{KL}(\delta \,\|\,
\pi_{\mathrm{ref}}(\cdot \mid x))$, and its maximizer is the tilted policy $\pi_r$, proportional to
$\pi_{\mathrm{ref}}\, e^{r/\beta}$. Maximizing instead with an estimated reward $\hat r$ gives the
tilted policy $\hat\pi = \pi_{\hat r}$. This file bounds the loss of objective under the true
reward:

* $J_x(\pi_r) - J_x(\hat\pi) = \beta\, \mathrm{KL}(\hat\pi \,\|\, \pi_r)$ at every prompt;
* if $a \le \hat r(x, y) - r(x, y) \le b$ for every response $y$ that $\pi_{\mathrm{ref}}(\cdot \mid
  x)$ charges, the loss is at most $\min\bigl(b - a, (b - a)^2 / (8\beta)\bigr)$;
* averaged over prompts drawn from $\rho$, the loss is at most the $\rho$-average of these bounds,
  and at most $\min(2\varepsilon, \varepsilon^2 / (2\beta))$ when
  $|\hat r - r| \le \varepsilon$ everywhere.

The bounds depend on $\hat r - r$ only through its range at each prompt, so they do not change
when a function of the prompt alone is added to $\hat r$, which does not change $\hat\pi$ either.

## Implementation notes

With $h = (\hat r - r)/\beta$, the linear bound compares the two terms of
$\mathrm{KL}(\hat\pi \,\|\, \pi_r) = \mathbb{E}_{\hat\pi} h - \log \mathbb{E}_{\pi_r} e^{h}$,
and the quadratic bound applies Hoeffding's lemma under $\hat\pi$.

## References

* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
  General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.KLRegularizedReward

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

variable {X Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
private theorem sum_toReal_eq_one (p : PMF Y) : ∑ y, (p y).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ => p.apply_ne_top y, h, ENNReal.toReal_one]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
-- Two tilted policies charge the same responses.
private theorem optimalPolicy_eq_zero_iff_optimalPolicy (r r' : X × Y → ℝ) (πref : X → PMF Y)
    (β : ℝ) (x : X) (y : Y) :
    optimalPolicy r' πref β x y = 0 ↔ optimalPolicy r πref β x y = 0 := by
  rw [optimalPolicy_eq_zero_iff, optimalPolicy_eq_zero_iff]

private theorem klDiv_optimalPolicy_ne_top (r r' : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ)
    (x : X) :
    klDiv (optimalPolicy r' πref β x).toMeasure (optimalPolicy r πref β x).toMeasure ≠ ⊤ :=
  klDiv_ne_top (toMeasure_absolutelyContinuous fun y hy =>
    (optimalPolicy_eq_zero_iff_optimalPolicy r r' πref β x y).2 hy) Integrable.of_finite

-- The objective of a tilted policy at a prompt, as a real number.
theorem promptObjective_optimalPolicy (r r' : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ}
    (hβ : 0 < β) (x : X) :
    promptObjective r πref β x (optimalPolicy r' πref β x) =
      ((β * Real.log (partitionFunction r πref β x) - β *
        (klDiv (optimalPolicy r' πref β x).toMeasure (optimalPolicy r πref β x).toMeasure).toReal :
          ℝ) : EReal) := by
  rw [promptObjective_eq_sub_klDiv r πref hβ x,
    ← EReal.coe_ennreal_toReal (klDiv_optimalPolicy_ne_top r r' πref β x), ← EReal.coe_mul,
    ← EReal.coe_sub]

-- The loss of objective at a prompt is `β KL(π̂ ‖ π_r)`: main's identity for the objective,
-- whose maximal value `β log Z(x)` is attained at `π_r`.
theorem promptObjective_optimalPolicy_sub_eq (r rh : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ}
    (hβ : 0 < β) (x : X) :
    promptObjective r πref β x (optimalPolicy r πref β x) -
        promptObjective r πref β x (optimalPolicy rh πref β x) =
      ((β * (klDiv (optimalPolicy rh πref β x).toMeasure
        (optimalPolicy r πref β x).toMeasure).toReal : ℝ) : EReal) := by
  rw [promptObjective_optimalPolicy r r πref hβ x, promptObjective_optimalPolicy r rh πref hβ x,
    klDiv_self, ENNReal.toReal_zero, ← EReal.coe_sub]
  congr 1
  ring

-- The divergence of `π̂` from `π_r` at a prompt:
-- `∑ y, π̂(y) (rh - r)(x, y) / β + log Z_r(x) - log Z_rh(x)`.
private theorem toReal_klDiv_optimalPolicy (r rh : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ}
    (hβ : 0 < β) (x : X) :
    (klDiv (optimalPolicy rh πref β x).toMeasure (optimalPolicy r πref β x).toMeasure).toReal =
      (∑ y, (optimalPolicy rh πref β x y).toReal * (rh (x, y) - r (x, y))) / β +
        Real.log (partitionFunction r πref β x) - Real.log (partitionFunction rh πref β x) := by
  have hZ := partitionFunction_pos r πref β x
  have hZ' := partitionFunction_pos rh πref β x
  rw [toReal_klDiv_toMeasure fun y hy =>
    (optimalPolicy_eq_zero_iff_optimalPolicy r rh πref β x y).2 hy]
  have hterm : ∀ y, (optimalPolicy rh πref β x y).toReal *
      Real.log ((optimalPolicy rh πref β x y).toReal / (optimalPolicy r πref β x y).toReal) =
      (optimalPolicy rh πref β x y).toReal * (rh (x, y) - r (x, y)) / β +
        (optimalPolicy rh πref β x y).toReal *
          (Real.log (partitionFunction r πref β x) - Real.log (partitionFunction rh πref β x)) := by
    intro y
    rcases eq_or_ne (optimalPolicy rh πref β x y) 0 with h0 | h0
    · simp [h0]
    · have hw : 0 < (πref x y).toReal := ENNReal.toReal_pos
        (fun h => h0 ((optimalPolicy_eq_zero_iff rh πref β x y).2 h)) (PMF.apply_ne_top _ _)
      have he := Real.exp_pos (r (x, y) / β)
      have he' := Real.exp_pos (rh (x, y) / β)
      rw [optimalPolicy_toReal rh, optimalPolicy_toReal r,
        Real.log_div (div_pos (mul_pos hw he') hZ').ne' (div_pos (mul_pos hw he) hZ).ne',
        Real.log_div (mul_pos hw he').ne' hZ'.ne', Real.log_div (mul_pos hw he).ne' hZ.ne',
        Real.log_mul hw.ne' he'.ne', Real.log_mul hw.ne' he.ne', Real.log_exp, Real.log_exp]
      field_simp
      ring
  rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_toReal_eq_one, one_mul, ← Finset.sum_div]
  ring

-- The linear bound: `KL(π̂ ‖ π_r) ≤ (b - a) / β`.
private theorem toReal_klDiv_optimalPolicy_le_linear (r rh : X × Y → ℝ) (πref : X → PMF Y)
    {β : ℝ} (hβ : 0 < β) (x : X) {a b : ℝ}
    (hab : ∀ y, πref x y ≠ 0 → rh (x, y) - r (x, y) ∈ Set.Icc a b) :
    (klDiv (optimalPolicy rh πref β x).toMeasure (optimalPolicy r πref β x).toMeasure).toReal ≤
      (b - a) / β := by
  have hZ := partitionFunction_pos r πref β x
  have hZ' := partitionFunction_pos rh πref β x
  rw [toReal_klDiv_optimalPolicy r rh πref hβ x]
  -- the mean of `rh - r` under `π̂` is at most `b`
  have hmean : ∑ y, (optimalPolicy rh πref β x y).toReal * (rh (x, y) - r (x, y)) ≤ b := by
    calc ∑ y, (optimalPolicy rh πref β x y).toReal * (rh (x, y) - r (x, y))
        ≤ ∑ y, (optimalPolicy rh πref β x y).toReal * b := Finset.sum_le_sum fun y _ => by
          rcases eq_or_ne (optimalPolicy rh πref β x y) 0 with h0 | h0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left (hab y fun h =>
              h0 ((optimalPolicy_eq_zero_iff rh πref β x y).2 h)).2 ENNReal.toReal_nonneg
      _ = b := by rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul]
  -- `Z_rh(x) ≥ e^{a / β} Z_r(x)`
  have hZle : Real.exp (a / β) * partitionFunction r πref β x ≤
      partitionFunction rh πref β x := by
    unfold partitionFunction
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rcases eq_or_ne (πref x y) 0 with h0 | h0
    · simp [h0]
    · have h := (hab y h0).1
      rw [mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ENNReal.toReal_nonneg
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hβ.le
  have hlog : a / β + Real.log (partitionFunction r πref β x) ≤
      Real.log (partitionFunction rh πref β x) := by
    rw [← Real.log_exp (a / β), ← Real.log_mul (Real.exp_pos _).ne' hZ.ne']
    exact Real.log_le_log (mul_pos (Real.exp_pos _) hZ) hZle
  have hdiv : (∑ y, (optimalPolicy rh πref β x y).toReal * (rh (x, y) - r (x, y))) / β ≤ b / β :=
    div_le_div_of_nonneg_right hmean hβ.le
  rw [sub_div]
  linarith

-- The quadratic bound: `KL(π̂ ‖ π_r) ≤ ((b - a) / β)² / 8`, by Hoeffding's lemma under `π̂`.
private theorem toReal_klDiv_optimalPolicy_le_quadratic (r rh : X × Y → ℝ) (πref : X → PMF Y)
    {β : ℝ} (hβ : 0 < β) (x : X) {a b : ℝ}
    (hab : ∀ y, πref x y ≠ 0 → rh (x, y) - r (x, y) ∈ Set.Icc a b) :
    (klDiv (optimalPolicy rh πref β x).toMeasure (optimalPolicy r πref β x).toMeasure).toReal ≤
      (b - a) ^ 2 / (8 * β ^ 2) := by
  have hZ := partitionFunction_pos r πref β x
  have hZ' := partitionFunction_pos rh πref β x
  set q := optimalPolicy rh πref β x
  set K := (klDiv q.toMeasure (optimalPolicy r πref β x).toMeasure).toReal
  set S := ∑ y, (q y).toReal * (rh (x, y) - r (x, y))
  let f : Y → ℝ := fun y => -(rh (x, y) - r (x, y)) / β
  -- `f` takes values in `[-b / β, -a / β]` almost surely under `π̂`
  have hbound : ∀ᵐ y ∂q.toMeasure, f y ∈ Set.Icc (-b / β) (-a / β) := by
    rw [ae_iff]
    refine (PMF.toMeasure_apply_eq_zero_iff q (Set.toFinite _).measurableSet).2
      (Set.disjoint_left.2 fun y hy hn => hn ?_)
    have hy' : πref x y ≠ 0 := fun h =>
      (PMF.mem_support_iff q y).1 hy ((optimalPolicy_eq_zero_iff rh πref β x y).2 h)
    obtain ⟨h1, h2⟩ := hab y hy'
    exact ⟨div_le_div_of_nonneg_right (by linarith) hβ.le,
      div_le_div_of_nonneg_right (by linarith) hβ.le⟩
  have hsub := hasSubgaussianMGF_of_mem_Icc (Measurable.of_discrete (f := f)).aemeasurable hbound
  have hmgf := hsub.mgf_le 1
  -- the moment generating function at `1` is `exp KL(π̂ ‖ π_r)`
  have hmean : ∫ y, f y ∂q.toMeasure = -S / β := by
    rw [PMF.integral_eq_sum]
    simp only [f, smul_eq_mul, S, Finset.sum_div, neg_div]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hK : K = S / β + Real.log (partitionFunction r πref β x) -
      Real.log (partitionFunction rh πref β x) := toReal_klDiv_optimalPolicy r rh πref hβ x
  have hexpK : Real.exp K = Real.exp (S / β) * partitionFunction r πref β x /
      partitionFunction rh πref β x := by
    rw [hK, Real.exp_sub, Real.exp_add, Real.exp_log hZ, Real.exp_log hZ']
  have hval : mgf (fun y => f y - ∫ y, f y ∂q.toMeasure) q.toMeasure 1 = Real.exp K := by
    rw [mgf, PMF.integral_eq_sum, hmean]
    have hterm : ∀ y, (q y).toReal • Real.exp (1 * (f y - -S / β)) =
        (optimalPolicy r πref β x y).toReal * Real.exp K := by
      intro y
      rw [hexpK, smul_eq_mul, optimalPolicy_toReal rh, optimalPolicy_toReal r]
      have hexp : Real.exp (rh (x, y) / β) * Real.exp (1 * (f y - -S / β)) =
          Real.exp (r (x, y) / β) * Real.exp (S / β) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        simp only [f]
        ring
      have hZne := hZ.ne'
      generalize Real.exp (rh (x, y) / β) = e1 at hexp ⊢
      generalize Real.exp (1 * (f y - -S / β)) = e2 at hexp ⊢
      generalize Real.exp (r (x, y) / β) = e3 at hexp ⊢
      generalize Real.exp (S / β) = e4 at hexp ⊢
      calc (πref x y).toReal * e1 / partitionFunction rh πref β x * e2
          = (πref x y).toReal * (e1 * e2) / partitionFunction rh πref β x := by ring
        _ = (πref x y).toReal * (e3 * e4) / partitionFunction rh πref β x := by rw [hexp]
        _ = (πref x y).toReal * e3 / partitionFunction r πref β x *
              (e4 * partitionFunction r πref β x / partitionFunction rh πref β x) := by
            field_simp
    rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.sum_mul, sum_toReal_eq_one, one_mul]
  rw [hval] at hmgf
  have hc : ((‖-a / β - -b / β‖₊ / 2) ^ 2 : NNReal) * (1 : ℝ) ^ 2 / 2 =
      (b - a) ^ 2 / (8 * β ^ 2) := by
    push_cast
    rw [Real.norm_eq_abs, div_pow, sq_abs]
    field_simp
    ring
  rw [hc] at hmgf
  exact Real.exp_le_exp.1 hmgf

/-- **The cost of a misestimated reward at a prompt.** Let $X$ be a set of prompts, $Y$ a finite
set of responses with a σ-algebra in which every singleton is measurable, $\pi_{\mathrm{ref}}$ a
reference policy, a map assigning to each prompt $x$ a probability mass function
$\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, and $\beta > 0$. For a reward
$r : X \times Y \to \mathbb{R}$ and a probability mass function $\delta$ on $Y$, let
$J_x(\delta) = \sum_{y} \delta(y)\, r(x, y) - \beta\, \mathrm{KL}(\delta \,\|\,
\pi_{\mathrm{ref}}(\cdot \mid x))$, in $[-\infty, \infty)$, where $\mathrm{KL} \in [0, \infty]$ is
the Kullback–Leibler divergence of the laws on $Y$. For a reward $s$, let $\pi_s(\cdot \mid x)$ be
the probability mass function $\pi_s(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)\, e^{s(x, y)/\beta} /
\sum_{y'} \pi_{\mathrm{ref}}(y' \mid x)\, e^{s(x, y')/\beta}$. Let $\hat r$ be a second reward,
$\hat\pi = \pi_{\hat r}$, and $x$ a prompt with real numbers $a$ and $b$ such that
$a \le \hat r(x, y) - r(x, y) \le b$ for every response $y$ with $\pi_{\mathrm{ref}}(y \mid x) > 0$.
Then

$$J_x(\pi_r(\cdot \mid x)) - J_x(\hat\pi(\cdot \mid x))
  = \beta\, \mathrm{KL}\bigl(\hat\pi(\cdot \mid x) \,\|\, \pi_r(\cdot \mid x)\bigr)
  \le \min\Bigl(b - a, \frac{(b - a)^2}{8 \beta}\Bigr),$$

where the divergence is finite.

Source: the identity is that of the optimal policy of KL-regularized rewards, applied to
$\hat\pi$: M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and
R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*,
AISTATS 2024, Appendix A.1 (not read; unverified). The finiteness of the divergence and the
bound are derived here. -/
theorem promptObjective_optimalPolicy_sub_le (r rh : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ}
    (hβ : 0 < β) (x : X) {a b : ℝ}
    (hab : ∀ y, πref x y ≠ 0 → rh (x, y) - r (x, y) ∈ Set.Icc a b) :
    klDiv (optimalPolicy rh πref β x).toMeasure (optimalPolicy r πref β x).toMeasure ≠ ⊤ ∧
    promptObjective r πref β x (optimalPolicy r πref β x) -
        promptObjective r πref β x (optimalPolicy rh πref β x) =
      ((β * (klDiv (optimalPolicy rh πref β x).toMeasure
        (optimalPolicy r πref β x).toMeasure).toReal : ℝ) : EReal) ∧
    β * (klDiv (optimalPolicy rh πref β x).toMeasure
        (optimalPolicy r πref β x).toMeasure).toReal ≤ min (b - a) ((b - a) ^ 2 / (8 * β)) := by
  refine ⟨klDiv_optimalPolicy_ne_top r rh πref β x,
    promptObjective_optimalPolicy_sub_eq r rh πref hβ x, le_min ?_ ?_⟩
  · have h := toReal_klDiv_optimalPolicy_le_linear r rh πref hβ x hab
    calc _ ≤ β * ((b - a) / β) := mul_le_mul_of_nonneg_left h hβ.le
      _ = b - a := by field_simp
  · have h := toReal_klDiv_optimalPolicy_le_quadratic r rh πref hβ x hab
    calc _ ≤ β * ((b - a) ^ 2 / (8 * β ^ 2)) := mul_le_mul_of_nonneg_left h hβ.le
      _ = (b - a) ^ 2 / (8 * β) := by field_simp

variable [Fintype X]

/-- **The cost of a misestimated reward, averaged over prompts.** Let $X$ be a finite set of
prompts, $Y$ a finite set of responses with a σ-algebra in which every singleton is measurable,
$\rho$ a probability mass function on $X$, $\pi_{\mathrm{ref}}$ a reference policy, a map assigning
to each prompt $x$ a probability mass function $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, and
$\beta > 0$. For a reward $r : X \times Y \to \mathbb{R}$ and a policy $\pi$, let
$J(\pi) = \sum_{x} \rho(x) \bigl(\sum_{y} \pi(y \mid x)\, r(x, y) - \beta\,
\mathrm{KL}(\pi(\cdot \mid x) \,\|\, \pi_{\mathrm{ref}}(\cdot \mid x))\bigr)$, in
$[-\infty, \infty)$ with $0 \cdot (-\infty) = 0$, where $\mathrm{KL} \in [0, \infty]$ is the
Kullback–Leibler divergence of the laws on $Y$. For a reward $s$, let $\pi_s$ be the policy with
$\pi_s(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)\, e^{s(x, y)/\beta} /
\sum_{y'} \pi_{\mathrm{ref}}(y' \mid x)\, e^{s(x, y')/\beta}$. Let $\hat r$ be a second reward,
$\hat\pi = \pi_{\hat r}$, and $a, b : X \to \mathbb{R}$ with
$a(x) \le \hat r(x, y) - r(x, y) \le b(x)$ for every prompt $x$ and every response $y$ with
$\pi_{\mathrm{ref}}(y \mid x) > 0$. Then

$$J(\pi_r) - J(\hat\pi) = \sum_{x} \rho(x)\, \beta\, \mathrm{KL}\bigl(\hat\pi(\cdot \mid x) \,\|\,
  \pi_r(\cdot \mid x)\bigr) \le \sum_{x} \rho(x) \min\Bigl(b(x) - a(x),
  \frac{(b(x) - a(x))^2}{8 \beta}\Bigr),$$

where every divergence is finite.

Source: the identity is, at each prompt, that of the optimal policy of KL-regularized rewards,
applied to $\hat\pi$: M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello,
M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human
Preferences*, AISTATS 2024, Appendix A.1 (not read; unverified). The finiteness of the
divergences and the bound are derived here. -/
theorem objective_optimalPolicy_sub_le (ρ : PMF X) (r rh : X × Y → ℝ) (πref : X → PMF Y)
    {β : ℝ} (hβ : 0 < β) {a b : X → ℝ}
    (hab : ∀ x y, πref x y ≠ 0 → rh (x, y) - r (x, y) ∈ Set.Icc (a x) (b x)) :
    (∀ x, klDiv (optimalPolicy rh πref β x).toMeasure (optimalPolicy r πref β x).toMeasure ≠ ⊤) ∧
    objective ρ r πref β (optimalPolicy r πref β) - objective ρ r πref β (optimalPolicy rh πref β) =
      ((∑ x, (ρ x).toReal * (β * (klDiv (optimalPolicy rh πref β x).toMeasure
        (optimalPolicy r πref β x).toMeasure).toReal) : ℝ) : EReal) ∧
    ∑ x, (ρ x).toReal * (β * (klDiv (optimalPolicy rh πref β x).toMeasure
        (optimalPolicy r πref β x).toMeasure).toReal) ≤
      ∑ x, (ρ x).toReal * min (b x - a x) ((b x - a x) ^ 2 / (8 * β)) := by
  have hobj : ∀ r' : X × Y → ℝ, objective ρ r πref β (optimalPolicy r' πref β) =
      ((∑ x, (ρ x).toReal * (β * Real.log (partitionFunction r πref β x) - β *
        (klDiv (optimalPolicy r' πref β x).toMeasure
          (optimalPolicy r πref β x).toMeasure).toReal) : ℝ) : EReal) := fun r' => by
    rw [objective, EReal.coe_finsetSum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [promptObjective_optimalPolicy r r' πref hβ x, ← EReal.coe_mul]
  refine ⟨fun x => klDiv_optimalPolicy_ne_top r rh πref β x, ?_,
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (promptObjective_optimalPolicy_sub_le r rh πref hβ x (hab x)).2.2 ENNReal.toReal_nonneg⟩
  rw [hobj r, hobj rh, ← EReal.coe_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [klDiv_self, ENNReal.toReal_zero]
  ring

/-- **The cost of a uniformly small reward error.** Let $X$ be a finite set of prompts, $Y$ a
finite set of responses with a σ-algebra in which every singleton is measurable, $\rho$ a
probability mass function on $X$, $\pi_{\mathrm{ref}}$ a reference policy, a map assigning to each
prompt $x$ a probability mass function $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, and $\beta > 0$.
For a reward $r : X \times Y \to \mathbb{R}$ and a policy $\pi$, let
$J(\pi) = \sum_{x} \rho(x) \bigl(\sum_{y} \pi(y \mid x)\, r(x, y) - \beta\,
\mathrm{KL}(\pi(\cdot \mid x) \,\|\, \pi_{\mathrm{ref}}(\cdot \mid x))\bigr)$, in
$[-\infty, \infty)$ with $0 \cdot (-\infty) = 0$, where $\mathrm{KL} \in [0, \infty]$ is the
Kullback–Leibler divergence of the laws on $Y$. For a reward $s$, let $\pi_s$ be the policy with
$\pi_s(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)\, e^{s(x, y)/\beta} /
\sum_{y'} \pi_{\mathrm{ref}}(y' \mid x)\, e^{s(x, y')/\beta}$. If a second reward $\hat r$ satisfies
$|\hat r(x, y) - r(x, y)| \le \varepsilon$ for all $x$ and $y$, then

$$J(\pi_r) - J(\pi_{\hat r}) \le \min\Bigl(2 \varepsilon, \frac{\varepsilon^2}{2 \beta}\Bigr).$$

Source: derived here. -/
theorem objective_optimalPolicy_sub_le_of_abs_le (ρ : PMF X) (r rh : X × Y → ℝ)
    (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β) {ε : ℝ}
    (hε : ∀ x y, |rh (x, y) - r (x, y)| ≤ ε) :
    objective ρ r πref β (optimalPolicy r πref β) -
        objective ρ r πref β (optimalPolicy rh πref β) ≤
      ((min (2 * ε) (ε ^ 2 / (2 * β)) : ℝ) : EReal) := by
  obtain ⟨-, heq, hle⟩ := objective_optimalPolicy_sub_le ρ r rh πref hβ (a := fun _ => -ε)
    (b := fun _ => ε) fun x y _ => abs_le.1 (hε x y)
  rw [heq, EReal.coe_le_coe_iff]
  refine hle.trans_eq ?_
  rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul]
  congr 1 <;> [ring; (field_simp; ring)]

end Cslib.MachineLearning.KLRegularizedReward
