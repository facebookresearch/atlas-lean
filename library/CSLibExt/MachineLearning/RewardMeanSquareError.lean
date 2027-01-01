/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
import CSLibExt.MachineLearning.KLRegularizedSensitivity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.Probability.FiniteProbability

/-!
# The loss of a policy tuned with a reward estimate of small mean-square error

A reward estimate $\hat r$ is fitted to answers of a reference model, and its quality is measured
by its mean-square error on such answers. A policy is then tuned with $\hat r$ and a
relative-entropy penalty of weight $\beta > 0$. How good is this policy for the true reward $r$?
The tuned policy can prefer answers that the reference gives rarely, where the error may be large.

At a prompt $x$ with reference law $\pi_{\mathrm{ref}}(\cdot \mid x)$ on finitely many answers,
the objective of a law $\delta$ is
$J_x(\delta) = \sum_y \delta(y)\, r(x, y) - \beta\, \mathrm{KL}(\delta \,\|\,
\pi_{\mathrm{ref}}(\cdot \mid x))$, and the tuned policy for a reward $s$ is
$\pi_s \propto \pi_{\mathrm{ref}}\, e^{s/\beta}$. The loss is $J_x(\pi_r) - J_x(\pi_{\hat r})$.

* `promptObjective_sub_le_meanSquare`: if $r$ and $\hat r$ take values in an interval of length
  $R$ on the answers that the reference charges, the loss is at most
  $e^{R/\beta} / (2\beta)$ times the mean-square error
  $\sum_y \pi_{\mathrm{ref}}(y \mid x) (\hat r(x, y) - r(x, y))^2$; if this error is at most
  $\varepsilon^2$ with $\varepsilon > 0$ and $R \le \beta \log(1/\varepsilon)$, the loss is at
  most $\varepsilon / (2\beta)$.
* `objective_sub_le_meanSquare`: the same for the objective averaged over prompts drawn from a
  law, with an interval of length $R$ at each prompt charged by the law.
* `promptObjective_sub_rare`: with two answers, a reference that gives the first answer probability
  $m = e^{-1/\beta}$, the true reward $0$ and the estimate $1$ on that answer and $0$ on the other,
  the mean-square error is $m$, the tuned policy gives the first answer probability $1/(2 - m)$, and
  the loss is $1/(2 - m) - \beta \log(2 - m)$, at least $(1/2 - \beta \log 2)\, e^{1/\beta}$ times
  the mean-square error.

The last factor is positive for $\beta < 1/(2 \log 2)$. So for a small penalty the error must be
small on the scale $e^{-R/\beta}$, not only small. Nothing here concerns how the estimate is
trained or how it generalizes.

## Implementation notes

Along the rewards $r_t = r + t(\hat r - r)$, $t \in [0, 1]$, the function
$\varphi(t) = \beta \log Z_0 - \beta \log Z_t + t\, \mathbb{E}_{\pi_{r_t}}(\hat r - r)$, with $Z_t$
the normalizing constant of $\pi_{r_t}$, vanishes at $0$, equals the loss at $1$, and has
derivative $t \operatorname{Var}_{\pi_{r_t}}(\hat r - r) / \beta$. The derivative of
$\beta \log Z_t$ is the derivative of the scaled log-partition function in the reward. The policy
$\pi_{r_t}$ is at most $e^{R/\beta}$ times the reference, which bounds the variance by
$e^{R/\beta}$ times the mean-square error.

## References

* L. Gao, J. Schulman and J. Hilton, *Scaling Laws for Reward Model Overoptimization*, ICML 2023
  (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.RewardMeanSquareError

open MeasureTheory InformationTheory Finset Cslib.MachineLearning.KLRegularizedReward

variable {X Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-! ### The loss as a real number -/

-- The objective under the reward `r` of the tilted policy of a reward `r'`, as a real number:
-- `∑ π'(y) (r - r')(x, y) + β log Z_{r'}(x)`.
private lemma promptObjective_optimalPolicy_eq (r r' : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ}
    (hβ : 0 < β) (x : X) :
    promptObjective r πref β x (optimalPolicy r' πref β x) =
      ((∑ y, (optimalPolicy r' πref β x y).toReal * (r (x, y) - r' (x, y)) +
        β * Real.log (partitionFunction r' πref β x) : ℝ) : EReal) := by
  have hpt : ∀ y, πref x y = 0 → optimalPolicy r' πref β x y = 0 := fun y hy =>
    (optimalPolicy_eq_zero_iff r' πref β x y).2 hy
  rw [promptObjective_eq_coe r πref β x (toMeasure_absolutelyContinuous hpt),
    ← toReal_klDiv_toMeasure hpt, (klDiv_optimalPolicy r' πref x β).2]
  congr 1
  simp only [mul_sub, sum_sub_distrib]
  field_simp
  ring

-- The loss at a prompt, as a real number: `β log Z_r - β log Z_rh + ∑ π̂(y) (rh - r)(x, y)`.
private lemma promptObjective_sub_eq (r rh : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ}
    (hβ : 0 < β) (x : X) :
    promptObjective r πref β x (optimalPolicy r πref β x) -
        promptObjective r πref β x (optimalPolicy rh πref β x) =
      ((β * Real.log (partitionFunction r πref β x) -
        β * Real.log (partitionFunction rh πref β x) +
        ∑ y, (optimalPolicy rh πref β x y).toReal * (rh (x, y) - r (x, y)) : ℝ) : EReal) := by
  rw [promptObjective_optimalPolicy_eq r r πref hβ x,
    promptObjective_optimalPolicy_eq r rh πref hβ x, ← EReal.coe_sub]
  congr 1
  simp only [sub_self, mul_zero, sum_const_zero, zero_add, mul_sub, sum_sub_distrib]
  ring

/-! ### The bound on the loss -/

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
-- The real loss is at most `e^{R/β} / (2β)` times the mean-square error under the reference.
private lemma loss_le (r rh : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β) (x : X)
    {a R : ℝ} (hr : ∀ y, πref x y ≠ 0 → r (x, y) ∈ Set.Icc a (a + R))
    (hrh : ∀ y, πref x y ≠ 0 → rh (x, y) ∈ Set.Icc a (a + R)) :
    β * Real.log (partitionFunction r πref β x) - β * Real.log (partitionFunction rh πref β x) +
        ∑ y, (optimalPolicy rh πref β x y).toReal * (rh (x, y) - r (x, y)) ≤
      Real.exp (R / β) / (2 * β) * ∑ y, (πref x y).toReal * (rh (x, y) - r (x, y)) ^ 2 := by
  have hβ0 := hβ.ne'
  set D : Y → ℝ := fun y => rh (x, y) - r (x, y) with hD
  set M := ∑ y, (πref x y).toReal * D y ^ 2 with hM
  set C := Real.exp (R / β) * M / β with hC
  -- the rewards on the segment from `r` to `rh`
  set rt : ℝ → X × Y → ℝ := fun t p => r p + t * (rh p - r p) with hrt
  set Z : ℝ → ℝ := fun t => partitionFunction (rt t) πref β x with hZ
  set E : ℝ → ℝ := fun t => ∑ y, (optimalPolicy (rt t) πref β x y).toReal * D y with hE
  set S : ℝ → ℝ := fun t => ∑ y, (optimalPolicy (rt t) πref β x y).toReal * D y ^ 2 with hS
  set N : ℝ → ℝ := fun t => ∑ y, (πref x y).toReal * D y * Real.exp (rt t (x, y) / β) with hN
  set Q : ℝ → ℝ := fun t => ∑ y, (πref x y).toReal * D y ^ 2 * Real.exp (rt t (x, y) / β)
    with hQ
  have hZpos : ∀ t, 0 < Z t := fun t => partitionFunction_pos (rt t) πref β x
  have hEq : ∀ t, E t = N t / Z t := fun t => by
    simp only [hE, hN, hZ, sum_div]
    refine sum_congr rfl fun y _ => ?_
    rw [optimalPolicy_toReal]
    ring
  have hSq : ∀ t, S t = Q t / Z t := fun t => by
    simp only [hS, hQ, hZ, sum_div]
    refine sum_congr rfl fun y _ => ?_
    rw [optimalPolicy_toReal]
    ring
  -- derivatives of the exponential sums
  have hexp : ∀ (c : Y → ℝ) (t : ℝ), HasDerivAt
      (fun s => ∑ y, c y * Real.exp (rt s (x, y) / β))
      (∑ y, c y * (Real.exp (rt t (x, y) / β) * (D y / β))) t := fun c t => by
    refine HasDerivAt.fun_sum fun y _ => ?_
    have h : HasDerivAt (fun s => rt s (x, y) / β) (D y / β) t := by
      have := (((hasDerivAt_id t).mul_const (rh (x, y) - r (x, y))).const_add
        (r (x, y))).div_const β
      simpa [hrt, hD] using this
    exact h.exp.const_mul (c y)
  have hZd : ∀ t, HasDerivAt Z (N t / β) t := fun t => by
    have h := hexp (fun y => (πref x y).toReal) t
    refine h.congr_deriv ?_
    simp only [hN, sum_div]
    refine sum_congr rfl fun y _ => ?_
    ring
  have hNd : ∀ t, HasDerivAt N (Q t / β) t := fun t => by
    have h := hexp (fun y => (πref x y).toReal * D y) t
    refine h.congr_deriv ?_
    simp only [hQ, sum_div]
    refine sum_congr rfl fun y _ => ?_
    ring
  have hEd : ∀ t, HasDerivAt E ((S t - E t ^ 2) / β) t := fun t => by
    have h := (hNd t).div (hZd t) (hZpos t).ne'
    have hfun : E = fun s => N s / Z s := funext hEq
    have h' : HasDerivAt E ((Q t / β * Z t - N t * (N t / β)) / Z t ^ 2) t := by
      rw [hfun]
      exact h
    refine h'.congr_deriv ?_
    rw [hEq t, hSq t]
    have := (hZpos t).ne'
    field_simp
  -- the derivative of `β log Z` along the segment, from the derivative in the reward
  have hGd : ∀ t, HasDerivAt (fun s => β * Real.log (Z s)) (E t) t := fun t => by
    have hline : HasDerivAt (fun s : ℝ => fun y : Y => r (x, y) + s * D y) D t := by
      rw [hasDerivAt_pi]
      intro y
      simpa using ((hasDerivAt_id t).mul_const (D y)).const_add (r (x, y))
    have h := (hasFDerivAt_mul_log_partitionFunction (rt t) πref hβ0 x).comp_hasDerivAt t hline
    refine h.congr_deriv ?_
    simp [hE]
  -- the loss along the segment and its derivative
  set L : ℝ → ℝ := fun t => β * Real.log (Z 0) - β * Real.log (Z t) + t * E t with hL
  have hLd : ∀ t, HasDerivAt L (t * ((S t - E t ^ 2) / β)) t := fun t => by
    have h := ((hGd t).const_sub (β * Real.log (Z 0))).add ((hasDerivAt_id t).mul (hEd t))
    refine h.congr_deriv ?_
    simp only [id]
    ring
  -- on the segment the tilted policy is at most `e^{R/β}` times the reference
  have hP : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y,
      (optimalPolicy (rt t) πref β x y).toReal ≤ Real.exp (R / β) * (πref x y).toReal := by
    intro t ht y
    rcases eq_or_ne (πref x y) 0 with h0 | h0
    · rw [(optimalPolicy_eq_zero_iff (rt t) πref β x y).2 h0, h0]
      simp
    have hmem : ∀ z, πref x z ≠ 0 → rt t (x, z) ∈ Set.Icc a (a + R) := fun z hz => by
      obtain ⟨h1, h2⟩ := hr z hz
      obtain ⟨h3, h4⟩ := hrh z hz
      obtain ⟨t0, t1⟩ := ht
      simp only [hrt, Set.mem_Icc]
      constructor <;> nlinarith
    have hZlow : Real.exp (a / β) ≤ Z t := by
      calc Real.exp (a / β) = ∑ z, (πref x z).toReal * Real.exp (a / β) := by
            rw [← sum_mul, MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, one_mul]
        _ ≤ Z t := sum_le_sum fun z _ => by
            rcases eq_or_ne (πref x z) 0 with hz | hz
            · simp [hz]
            · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
                (div_le_div_of_nonneg_right (hmem z hz).1 hβ.le)) ENNReal.toReal_nonneg
    have hup : Real.exp (rt t (x, y) / β) ≤ Real.exp (R / β) * Real.exp (a / β) := by
      rw [← Real.exp_add, ← add_div, add_comm]
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hmem y h0).2 hβ.le)
    rw [optimalPolicy_toReal, div_le_iff₀ (hZpos t)]
    calc (πref x y).toReal * Real.exp (rt t (x, y) / β)
        ≤ (πref x y).toReal * (Real.exp (R / β) * Real.exp (a / β)) :=
          mul_le_mul_of_nonneg_left hup ENNReal.toReal_nonneg
      _ ≤ (πref x y).toReal * (Real.exp (R / β) * Z t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZlow (Real.exp_pos _).le)
            ENNReal.toReal_nonneg
      _ = Real.exp (R / β) * (πref x y).toReal * Z t := by ring
  have hSle : ∀ t ∈ Set.Icc (0 : ℝ) 1, S t ≤ Real.exp (R / β) * M := fun t ht => by
    simp only [hS, hM, mul_sum]
    refine sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_right (hP t ht y) (sq_nonneg (D y))
    linarith
  -- the comparison function is nondecreasing on `[0, 1]`
  set ψ : ℝ → ℝ := fun t => C / 2 * t ^ 2 - L t with hψ
  have hψd : ∀ t, HasDerivAt ψ (C * t - t * ((S t - E t ^ 2) / β)) t := fun t => by
    have h := (((hasDerivAt_id t).pow 2).const_mul (C / 2)).sub (hLd t)
    refine h.congr_deriv ?_
    simp only [id]
    ring
  have hmono : MonotoneOn ψ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hψd t).continuousAt.continuousWithinAt)
      (fun t _ => (hψd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hψd t).deriv]
    have hS' := hSle t (Set.Ioo_subset_Icc_self ht)
    have hE2 := sq_nonneg (E t)
    have ht0 : 0 ≤ t := ht.1.le
    have : t * ((S t - E t ^ 2) / β) ≤ t * (Real.exp (R / β) * M / β) := by
      refine mul_le_mul_of_nonneg_left ?_ ht0
      exact div_le_div_of_nonneg_right (by linarith) hβ.le
    simp only [hC]
    linarith
  have h01 := hmono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  have hrt0 : rt 0 = r := by
    funext p
    simp [hrt]
  have hrt1 : rt 1 = rh := by
    funext p
    simp [hrt]
  simp only [hψ, hL, hZ, hE, hrt0, hrt1] at h01
  simp only [hC, hD] at h01
  have : Real.exp (R / β) / (2 * β) * M = Real.exp (R / β) * M / β / 2 := by
    field_simp
  rw [this]
  linarith

-- With `e^{R/β} ≤ 1/ε` and a mean-square error at most `ε²`, the bound is at most `ε / (2β)`.
private lemma le_of_le_exp_div {β ε R M : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (hR : R ≤ β * Real.log ε⁻¹) (hM0 : 0 ≤ M) (hM : M ≤ ε ^ 2) :
    Real.exp (R / β) / (2 * β) * M ≤ ε / (2 * β) := by
  have hexp : Real.exp (R / β) ≤ ε⁻¹ := by
    rw [← Real.exp_log (inv_pos.2 hε)]
    refine Real.exp_le_exp.2 ((div_le_iff₀ hβ).2 ?_)
    linarith [mul_comm β (Real.log ε⁻¹)]
  calc Real.exp (R / β) / (2 * β) * M ≤ ε⁻¹ / (2 * β) * ε ^ 2 :=
        mul_le_mul (div_le_div_of_nonneg_right hexp (by positivity)) hM hM0 (by positivity)
    _ = ε / (2 * β) := by
        field_simp

/-! ### The loss at one prompt -/

/-- **If the true and the estimated reward take values in one interval of length $R$ on the answers
that the reference can give, the policy tuned with the estimate and the penalty $\beta > 0$ loses at
most $e^{R/\beta}/(2\beta)$ times the mean-square error of the estimate under the reference, and at
most $\varepsilon/(2\beta)$ when this error is at most $\varepsilon^2$ with $\varepsilon > 0$ and $R
\le \beta \log(1/\varepsilon)$.** Let $Y$ be a finite set of answers, with a σ-algebra in which
every singleton is measurable, let $\pi_{\mathrm{ref}}(\cdot \mid x)$ be a reference law on $Y$ for
every prompt $x$, and let $\beta > 0$. For a reward $s$ and a law $\delta$ of the answers to a
prompt $x$ let $J^s_x(\delta) = \sum_y \delta(y)\, s(x, y) - \beta\, \mathrm{KL}(\delta \,\|\,
\pi_{\mathrm{ref}}(\cdot \mid x))$, with values in $[-\infty, \infty)$, and let $\pi_s(y \mid x) =
\pi_{\mathrm{ref}}(y \mid x)\, e^{s(x, y)/\beta} / \sum_{y'} \pi_{\mathrm{ref}}(y' \mid x)\, e^{s(x,
y')/\beta}$ be the policy tuned with $s$. Fix a prompt $x$. Let $r$ and $\hat r$ be rewards with
values $r(x, y), \hat r(x, y) \in [a, a + R]$ for every answer $y$ with $\pi_{\mathrm{ref}}(y \mid
x) > 0$, where $a$ and $R$ are real numbers, and let $E = \sum_y \pi_{\mathrm{ref}}(y \mid x)\,(\hat
r(x, y) - r(x, y))^2$. Then:

1. $J^r_x(\pi_r(\cdot \mid x)) - J^r_x(\pi_{\hat r}(\cdot \mid x)) \le e^{R/\beta} E / (2\beta)$;
2. for every $\varepsilon > 0$ with $R \le \beta \log(1/\varepsilon)$ and $E \le \varepsilon^2$,
   this loss is at most $\varepsilon/(2\beta)$.

Source: derived here. How the true reward of a policy tuned against a learned reward model changes
as the policy moves away from the reference is the subject of L. Gao, J. Schulman and J. Hilton,
*Scaling Laws for Reward Model Overoptimization*, ICML 2023 (not read; unverified). -/
theorem promptObjective_sub_le_meanSquare (r rh : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ}
    (hβ : 0 < β) (x : X) {a R : ℝ}
    (hr : ∀ y, πref x y ≠ 0 → r (x, y) ∈ Set.Icc a (a + R))
    (hrh : ∀ y, πref x y ≠ 0 → rh (x, y) ∈ Set.Icc a (a + R)) :
    promptObjective r πref β x (optimalPolicy r πref β x) -
        promptObjective r πref β x (optimalPolicy rh πref β x) ≤
      ((Real.exp (R / β) / (2 * β) *
        ∑ y, (πref x y).toReal * (rh (x, y) - r (x, y)) ^ 2 : ℝ) : EReal) ∧
    ∀ ε : ℝ, 0 < ε → R ≤ β * Real.log ε⁻¹ →
      ∑ y, (πref x y).toReal * (rh (x, y) - r (x, y)) ^ 2 ≤ ε ^ 2 →
      promptObjective r πref β x (optimalPolicy r πref β x) -
        promptObjective r πref β x (optimalPolicy rh πref β x) ≤ ((ε / (2 * β) : ℝ) : EReal) := by
  have hbound := loss_le r rh πref hβ x hr hrh
  have hM0 : 0 ≤ ∑ y, (πref x y).toReal * (rh (x, y) - r (x, y)) ^ 2 :=
    sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  rw [promptObjective_sub_eq r rh πref hβ x]
  refine ⟨EReal.coe_le_coe_iff.2 hbound, fun ε hε hR hmse => EReal.coe_le_coe_iff.2 ?_⟩
  exact hbound.trans (le_of_le_exp_div hβ hε hR hM0 hmse)

/-! ### The loss averaged over prompts -/

/-- **If at every prompt of positive probability the true and the estimated reward take values in
one interval of length $R$ on the answers that the reference can give, the policy tuned with the
estimate and the penalty $\beta > 0$ loses on average over the prompts at most
$e^{R/\beta}/(2\beta)$ times the average mean-square error of the estimate under the reference, and
at most $\varepsilon/(2\beta)$ when this average error is at most $\varepsilon^2$ with
$\varepsilon > 0$ and $R \le \beta \log(1/\varepsilon)$.** Let $X$ be a finite set of prompts and
$\rho$ a law on $X$. Let $Y$ be a finite set of answers, with a σ-algebra in which every singleton
is measurable, let $\pi_{\mathrm{ref}}(\cdot \mid x)$ be a reference law on $Y$ for every prompt
$x$, and let $\beta > 0$. For a reward $s$ and a law $\delta$ of the answers to a prompt $x$ let
$J^s_x(\delta) = \sum_y \delta(y)\, s(x, y) - \beta\, \mathrm{KL}(\delta \,\|\,
\pi_{\mathrm{ref}}(\cdot \mid x))$, with values in $[-\infty, \infty)$, and let $\pi_s(y \mid x) =
\pi_{\mathrm{ref}}(y \mid x)\, e^{s(x, y)/\beta} / \sum_{y'} \pi_{\mathrm{ref}}(y' \mid x)\, e^{s(x,
y')/\beta}$ be the policy tuned with $s$. For a policy $\pi$ let $J(\pi) = \sum_x \rho(x)\,
J^r_x(\pi(\cdot \mid x))$, with $0 \cdot (-\infty) = 0$. Let $r$ and $\hat r$ be rewards and $R$ a
real number such that, for every prompt $x$ with $\rho(x) > 0$, there is a real number $a(x)$ with
$r(x, y), \hat r(x, y) \in [a(x), a(x) + R]$ for every answer $y$ with $\pi_{\mathrm{ref}}(y \mid
x) > 0$. Let $E = \sum_x \rho(x) \sum_y \pi_{\mathrm{ref}}(y \mid x)\,(\hat r(x, y) - r(x, y))^2$.
Then:

1. $J(\pi_r) - J(\pi_{\hat r}) \le e^{R/\beta} E / (2\beta)$;
2. for every $\varepsilon > 0$ with $R \le \beta \log(1/\varepsilon)$ and $E \le \varepsilon^2$,
   this loss is at most $\varepsilon/(2\beta)$.

Source: derived here. -/
theorem objective_sub_le_meanSquare [Fintype X] (ρ : PMF X) (r rh : X × Y → ℝ)
    (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β) {a : X → ℝ} {R : ℝ}
    (hr : ∀ x, ρ x ≠ 0 → ∀ y, πref x y ≠ 0 → r (x, y) ∈ Set.Icc (a x) (a x + R))
    (hrh : ∀ x, ρ x ≠ 0 → ∀ y, πref x y ≠ 0 → rh (x, y) ∈ Set.Icc (a x) (a x + R)) :
    objective ρ r πref β (optimalPolicy r πref β) -
        objective ρ r πref β (optimalPolicy rh πref β) ≤
      ((Real.exp (R / β) / (2 * β) * ∑ x, (ρ x).toReal *
        ∑ y, (πref x y).toReal * (rh (x, y) - r (x, y)) ^ 2 : ℝ) : EReal) ∧
    ∀ ε : ℝ, 0 < ε → R ≤ β * Real.log ε⁻¹ →
      ∑ x, (ρ x).toReal * ∑ y, (πref x y).toReal * (rh (x, y) - r (x, y)) ^ 2 ≤ ε ^ 2 →
      objective ρ r πref β (optimalPolicy r πref β) -
        objective ρ r πref β (optimalPolicy rh πref β) ≤ ((ε / (2 * β) : ℝ) : EReal) := by
  have hobj : ∀ r' : X × Y → ℝ, objective ρ r πref β (optimalPolicy r' πref β) =
      ((∑ x, (ρ x).toReal * (∑ y, (optimalPolicy r' πref β x y).toReal * (r (x, y) - r' (x, y)) +
        β * Real.log (partitionFunction r' πref β x)) : ℝ) : EReal) := fun r' => by
    rw [objective, EReal.coe_finsetSum]
    refine sum_congr rfl fun x _ => ?_
    rw [promptObjective_optimalPolicy_eq r r' πref hβ x, ← EReal.coe_mul]
  set L : X → ℝ := fun x => β * Real.log (partitionFunction r πref β x) -
    β * Real.log (partitionFunction rh πref β x) +
    ∑ y, (optimalPolicy rh πref β x y).toReal * (rh (x, y) - r (x, y)) with hL
  set M : X → ℝ := fun x => ∑ y, (πref x y).toReal * (rh (x, y) - r (x, y)) ^ 2 with hM
  have heq : objective ρ r πref β (optimalPolicy r πref β) -
      objective ρ r πref β (optimalPolicy rh πref β) = ((∑ x, (ρ x).toReal * L x : ℝ) : EReal) := by
    rw [hobj r, hobj rh, ← EReal.coe_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    simp only [hL, sub_self, mul_zero, sum_const_zero, zero_add, mul_sub, sum_sub_distrib]
    ring
  have hbound : ∑ x, (ρ x).toReal * L x ≤ Real.exp (R / β) / (2 * β) * ∑ x, (ρ x).toReal * M x := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rcases eq_or_ne (ρ x) 0 with h0 | h0
    · simp [h0]
    · have h := loss_le r rh πref hβ x (hr x h0) (hrh x h0)
      calc (ρ x).toReal * L x ≤ (ρ x).toReal * (Real.exp (R / β) / (2 * β) * M x) :=
            mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg
        _ = Real.exp (R / β) / (2 * β) * ((ρ x).toReal * M x) := by ring
  have hM0 : 0 ≤ ∑ x, (ρ x).toReal * M x := sum_nonneg fun x _ => mul_nonneg
    ENNReal.toReal_nonneg (sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  rw [heq]
  refine ⟨EReal.coe_le_coe_iff.2 hbound, fun ε hε hR hmse => EReal.coe_le_coe_iff.2 ?_⟩
  exact hbound.trans (le_of_le_exp_div hβ hε hR hM0 hmse)

/-! ### A rare answer that the estimate overrates -/

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- **Reward of the rare answer.** For every prompt $x$, the reward is $1$ on the answer
$\mathsf{true}$ and $0$ on the answer $\mathsf{false}$.

Source: introduced here. -/
def rareReward : X × Bool → ℝ := fun p => if p.2 then 1 else 0

/-- **If the reference gives the first of two answers probability $m = e^{-1/\beta}$, the true
reward is $0$ and the estimate is $1$ on the first answer and $0$ on the second, then the
mean-square error is $m$, the tuned policy gives the first answer probability $1/(2 - m)$, and the
loss is $1/(2 - m) - \beta \log(2 - m)$, at least $(1/2 - \beta \log 2)\, e^{1/\beta}$ times the
mean-square error.** Let $\beta > 0$, let the answers be $\mathsf{true}$ and $\mathsf{false}$, and
let $\pi_{\mathrm{ref}}(\cdot \mid x)$ be a reference law on them for every prompt $x$. For a reward
$s$ and a law $\delta$ of the answers to a prompt $x$ let $J^s_x(\delta) = \sum_y \delta(y)\, s(x,
y) - \beta\, \mathrm{KL}(\delta \,\|\, \pi_{\mathrm{ref}}(\cdot \mid x))$, with values in $[-\infty,
\infty)$, and let $\pi_s(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)\, e^{s(x, y)/\beta} / \sum_{y'}
\pi_{\mathrm{ref}}(y' \mid x)\, e^{s(x, y')/\beta}$ be the policy tuned with $s$. Fix a prompt $x$
with $\pi_{\mathrm{ref}}(\mathsf{true} \mid x) = m = e^{-1/\beta}$. Let $r = 0$, and let $\hat r$ be
$1$ on the answer $\mathsf{true}$ and $0$ on the answer $\mathsf{false}$, for every prompt. Let $E =
\sum_y \pi_{\mathrm{ref}}(y \mid x)\,(\hat r(x, y) - r(x, y))^2$. Then:

1. $E = m$;
2. $\pi_{\hat r}(\mathsf{true} \mid x) = 1/(2 - m)$;
3. $J^r_x(\pi_r(\cdot \mid x)) - J^r_x(\pi_{\hat r}(\cdot \mid x)) = 1/(2 - m) - \beta \log(2 - m)$;
4. $(1/2 - \beta \log 2)\, e^{1/\beta}\, E \le 1/(2 - m) - \beta \log(2 - m)$.

Source: derived here. -/
theorem promptObjective_sub_rare (πref : X → PMF Bool) {β : ℝ} (hβ : 0 < β) (x : X)
    (hμ : πref x true = ENNReal.ofReal (Real.exp (-1 / β))) :
    ∑ y, (πref x y).toReal * (rareReward (x, y) - 0) ^ 2 = Real.exp (-1 / β) ∧
      (optimalPolicy rareReward πref β x true).toReal = 1 / (2 - Real.exp (-1 / β)) ∧
      promptObjective (fun _ => 0) πref β x (optimalPolicy (fun _ => 0) πref β x) -
          promptObjective (fun _ => 0) πref β x (optimalPolicy rareReward πref β x) =
        ((1 / (2 - Real.exp (-1 / β)) - β * Real.log (2 - Real.exp (-1 / β)) : ℝ) : EReal) ∧
      (1 / 2 - β * Real.log 2) * Real.exp (1 / β) *
          ∑ y, (πref x y).toReal * (rareReward (x, y) - 0) ^ 2 ≤
        1 / (2 - Real.exp (-1 / β)) - β * Real.log (2 - Real.exp (-1 / β)) := by
  set m := Real.exp (-1 / β) with hm
  have hm0 : 0 < m := Real.exp_pos _
  have hm1 : m ≤ 1 := Real.exp_le_one_iff.2 (by
    rw [neg_div]
    exact neg_nonpos.2 (div_nonneg zero_le_one hβ.le))
  have hmexp : m * Real.exp (1 / β) = 1 := by
    rw [hm, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  have htrue : (πref x true).toReal = m := by
    rw [hμ, ENNReal.toReal_ofReal hm0.le]
  have hfalse : (πref x false).toReal = 1 - m := by
    have h := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one (πref x)
    rw [Fintype.sum_bool, htrue] at h
    linarith
  have hmse : ∑ y, (πref x y).toReal * (rareReward (x, y) - 0) ^ 2 = m := by
    simp [rareReward, htrue]
  have hZ0 : partitionFunction (fun _ => (0 : ℝ)) πref β x = 1 := by
    simp only [partitionFunction, zero_div, Real.exp_zero, mul_one]
    exact MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one (πref x)
  have hZ : partitionFunction rareReward πref β x = 2 - m := by
    simp only [partitionFunction, Fintype.sum_bool, rareReward, htrue, hfalse, ite_true,
      Bool.false_eq_true, ite_false, zero_div, Real.exp_zero, mul_one, hmexp]
    ring
  have hpi : (optimalPolicy rareReward πref β x true).toReal = 1 / (2 - m) := by
    rw [optimalPolicy_toReal, hZ, htrue]
    simp only [rareReward, ite_true, hmexp]
  have h2m : 0 < 2 - m := by linarith
  refine ⟨hmse, hpi, ?_, ?_⟩
  · rw [promptObjective_sub_eq _ _ πref hβ x, hZ0, hZ, Real.log_one, mul_zero, zero_sub]
    congr 1
    simp only [Fintype.sum_bool, hpi, rareReward, ite_true, Bool.false_eq_true, ite_false]
    ring
  · rw [hmse, mul_assoc, mul_comm (Real.exp (1 / β)), hmexp, mul_one]
    have h1 : 1 / 2 ≤ 1 / (2 - m) := one_div_le_one_div_of_le h2m (by linarith)
    have h2 : Real.log (2 - m) ≤ Real.log 2 := Real.log_le_log h2m (by linarith)
    nlinarith

end Cslib.MachineLearning.RewardMeanSquareError
