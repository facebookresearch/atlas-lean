/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import MathlibExt.Probability.BranchingProcess.InhomogeneousTransitionMoments
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Polynomial

/-!
# Multi-sigmoidal logistic growth

For a real number $\eta$ and a real polynomial $Q$ with derivative $P = Q'$, the multi-sigmoidal
logistic equation is $l'(t) = h(t)\, l(t)$ with per-capita rate
$h(t) = P(t)\, e^{-Q(t)} / (\eta + e^{-Q(t)})$. In the growth model $\eta > 0$ and
$Q(t) = \sum_{i=1}^{p} \beta_i t^i$ with $\beta_p > 0$.

* `rate` and `curve`: the rate $h$ and the closed form
  $l(t) = l_0\, (\eta + e^{-Q(t_0)}) / (\eta + e^{-Q(t)})$.
* `hasDerivAt_curve`, `curve_self` and `eq_curve_of_hasDerivAt`: for $\eta \ge 0$ the closed form
  solves $l' = h\, l$ with $l(t_0) = l_0$, and it is the only solution on $[t_0, \infty)$.
* `tendsto_curve_atTop`: for $\eta > 0$ and $Q$ of positive degree with positive leading
  coefficient, $l(t) \to l_0\, (\eta + e^{-Q(t_0)}) / \eta$ as $t \to \infty$.
* `hasDerivAt_curve_linear`: for $\eta > 0$ and $Q(t) = \beta t$ the closed form solves the
  logistic equation.
* `mean_eq_curve_iff_ae` and `mean_eq_curve_iff_of_continuousOn`: for $\eta \ge 0$ and a birth
  rate that is nonnegative on $[0, \infty)$, the mean of the linear birth–death process with
  time-varying rates, started from $n_0 \ge 1$ individuals, equals the closed form with
  $l_0 = n_0$ and $t_0 = 0$ at every $t \ge 0$ exactly when the net growth rate equals $h$:
  almost everywhere on $[0, \infty)$ for locally integrable rates, and everywhere there for
  continuous rates.
-/

public section

open Real Set Filter Topology MeasureTheory Polynomial
open MathlibExt.Probability.InhomogeneousLinearBirthDeath

namespace Domains.Biology.PopulationDynamics.MultiSigmoidalLogistic

/-- **Multi-sigmoidal per-capita growth rate.** For a real number $\eta$, a real polynomial $Q$
with derivative $P = Q'$ and a real time $t$, the rate is

$$h(t) = \frac{P(t)\, e^{-Q(t)}}{\eta + e^{-Q(t)}}.$$

In the multi-sigmoidal logistic model $\eta > 0$ and $Q(t) = \sum_{i=1}^{p} \beta_i t^i$ with
$\beta_p > 0$, so the denominator is positive. The quotient is read as $0$ wherever
$\eta + e^{-Q(t)} = 0$, which can happen only for $\eta < 0$.

The Lean form, with $Q$ any real polynomial and $\eta$ any real number, is introduced here.

Source: as defined on the repository page [Multi-sigmoidal logistic growth curve and its birth–death representation](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/multi-sigmoidal-logistic-growth/multi-sigmoidal-logistic-growth-curve-and-its-birth-death-representation.md),
which credits [Antonio Di Crescenzo, Paola Paraggio, Patricia Román-Román and Francisco
Torres-Ruiz, *Applications of the multi-sigmoidal deterministic and stochastic logistic models
for plant dynamics* (arXiv:2401.15727, multi-sigmoidal logistic equation, birth–death process
with linear rates and the proposition characterizing its mean)][dicrescenzo2021applications]
(not read; unverified). -/
noncomputable def rate (η : ℝ) (Q : ℝ[X]) (t : ℝ) : ℝ :=
  Q.derivative.eval t * exp (-Q.eval t) / (η + exp (-Q.eval t))

/-- **Multi-sigmoidal logistic curve.** For real numbers $\eta$, $l_0$, $t_0$ and $t$ and a real
polynomial $Q$, the curve is

$$l(t) = l_0\, \frac{\eta + e^{-Q(t_0)}}{\eta + e^{-Q(t)}}.$$

In the multi-sigmoidal logistic model $\eta > 0$, $l_0 > 0$ is the size at the initial time
$t_0$, and $Q(t) = \sum_{i=1}^{p} \beta_i t^i$ with $\beta_p > 0$. The quotient is read as $0$
wherever $\eta + e^{-Q(t)} = 0$, which can happen only for $\eta < 0$.

The Lean form, with $Q$ any real polynomial and $\eta$ any real number, is introduced here.

Source: as defined on the repository page [Multi-sigmoidal logistic growth curve and its birth–death representation](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/multi-sigmoidal-logistic-growth/multi-sigmoidal-logistic-growth-curve-and-its-birth-death-representation.md),
which credits [Antonio Di Crescenzo, Paola Paraggio, Patricia Román-Román and Francisco
Torres-Ruiz, *Applications of the multi-sigmoidal deterministic and stochastic logistic models
for plant dynamics* (arXiv:2401.15727, multi-sigmoidal logistic equation, birth–death process
with linear rates and the proposition characterizing its mean)][dicrescenzo2021applications]
(not read; unverified). -/
noncomputable def curve (η : ℝ) (Q : ℝ[X]) (l₀ t₀ t : ℝ) : ℝ :=
  l₀ * (η + exp (-Q.eval t₀)) / (η + exp (-Q.eval t))

variable {η : ℝ} {Q : ℝ[X]}

theorem rate_def (η : ℝ) (Q : ℝ[X]) (t : ℝ) :
    rate η Q t = Q.derivative.eval t * exp (-Q.eval t) / (η + exp (-Q.eval t)) := by
  rw [rate]

theorem curve_def (η : ℝ) (Q : ℝ[X]) (l₀ t₀ t : ℝ) :
    curve η Q l₀ t₀ t = l₀ * (η + exp (-Q.eval t₀)) / (η + exp (-Q.eval t)) := by
  rw [curve]

private lemma hasDerivAt_denom (η : ℝ) (Q : ℝ[X]) (t : ℝ) :
    HasDerivAt (fun u ↦ η + exp (-Q.eval u)) (-(Q.derivative.eval t) * exp (-Q.eval t)) t := by
  have h := ((Q.hasDerivAt t).neg.exp).const_add η
  convert h using 1
  simp only [Pi.neg_apply]
  ring

theorem continuous_rate (hη : 0 ≤ η) : Continuous (rate η Q) := by
  have hg : Continuous fun t ↦ exp (-Q.eval t) := continuous_exp.comp Q.continuous.neg
  exact (Q.derivative.continuous.mul hg).div (continuous_const.add hg)
    fun t ↦ (add_pos_of_nonneg_of_pos hη (exp_pos _)).ne'

@[simp]
theorem curve_self (hη : 0 ≤ η) (l₀ t₀ : ℝ) : curve η Q l₀ t₀ t₀ = l₀ := by
  rw [curve_def, mul_div_assoc, div_self (add_pos_of_nonneg_of_pos hη (exp_pos _)).ne', mul_one]

/-- **The closed form solves the multi-sigmoidal logistic equation.** Let $\eta \ge 0$, $l_0$,
$t_0$ and $t$ be real numbers, $Q$ a real polynomial with derivative $P = Q'$, and

$$h(u) = \frac{P(u)\, e^{-Q(u)}}{\eta + e^{-Q(u)}}, \qquad
l(u) = l_0\, \frac{\eta + e^{-Q(t_0)}}{\eta + e^{-Q(u)}}.$$

Then $l$ is differentiable at $t$ with $l'(t) = h(t)\, l(t)$.

Source: Derived here from the repository page [Multi-sigmoidal logistic growth curve and its birth–death representation](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/multi-sigmoidal-logistic-growth/multi-sigmoidal-logistic-growth-curve-and-its-birth-death-representation.md),
which credits [Antonio Di Crescenzo, Paola Paraggio, Patricia Román-Román and Francisco
Torres-Ruiz, *Applications of the multi-sigmoidal deterministic and stochastic logistic models
for plant dynamics* (arXiv:2401.15727, multi-sigmoidal logistic equation, birth–death process
with linear rates and the proposition characterizing its mean)][dicrescenzo2021applications]
(not read; unverified). -/
theorem hasDerivAt_curve (hη : 0 ≤ η) (l₀ t₀ t : ℝ) :
    HasDerivAt (curve η Q l₀ t₀) (rate η Q t * curve η Q l₀ t₀ t) t := by
  have hne := (add_pos_of_nonneg_of_pos hη (exp_pos (-Q.eval t))).ne'
  have h := (hasDerivAt_const t (l₀ * (η + exp (-Q.eval t₀)))).div (hasDerivAt_denom η Q t) hne
  convert h using 1
  · funext u
    rw [curve_def]
    rfl
  · rw [rate_def, curve_def]
    field_simp
    ring

/-- **Uniqueness of the multi-sigmoidal logistic solution.** Let $\eta \ge 0$, $l_0$ and $t_0$ be
real numbers, $Q$ a real polynomial with derivative $P = Q'$, and
$h(u) = P(u)\, e^{-Q(u)} / (\eta + e^{-Q(u)})$. If a function $l : \mathbb{R} \to \mathbb{R}$
satisfies $l(t_0) = l_0$ and is differentiable at every $u \ge t_0$ with $l'(u) = h(u)\, l(u)$, then

$$l(t) = l_0\, \frac{\eta + e^{-Q(t_0)}}{\eta + e^{-Q(t)}} \qquad \text{for every } t \ge t_0.$$

Source: Derived here from the repository page [Multi-sigmoidal logistic growth curve and its birth–death representation](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/multi-sigmoidal-logistic-growth/multi-sigmoidal-logistic-growth-curve-and-its-birth-death-representation.md),
which credits [Antonio Di Crescenzo, Paola Paraggio, Patricia Román-Román and Francisco
Torres-Ruiz, *Applications of the multi-sigmoidal deterministic and stochastic logistic models
for plant dynamics* (arXiv:2401.15727, multi-sigmoidal logistic equation, birth–death process
with linear rates and the proposition characterizing its mean)][dicrescenzo2021applications]
(not read; unverified). -/
theorem eq_curve_of_hasDerivAt (hη : 0 ≤ η) {l : ℝ → ℝ} {l₀ t₀ : ℝ} (h₀ : l t₀ = l₀)
    (hl : ∀ u, t₀ ≤ u → HasDerivAt l (rate η Q u * l u) u) {t : ℝ} (ht : t₀ ≤ t) :
    l t = curve η Q l₀ t₀ t := by
  -- The product of `l` with the denominator of `h` is constant on `[t₀, ∞)`.
  have hf (u : ℝ) (hu : t₀ ≤ u) :
      HasDerivAt (fun v ↦ l v * (η + exp (-Q.eval v))) 0 u := by
    have hne := (add_pos_of_nonneg_of_pos hη (exp_pos (-Q.eval u))).ne'
    convert (hl u hu).mul (hasDerivAt_denom η Q u) using 1
    rw [rate_def]
    field_simp
    ring
  have hconst := constant_of_has_deriv_right_zero
    (f := fun v ↦ l v * (η + exp (-Q.eval v)))
    (fun x hx ↦ (hf x hx.1).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x hx.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [h₀] at hconst
  rw [curve_def, eq_div_iff (add_pos_of_nonneg_of_pos hη (exp_pos _)).ne', hconst]

/-- **Limit of the multi-sigmoidal logistic curve.** Let $\eta > 0$, $l_0$ and $t_0$ be real
numbers and $Q$ a real polynomial of positive degree with positive leading coefficient (for
example $Q(t) = \sum_{i=1}^{p} \beta_i t^i$ with $p \ge 1$ and $\beta_p > 0$). Then

$$\lim_{t \to \infty} l_0\, \frac{\eta + e^{-Q(t_0)}}{\eta + e^{-Q(t)}}
  = l_0\, \frac{\eta + e^{-Q(t_0)}}{\eta}.$$

Source: Derived here from the repository page [Multi-sigmoidal logistic growth curve and its birth–death representation](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/multi-sigmoidal-logistic-growth/multi-sigmoidal-logistic-growth-curve-and-its-birth-death-representation.md),
which credits [Antonio Di Crescenzo, Paola Paraggio, Patricia Román-Román and Francisco
Torres-Ruiz, *Applications of the multi-sigmoidal deterministic and stochastic logistic models
for plant dynamics* (arXiv:2401.15727, multi-sigmoidal logistic equation, birth–death process
with linear rates and the proposition characterizing its mean)][dicrescenzo2021applications]
(not read; unverified). -/
theorem tendsto_curve_atTop (hη : 0 < η) (hQ : 0 < Q.degree) (hQ' : 0 < Q.leadingCoeff)
    (l₀ t₀ : ℝ) :
    Tendsto (curve η Q l₀ t₀) atTop (𝓝 (l₀ * (η + exp (-Q.eval t₀)) / η)) := by
  have he : Tendsto (fun t ↦ exp (-Q.eval t)) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (Q.tendsto_atTop_of_leadingCoeff_nonneg hQ hQ'.le)
  have hg : Tendsto (fun t ↦ η + exp (-Q.eval t)) atTop (𝓝 η) := by
    simpa using tendsto_const_nhds.add he
  exact tendsto_const_nhds.div hg hη.ne'

/-- **For $Q(t) = \beta t$ the curve is logistic.** Let $\eta > 0$, $\beta$, $l_0$, $t_0$ and $t$
be real numbers, $l(u) = l_0\, (\eta + e^{-\beta t_0}) / (\eta + e^{-\beta u})$ and
$K = l_0\, (\eta + e^{-\beta t_0}) / \eta$. Then $l$ is differentiable at $t$ with

$$l'(t) = \beta\, l(t) \Bigl(1 - \frac{l(t)}{K}\Bigr).$$

If $l_0 = 0$, both sides are $0$, and $l(t)/K$ is read as $0$.

Source: Derived here from the repository page [Multi-sigmoidal logistic growth curve and its birth–death representation](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/multi-sigmoidal-logistic-growth/multi-sigmoidal-logistic-growth-curve-and-its-birth-death-representation.md),
which credits [Antonio Di Crescenzo, Paola Paraggio, Patricia Román-Román and Francisco
Torres-Ruiz, *Applications of the multi-sigmoidal deterministic and stochastic logistic models
for plant dynamics* (arXiv:2401.15727, multi-sigmoidal logistic equation, birth–death process
with linear rates and the proposition characterizing its mean)][dicrescenzo2021applications]
(not read; unverified). -/
theorem hasDerivAt_curve_linear (hη : 0 < η) (β l₀ t₀ t : ℝ) :
    HasDerivAt (curve η (C β * X) l₀ t₀)
      (β * curve η (C β * X) l₀ t₀ t *
        (1 - curve η (C β * X) l₀ t₀ t / (l₀ * (η + exp (-(β * t₀))) / η))) t := by
  convert hasDerivAt_curve (Q := C β * X) hη.le l₀ t₀ t using 1
  have h₀ := (add_pos_of_nonneg_of_pos hη.le (exp_pos (-(C β * X).eval t₀))).ne'
  have h₁ := (add_pos_of_nonneg_of_pos hη.le (exp_pos (-(C β * X).eval t))).ne'
  simp only [eval_mul, eval_C, eval_X] at h₀ h₁
  simp only [rate_def, curve_def, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add,
    mul_one, eval_mul, eval_C, eval_X]
  rcases eq_or_ne l₀ 0 with rfl | hl
  · simp
  · field_simp
    ring

private lemma integral_rate (hη : 0 ≤ η) (a b : ℝ) :
    ∫ u in a..b, rate η Q u = log (η + exp (-Q.eval a)) - log (η + exp (-Q.eval b)) := by
  have hd (x : ℝ) (_ : x ∈ uIcc a b) :
      HasDerivAt (fun u ↦ -log (η + exp (-Q.eval u))) (rate η Q x) x := by
    convert ((hasDerivAt_denom η Q x).log (add_pos_of_nonneg_of_pos hη (exp_pos _)).ne').neg using 1
    rw [rate_def]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_rate hη).intervalIntegrable a b)]
  ring

private lemma curve_eq_mul_exp (hη : 0 ≤ η) (l₀ t₀ t : ℝ) :
    curve η Q l₀ t₀ t = l₀ * exp (∫ u in t₀..t, rate η Q u) := by
  rw [integral_rate hη, exp_sub, exp_log (add_pos_of_nonneg_of_pos hη (exp_pos _)),
    exp_log (add_pos_of_nonneg_of_pos hη (exp_pos _)), curve_def,
    mul_div_assoc]

/-- **Mean of the linear birth–death process and the multi-sigmoidal logistic curve.** Let
$\eta \ge 0$ be a real number, $Q$ a real polynomial with derivative $P = Q'$, and
$h(u) = P(u)\, e^{-Q(u)} / (\eta + e^{-Q(u)})$. Let $\lambda, \mu : \mathbb{R} \to \mathbb{R}$ be
integrable on every interval $[0, t]$ with $t \ge 0$, with $\lambda(u) \ge 0$ for $u \ge 0$, and let
$n_0 \ge 1$ be a natural number. For $t \ge 0$ let $p_t(n)$ be the probability of $n$ individuals
at time $t$ in the linear birth–death process in which every individual alive at time $u$ gives
birth at rate $\lambda(u)$ and dies at rate $\mu(u)$, independently of the others, started from
$n_0$ individuals at time $0$ (the $n_0$-fold convolution of Kendall's law for one individual),
and let $E(t) = \sum_{n \ge 0} n\, p_t(n)$ be its mean. Then

$$E(t) = n_0\, \frac{\eta + e^{-Q(0)}}{\eta + e^{-Q(t)}} \quad \text{for every } t \ge 0
\qquad \Longleftrightarrow \qquad \lambda(u) - \mu(u) = h(u) \quad
\text{for almost every } u \ge 0.$$

Nonnegative death rates give the probabilistic interpretation. Changing $\lambda - \mu$ on a null
set changes neither side.

The almost-everywhere form of the condition is introduced here: for rates that are only locally
integrable, the mean determines $\lambda - \mu$ on $[0, \infty)$ only up to a null set; for
continuous rates the condition becomes equality at every $u \ge 0$.

Source: Derived here from the repository page [Multi-sigmoidal logistic growth curve and its birth–death representation](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/multi-sigmoidal-logistic-growth/multi-sigmoidal-logistic-growth-curve-and-its-birth-death-representation.md),
which credits [Antonio Di Crescenzo, Paola Paraggio, Patricia Román-Román and Francisco
Torres-Ruiz, *Applications of the multi-sigmoidal deterministic and stochastic logistic models
for plant dynamics* (arXiv:2401.15727, multi-sigmoidal logistic equation, birth–death process
with linear rates and the proposition characterizing its mean)][dicrescenzo2021applications]
(not read; unverified). -/
theorem mean_eq_curve_iff_ae (hη : 0 ≤ η) {birth death : ℝ → ℝ} {n₀ : ℕ} (hn₀ : n₀ ≠ 0)
    (hbirth : ∀ t, 0 ≤ t → IntervalIntegrable birth volume 0 t)
    (hdeath : ∀ t, 0 ≤ t → IntervalIntegrable death volume 0 t)
    (hpos : ∀ u, 0 ≤ u → 0 ≤ birth u) :
    (∀ t, 0 ≤ t → ∑' n : ℕ, n * transitionProb birth death 0 t n₀ n = curve η Q n₀ 0 t) ↔
      (fun u ↦ birth u - death u) =ᵐ[volume.restrict (Ici 0)] rate η Q := by
  have hn : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀
  have key (t : ℝ) (ht : 0 ≤ t) :
      (∑' n : ℕ, n * transitionProb birth death 0 t n₀ n = curve η Q n₀ 0 t) ↔
        (∫ u in 0..t, birth u - death u) = ∫ u in 0..t, rate η Q u := by
    rw [(hasSum_transitionProb_mean (hbirth t ht) (hdeath t ht) (birthIntegral_nonneg hpos ht)
      n₀).tsum_eq, rho, div_eq_mul_inv, ← exp_neg, ← intervalIntegral.integral_neg,
      curve_eq_mul_exp hη, mul_right_inj' hn, exp_eq_exp]
    simp only [neg_sub]
  constructor
  · intro h
    -- Lebesgue differentiation on each `[0, k]` and the derivative of `∫₀ h`.
    have hdiff (k : ℕ) := ((hbirth k (Nat.cast_nonneg k)).sub
      (hdeath k (Nat.cast_nonneg k))).ae_hasDerivAt_integral
    refine (ae_restrict_iff' measurableSet_Ici).mpr ?_
    filter_upwards [ae_all_iff.mpr hdiff, volume.ae_ne (0 : ℝ)] with x hx hx0 hxI
    have hxpos : 0 < x := lt_of_le_of_ne hxI (Ne.symm hx0)
    obtain ⟨k, hk⟩ := exists_nat_gt x
    have hF := hx k (by rw [uIcc_of_le (Nat.cast_nonneg k)]; exact ⟨hxI, hk.le⟩) 0 left_mem_uIcc
    have hG : HasDerivAt (fun u ↦ ∫ v in (0 : ℝ)..u, rate η Q v) (rate η Q x) x :=
      intervalIntegral.integral_hasDerivAt_right ((continuous_rate hη).intervalIntegrable 0 x)
        ((continuous_rate hη).stronglyMeasurableAtFilter _ _) (continuous_rate hη).continuousAt
    refine hF.unique (hG.congr_of_eventuallyEq ?_)
    filter_upwards [Ici_mem_nhds hxpos] with u hu using (key u hu).mp (h u hu)
  · intro h t ht
    refine (key t ht).mpr (intervalIntegral.integral_congr_ae ?_)
    filter_upwards [ae_imp_of_ae_restrict h] with u hu hut
    exact hu (le_of_lt (uIoc_of_le ht ▸ hut).1)

/-- **Mean of the linear birth–death process and the multi-sigmoidal logistic curve, continuous
rates.** Let $\eta \ge 0$ be a real number, $Q$ a real polynomial with derivative $P = Q'$, and
$h(u) = P(u)\, e^{-Q(u)} / (\eta + e^{-Q(u)})$. Let $\lambda, \mu : \mathbb{R} \to \mathbb{R}$ be
continuous on $[0, \infty)$, with $\lambda(u) \ge 0$ for $u \ge 0$, and let $n_0 \ge 1$ be a natural
number. For $t \ge 0$ let $E(t) = \sum_{n \ge 0} n\, p_t(n)$ be the mean at time $t$ of the linear
birth–death process in which every individual alive at time $u$ gives birth at rate $\lambda(u)$
and dies at rate $\mu(u)$, independently of the others, started from $n_0$ individuals at time
$0$, where $p_t(n)$ is the probability of $n$ individuals at time $t$ (the $n_0$-fold convolution
of Kendall's law for one individual). Then

$$E(t) = n_0\, \frac{\eta + e^{-Q(0)}}{\eta + e^{-Q(t)}} \quad \text{for every } t \ge 0
\qquad \Longleftrightarrow \qquad \lambda(u) - \mu(u) = h(u) \quad \text{for every } u \ge 0.$$

Nonnegative death rates give the probabilistic interpretation.

Source: Derived here from the repository page [Multi-sigmoidal logistic growth curve and its birth–death representation](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/multi-sigmoidal-logistic-growth/multi-sigmoidal-logistic-growth-curve-and-its-birth-death-representation.md),
which credits [Antonio Di Crescenzo, Paola Paraggio, Patricia Román-Román and Francisco
Torres-Ruiz, *Applications of the multi-sigmoidal deterministic and stochastic logistic models
for plant dynamics* (arXiv:2401.15727, multi-sigmoidal logistic equation, birth–death process
with linear rates and the proposition characterizing its mean)][dicrescenzo2021applications]
(not read; unverified). -/
theorem mean_eq_curve_iff_of_continuousOn (hη : 0 ≤ η) {birth death : ℝ → ℝ} {n₀ : ℕ}
    (hn₀ : n₀ ≠ 0) (hb : ContinuousOn birth (Ici 0)) (hd : ContinuousOn death (Ici 0))
    (hpos : ∀ u, 0 ≤ u → 0 ≤ birth u) :
    (∀ t, 0 ≤ t → ∑' n : ℕ, n * transitionProb birth death 0 t n₀ n = curve η Q n₀ 0 t) ↔
      EqOn (fun u ↦ birth u - death u) (rate η Q) (Ici 0) := by
  rw [mean_eq_curve_iff_ae hη hn₀
    (fun _ ht ↦ (hb.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
    (fun _ ht ↦ (hd.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht) hpos]
  refine ⟨fun h ↦ Measure.eqOn_of_ae_eq h (hb.sub hd) (continuous_rate hη).continuousOn ?_,
    fun h ↦ (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun x hx ↦ h hx)⟩
  simp

end Domains.Biology.PopulationDynamics.MultiSigmoidalLogistic
