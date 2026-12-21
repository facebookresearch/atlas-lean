/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
public import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.Probability.FiniteProbability

/-!
# Sensitivity of the optimal policy of KL-regularized reward maximization

Let $Y$ be a finite set of responses to a prompt $x$, $\pi_{\mathrm{ref}}$ a reference distribution
on $Y$, $r$ a reward and $\beta > 0$. The optimal policy of KL-regularized reward maximization is
the tilt $\pi_\beta(y) = \pi_{\mathrm{ref}}(y)\, e^{r(y)/\beta} / Z(\beta)$, with partition function
$Z(\beta) = \sum_y \pi_{\mathrm{ref}}(y)\, e^{r(y)/\beta}$, and its optimal value is
$V = \beta \log Z$.

The optimal value moves with the reward at rate $\pi_\beta$: the derivative of
$\beta \log Z$ in the direction of a change $g$ of the reward is the expectation of $g$ under
$\pi_\beta$. As the temperature $\beta$ grows, the tilt moves back towards $\pi_{\mathrm{ref}}$: the
expected reward $m(\beta) = \mathbb{E}_{\pi_\beta}[r]$ and the divergence
$k(\beta) = \mathrm{KL}(\pi_\beta \,\|\, \pi_{\mathrm{ref}})$ have derivatives
$-\mathrm{Var}_{\pi_\beta}(r) / \beta^2$ and $-\mathrm{Var}_{\pi_\beta}(r) / \beta^3$, so both
decrease, strictly unless the reward is constant on the support of $\pi_{\mathrm{ref}}$.

## Main statements

* The derivatives of the expected reward and of the divergence with respect to the temperature.
* Both are nonincreasing in the temperature, and strictly decreasing unless the reward is constant
  on the support of the reference distribution.

The derivative of $\beta \log Z$ with respect to the reward, for every $\beta \ne 0$, is proved as
well, as a corollary of the derivative of the log-sum-exp function; for $\beta > 0$ it is the
derivative of the optimal value.

## Conventions

The reference distribution may vanish on some responses; the tilt vanishes on the same responses.
The divergence is that of the laws of the two distributions, taken as a real number, which it is,
since the tilt charges only responses that the reference distribution charges.
-/

@[expose] public section

namespace Cslib.MachineLearning.KLRegularizedReward

open MeasureTheory InformationTheory Finset

variable {X Y : Type*} [Fintype Y]

/-! ### The derivative of the scaled log-partition function with respect to the reward -/

-- The values of the tilt, times the partition function.
theorem optimalPolicy_toReal_mul_partitionFunction (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ)
    (x : X) (y : Y) :
    (optimalPolicy r πref β x y).toReal * partitionFunction r πref β x =
      (πref x y).toReal * Real.exp (r (x, y) / β) := by
  rw [optimalPolicy_toReal, div_mul_cancel₀ _ (partitionFunction_pos r πref β x).ne']

-- For every β ≠ 0, the scaled log-partition function g ↦ β log Σ_y π_ref(y | x) e^{g(y)/β} has
-- derivative g ↦ Σ_y π_β(y | x) g(y) at r(x, ·); for β > 0 this is the derivative of the optimal
-- value. It follows from `Real.hasFDerivAt_logSumExp` on the support of the reference policy, so
-- it gets no page of its own.
theorem hasFDerivAt_mul_log_partitionFunction (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ}
    (hβ : β ≠ 0) (x : X) :
    HasFDerivAt (fun g : Y → ℝ => β * Real.log (partitionFunction (fun p => g p.2) πref β x))
      (∑ y, (optimalPolicy r πref β x y).toReal •
        (ContinuousLinearMap.proj y : (Y → ℝ) →L[ℝ] ℝ))
      (fun y => r (x, y)) := by
  have hterm : ∀ y ∈ (univ : Finset Y),
      HasFDerivAt (fun g : Y → ℝ => (πref x y).toReal * Real.exp (g y / β))
      (((πref x y).toReal * (Real.exp (r (x, y) / β) * β⁻¹)) •
        (ContinuousLinearMap.proj y : (Y → ℝ) →L[ℝ] ℝ))
      (fun y => r (x, y)) := by
    intro y _
    have h := (((hasFDerivAt_apply y (fun y => r (x, y))).mul_const β⁻¹).exp).const_mul
      (πref x y).toReal
    simp only [div_eq_mul_inv]
    refine h.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hZ : HasFDerivAt (fun g : Y → ℝ => partitionFunction (fun p => g p.2) πref β x)
      (∑ y, ((πref x y).toReal * (Real.exp (r (x, y) / β) * β⁻¹)) •
        (ContinuousLinearMap.proj y : (Y → ℝ) →L[ℝ] ℝ))
      (fun y => r (x, y)) := by
    have := HasFDerivAt.fun_sum hterm
    exact this
  have hZpos := partitionFunction_pos r πref β x
  have hlog := (hZ.log hZpos.ne').const_mul β
  refine hlog.congr_fderiv ?_
  ext v
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hpi := optimalPolicy_toReal_mul_partitionFunction r πref β x y
  change β * ((partitionFunction r πref β x)⁻¹ *
      ((πref x y).toReal * (Real.exp (r (x, y) / β) * β⁻¹) * v y)) =
    (optimalPolicy r πref β x y).toReal * v y
  rw [show (πref x y).toReal * (Real.exp (r (x, y) / β) * β⁻¹) =
      (optimalPolicy r πref β x y).toReal * partitionFunction r πref β x * β⁻¹ by rw [hpi]; ring]
  field_simp

/-! ### The derivatives with respect to the temperature -/

-- The derivative in the temperature `b` of `∑ y, q y * f y * exp (a y / b)` at `β ≠ 0`.
private theorem hasDerivAt_sum_mul_exp_div (q f a : Y → ℝ) {β : ℝ} (hβ : β ≠ 0) :
    HasDerivAt (fun b => ∑ y, q y * f y * Real.exp (a y / b))
      (-(∑ y, q y * f y * a y * Real.exp (a y / β)) / β ^ 2) β := by
  have hterm : ∀ y ∈ (univ : Finset Y), HasDerivAt (fun b => q y * f y * Real.exp (a y / b))
      (q y * f y * (Real.exp (a y / β) * (a y * -(β ^ 2)⁻¹))) β := by
    intro y _
    have h := (((hasDerivAt_inv hβ).const_mul (a y)).exp).const_mul (q y * f y)
    simp only [div_eq_mul_inv]
    exact h
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  have h : ∀ y, q y * f y * (Real.exp (a y / β) * (a y * -(β ^ 2)⁻¹)) =
      -(q y * f y * a y * Real.exp (a y / β)) / β ^ 2 := fun y => by
    field_simp
  rw [Finset.sum_congr rfl fun y _ => h y, ← Finset.sum_div, Finset.sum_neg_distrib]

-- The expected reward under the tilt, as the quotient of two exponential sums.
private theorem sum_optimalPolicy_mul_eq_div (r : X × Y → ℝ) (πref : X → PMF Y) (x : X)
    (f : Y → ℝ) (b : ℝ) :
    ∑ y, (optimalPolicy r πref b x y).toReal * f y =
      (∑ y, (πref x y).toReal * f y * Real.exp (r (x, y) / b)) /
        ∑ y, (πref x y).toReal * 1 * Real.exp (r (x, y) / b) := by
  simp only [mul_one]
  change _ = _ / partitionFunction r πref b x
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [optimalPolicy_toReal]
  ring

-- The divergence of the tilt from the reference distribution is finite, and as a real number it
-- is `m(b) / b - log Z(b)`.
theorem klDiv_optimalPolicy [MeasurableSpace Y] [MeasurableSingletonClass Y] (r : X × Y → ℝ)
    (πref : X → PMF Y) (x : X) (b : ℝ) :
    klDiv (optimalPolicy r πref b x).toMeasure (πref x).toMeasure ≠ ⊤ ∧
      (klDiv (optimalPolicy r πref b x).toMeasure (πref x).toMeasure).toReal =
        (∑ y, (optimalPolicy r πref b x y).toReal * r (x, y)) / b -
          Real.log (partitionFunction r πref b x) := by
  have hac : ∀ y, πref x y = 0 → optimalPolicy r πref b x y = 0 :=
    fun y hy => (optimalPolicy_eq_zero_iff r πref b x y).2 hy
  refine ⟨klDiv_ne_top (InformationTheory.toMeasure_absolutelyContinuous hac)
    Integrable.of_finite, ?_⟩
  rw [toReal_klDiv_toMeasure hac]
  have hZ := partitionFunction_pos r πref b x
  have hterm : ∀ y, (optimalPolicy r πref b x y).toReal *
      Real.log ((optimalPolicy r πref b x y).toReal / (πref x y).toReal) =
        (optimalPolicy r πref b x y).toReal * r (x, y) / b -
          (optimalPolicy r πref b x y).toReal * Real.log (partitionFunction r πref b x) := by
    intro y
    rcases eq_or_ne (πref x y) 0 with h0 | h0
    · rw [(optimalPolicy_eq_zero_iff r πref b x y).2 h0]
      simp
    · have hp : 0 < (πref x y).toReal := ENNReal.toReal_pos h0 (PMF.apply_ne_top _ _)
      rw [optimalPolicy_toReal, mul_div_assoc,
        mul_div_cancel_left₀ _ hp.ne', Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
      ring
  rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, one_mul]

/-- **Expected reward and divergence of the optimal policy as functions of the temperature.** Let
$X$ be a type of prompts, $x \in X$, $Y$ a finite type of responses, with a σ-algebra in which
every singleton is measurable, $\pi_{\mathrm{ref}}$ a reference policy, a map assigning to each
prompt a probability mass function on $Y$, and $r : X \times Y \to \mathbb{R}$ a reward. For a
temperature $b$ let
$\pi_b(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x, y)/b} /
\sum_{y'} \pi_{\mathrm{ref}}(y' \mid x)\, e^{r(x, y')/b}$ be the optimal policy of
KL-regularized reward maximization at $x$, $m(b) = \sum_y \pi_b(y \mid x)\, r(x, y)$ its expected
reward, $v(b) = \sum_y \pi_b(y \mid x)\, (r(x, y) - m(b))^2$ the variance of the reward under it,
and $k(b) = \mathrm{KL}(\pi_b(\cdot \mid x) \,\|\, \pi_{\mathrm{ref}}(\cdot \mid x))$ its
Kullback–Leibler divergence from the reference distribution, taken as a real number. Then at every
$\beta > 0$:

1. $m$ is differentiable at $\beta$ with $m'(\beta) = -v(\beta) / \beta^2$;
2. $k$ is differentiable at $\beta$ with $k'(\beta) = -v(\beta) / \beta^3$;
3. $m'(\beta) = \beta\, k'(\beta)$.

Source: derived here. -/
theorem hasDerivAt_expectedReward_klDiv_optimalPolicy [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (r : X × Y → ℝ) (πref : X → PMF Y) (x : X) {β : ℝ}
    (hβ : 0 < β) :
    HasDerivAt (fun b => ∑ y, (optimalPolicy r πref b x y).toReal * r (x, y))
      (-(∑ y, (optimalPolicy r πref β x y).toReal *
        (r (x, y) - ∑ y', (optimalPolicy r πref β x y').toReal * r (x, y')) ^ 2) / β ^ 2) β ∧
    HasDerivAt (fun b => (klDiv (optimalPolicy r πref b x).toMeasure (πref x).toMeasure).toReal)
      (-(∑ y, (optimalPolicy r πref β x y).toReal *
        (r (x, y) - ∑ y', (optimalPolicy r πref β x y').toReal * r (x, y')) ^ 2) / β ^ 3) β ∧
    deriv (fun b => ∑ y, (optimalPolicy r πref b x y).toReal * r (x, y)) β =
      β * deriv (fun b => (klDiv (optimalPolicy r πref b x).toMeasure (πref x).toMeasure).toReal)
        β := by
  have hβ0 := hβ.ne'
  set q : Y → ℝ := fun y => (πref x y).toReal with hq
  set a : Y → ℝ := fun y => r (x, y) with ha
  set P : Y → ℝ := fun y => (optimalPolicy r πref β x y).toReal with hP
  set Zβ := partitionFunction r πref β x with hZβ
  have hZpos : 0 < Zβ := partitionFunction_pos r πref β x
  have hP1 : ∑ y, P y = 1 := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one _
  have hPZ : ∀ y, P y * Zβ = q y * Real.exp (a y / β) :=
    optimalPolicy_toReal_mul_partitionFunction r πref β x
  set m := ∑ y, P y * a y with hm
  set s2 := ∑ y, P y * a y ^ 2 with hs2
  -- The exponential sums and their derivatives.
  have hZd := hasDerivAt_sum_mul_exp_div q (fun _ => 1) a hβ0
  have hNd := hasDerivAt_sum_mul_exp_div q a a hβ0
  have hZv : ∑ y, q y * 1 * Real.exp (a y / β) = Zβ := by
    simp only [mul_one]
    rfl
  have hZ'v : ∑ y, q y * 1 * a y * Real.exp (a y / β) = Zβ * m := by
    rw [hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_one, mul_right_comm, ← hPZ y]
    ring
  have hNv : ∑ y, q y * a y * Real.exp (a y / β) = Zβ * m := by
    rw [← hZ'v]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hN'v : ∑ y, q y * a y * a y * Real.exp (a y / β) = Zβ * s2 := by
    rw [hs2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have := hPZ y
    calc q y * a y * a y * Real.exp (a y / β) = (q y * Real.exp (a y / β)) * a y ^ 2 := by ring
      _ = Zβ * (P y * a y ^ 2) := by rw [← this]; ring
  -- The variance.
  have hvar : ∑ y, P y * (a y - m) ^ 2 = s2 - m ^ 2 := by
    have : ∀ y, P y * (a y - m) ^ 2 = P y * a y ^ 2 - 2 * m * (P y * a y) + m ^ 2 * P y :=
      fun y => by ring
    rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hP1, ← hm, ← hs2]
    ring
  -- The expected reward.
  have hmfun : (fun b => ∑ y, (optimalPolicy r πref b x y).toReal * r (x, y)) =
      fun b => (∑ y, q y * a y * Real.exp (a y / b)) / ∑ y, q y * 1 * Real.exp (a y / b) :=
    funext fun b => sum_optimalPolicy_mul_eq_div r πref x a b
  have hmd : HasDerivAt (fun b => ∑ y, (optimalPolicy r πref b x y).toReal * r (x, y))
      (-(s2 - m ^ 2) / β ^ 2) β := by
    rw [hmfun]
    refine (hNd.div hZd (by rw [hZv]; exact hZpos.ne')).congr_deriv ?_
    rw [hZv, hZ'v, hNv, hN'v]
    field_simp
    ring
  -- The divergence.
  have hkfun : (fun b => (klDiv (optimalPolicy r πref b x).toMeasure (πref x).toMeasure).toReal) =
      fun b => (∑ y, (optimalPolicy r πref b x y).toReal * r (x, y)) / b -
        Real.log (∑ y, q y * 1 * Real.exp (a y / b)) := by
    funext b
    rw [(klDiv_optimalPolicy r πref x b).2]
    simp only [mul_one]
    rfl
  have hkd : HasDerivAt
      (fun b => (klDiv (optimalPolicy r πref b x).toMeasure (πref x).toMeasure).toReal)
      (-(s2 - m ^ 2) / β ^ 3) β := by
    rw [hkfun]
    refine ((hmd.div (hasDerivAt_id β) hβ0).sub
      (hZd.log (by rw [hZv]; exact hZpos.ne'))).congr_deriv ?_
    rw [hZv, hZ'v]
    simp only [id]
    field_simp
    ring
  have hV : ∑ y, (optimalPolicy r πref β x y).toReal *
      (r (x, y) - ∑ y', (optimalPolicy r πref β x y').toReal * r (x, y')) ^ 2 = s2 - m ^ 2 :=
    hvar
  rw [hV]
  refine ⟨hmd, hkd, ?_⟩
  rw [hmd.deriv, hkd.deriv]
  field_simp

/-- **The expected reward and the divergence of the optimal policy decrease with the
temperature.** Let $X$ be a type of prompts, $x \in X$, $Y$ a finite type of responses, with a
σ-algebra in which every singleton is measurable, $\pi_{\mathrm{ref}}$ a reference policy, a map
assigning to each prompt a probability mass function on $Y$, and $r : X \times Y \to \mathbb{R}$ a
reward. For a temperature $b$ let $\pi_b(\cdot \mid x)$ be the optimal policy of KL-regularized
reward maximization at $x$,
$\pi_b(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x, y)/b} /
\sum_{y'} \pi_{\mathrm{ref}}(y' \mid x)\, e^{r(x, y')/b}$, let
$m(b) = \sum_y \pi_b(y \mid x)\, r(x, y)$ be its expected reward and
$k(b) = \mathrm{KL}(\pi_b(\cdot \mid x) \,\|\, \pi_{\mathrm{ref}}(\cdot \mid x))$ its
Kullback–Leibler divergence from the reference distribution, taken as a real number. Then:

1. $m$ and $k$ are nonincreasing on $(0, \infty)$;
2. if the reward is not constant on the support of $\pi_{\mathrm{ref}}(\cdot \mid x)$, that is,
   $r(x, y_1) \ne r(x, y_2)$ for some $y_1, y_2$ with $\pi_{\mathrm{ref}}(y_1 \mid x) > 0$ and
   $\pi_{\mathrm{ref}}(y_2 \mid x) > 0$, then $m$ and $k$ are strictly decreasing on
   $(0, \infty)$.

Source: derived here. -/
theorem antitoneOn_expectedReward_klDiv_optimalPolicy [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (r : X × Y → ℝ) (πref : X → PMF Y) (x : X) :
    (AntitoneOn (fun b => ∑ y, (optimalPolicy r πref b x y).toReal * r (x, y)) (Set.Ioi 0) ∧
      AntitoneOn (fun b => (klDiv (optimalPolicy r πref b x).toMeasure (πref x).toMeasure).toReal)
        (Set.Ioi 0)) ∧
    ((∃ y₁ y₂, πref x y₁ ≠ 0 ∧ πref x y₂ ≠ 0 ∧ r (x, y₁) ≠ r (x, y₂)) →
      StrictAntiOn (fun b => ∑ y, (optimalPolicy r πref b x y).toReal * r (x, y)) (Set.Ioi 0) ∧
      StrictAntiOn
        (fun b => (klDiv (optimalPolicy r πref b x).toMeasure (πref x).toMeasure).toReal)
        (Set.Ioi 0)) := by
  -- The variance at `b`.
  set v : ℝ → ℝ := fun b => ∑ y, (optimalPolicy r πref b x y).toReal *
    (r (x, y) - ∑ y', (optimalPolicy r πref b x y').toReal * r (x, y')) ^ 2 with hv
  have hv0 : ∀ b, 0 ≤ v b := fun b => Finset.sum_nonneg fun y _ =>
    mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hd := fun b (hb : b ∈ Set.Ioi (0 : ℝ)) =>
    hasDerivAt_expectedReward_klDiv_optimalPolicy r πref x (β := b) hb
  have hcm :
      ContinuousOn (fun b => ∑ y, (optimalPolicy r πref b x y).toReal * r (x, y)) (Set.Ioi 0) :=
    fun b hb => (hd b hb).1.continuousAt.continuousWithinAt
  have hck : ContinuousOn
      (fun b => (klDiv (optimalPolicy r πref b x).toMeasure (πref x).toMeasure).toReal)
      (Set.Ioi 0) :=
    fun b hb => (hd b hb).2.1.continuousAt.continuousWithinAt
  have hint : interior (Set.Ioi (0 : ℝ)) = Set.Ioi 0 := _root_.interior_Ioi
  refine ⟨⟨?_, ?_⟩, fun hr => ⟨?_, ?_⟩⟩
  · refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcm ?_ ?_ <;> rw [hint]
    · exact fun b hb => (hd b hb).1.differentiableAt.differentiableWithinAt
    · intro b hb
      rw [(hd b hb).1.deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hv0 b)) (sq_nonneg _)
  · refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hck ?_ ?_ <;> rw [hint]
    · exact fun b hb => (hd b hb).2.1.differentiableAt.differentiableWithinAt
    · intro b hb
      rw [(hd b hb).2.1.deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hv0 b)) (pow_nonneg (le_of_lt hb) 3)
  all_goals
    obtain ⟨y₁, y₂, h₁, h₂, h12⟩ := hr
    -- The variance is positive at every temperature.
    have hvpos : ∀ b, 0 < v b := by
      intro b
      set m := ∑ y', (optimalPolicy r πref b x y').toReal * r (x, y')
      have hpos : ∀ y, πref x y ≠ 0 → 0 < (optimalPolicy r πref b x y).toReal := fun y hy =>
        ENNReal.toReal_pos (fun h => hy ((optimalPolicy_eq_zero_iff r πref b x y).1 h))
          (PMF.apply_ne_top _ _)
      obtain ⟨y, hy, hym⟩ : ∃ y, πref x y ≠ 0 ∧ r (x, y) ≠ m := by
        by_cases h : r (x, y₁) = m
        · exact ⟨y₂, h₂, fun h' => h12 (h.trans h'.symm)⟩
        · exact ⟨y₁, h₁, h⟩
      have hsq : 0 < (r (x, y) - m) ^ 2 := by
        have : r (x, y) - m ≠ 0 := sub_ne_zero.2 hym
        positivity
      exact Finset.sum_pos' (fun y _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
        ⟨y, Finset.mem_univ _, mul_pos (hpos y hy) hsq⟩
  · refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcm ?_
    rw [hint]
    intro b hb
    rw [(hd b hb).1.deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hvpos b)) (pow_pos hb 2)
  · refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hck ?_
    rw [hint]
    intro b hb
    rw [(hd b hb).2.1.deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hvpos b)) (pow_pos hb 3)

end Cslib.MachineLearning.KLRegularizedReward
