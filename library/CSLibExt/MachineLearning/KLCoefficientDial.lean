/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.KLRegularizedSensitivity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The coefficient of the divergence penalty as a dial

A model is tuned with a reward $r$ and a penalty $\beta \mathrm{KL}(\pi \parallel q)$ to a reference
distribution $q$; for $\beta > 0$ the optimal policy is
$\pi_\beta(y) = q(y)\, e^{r(y)/\beta} / \sum_{y'} q(y')\, e^{r(y')/\beta}$, and $\pi_0 = q$ by
convention. Instead of a coefficient $\beta$, one may have a level of divergence in mind. This
module shows that the coefficient is a dial for that level, and that it can be turned after
training.

* **A constrained optimum.** For $\beta \ge 0$, $\pi_\beta$ is the only policy of greatest expected
  reward among those with $\mathrm{KL}(\pi \parallel q) \le \mathrm{KL}(\pi_\beta \parallel q)$.
* **One coefficient for each level.** The divergence $\mathrm{KL}(\pi_\beta \parallel q)$ tends to
  $0$ as $\beta \to \infty$ and to $\kappa_{\max}$ as $\beta \to 0^+$, where $\kappa_{\max}$ is
  minus the logarithm of the probability that $q$ gives to the answers of largest reward on its
  support. If the reward is not constant on the support of $q$, the levels reached by coefficients
  $\beta > 0$ are exactly the open interval $(0, \kappa_{\max})$; for each such level exactly one
  $\beta > 0$ reaches it, and $\pi_\beta$ is the only maximizer of the expected reward under the
  constraint $\mathrm{KL}(\pi \parallel q) \le \kappa$.
* **Turning the dial after training.** For $\alpha > 0$ and $\beta > 0$, the distribution
  proportional to $q^{1-\alpha} \pi_\beta^\alpha$ on the support of $q$ is $\pi_{\beta/\alpha}$. In
  practice, after training with the coefficient $\beta$, sampling from the normalized
  $q^{1-\alpha} \pi_\beta^\alpha$, which interpolates the log-probabilities for $\alpha < 1$ and
  extrapolates them for $\alpha > 1$, gives the policy that training with $\beta/\alpha$ would aim
  at. This concerns the exact optimum; a trained network is only near it, which is not treated.

## Statements

* `expectedReward_le_of_klDiv_le`: the constrained optimum.
* `tendsto_klDiv_optimalPolicy`: the limits of the divergence.
* `klDiv_optimalPolicy_level`: one coefficient for each level.
* `optimalPolicy_interpolation`: the change of coefficient by interpolation.

## Proof

* **Constrained optimum.** For $\beta > 0$, $\pi_\beta$ maximizes
  $\mathbb{E}_\pi r - \beta \mathrm{KL}(\pi \parallel q)$, and only $\pi_\beta$ does; a policy with
  a divergence at most that of $\pi_\beta$ and at least the same expected reward would do as well.
  For $\beta = 0$, $\pi_0 = q$, and $q$ is the only policy with
  $\mathrm{KL}(\pi \parallel q) \le 0$.
* **Limits.** With $m(b)$ the expected reward and $Z(b)$ the normalizing sum,
  $\mathrm{KL}(\pi_b \parallel q) = m(b)/b - \log Z(b)$. As $b \to \infty$, $m$ stays bounded and
  $Z(b) \to 1$. As $b \to 0^+$, with $R$ the largest reward on the support of $q$, the divergence is
  $\sum_y q(y) e^{(r(y) - R)/b} (r(y) - R)/b$ divided by $W(b) = \sum_y q(y) e^{(r(y) - R)/b}$,
  minus $\log W(b)$; the terms with $r(y) < R$ vanish since $t e^{-t} \to 0$ as $t \to \infty$, and
  $W(b)$ tends to the probability of the answers of largest reward.
* **Levels.** The divergence decreases strictly and continuously in $\beta$ when the reward is not
  constant on the support; with the limits and the intermediate value theorem its values are
  $(0, \kappa_{\max})$.
* **Interpolation.** $q^{1-\alpha} (q e^{r/\beta})^\alpha = q\, e^{r \alpha/\beta}$ on the support
  of $q$.

## References

* J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy Optimization*,
  ICML 2015 (not read; unverified)
* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023 (not read; unverified)
* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
  General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024 (not
  read; unverified)
* T. Liu, S. Guo, L. Bianco, D. Calandriello, Q. Berthet, F. Llinares, J. Hoffmann, L. Dixon, M.
  Valko and M. Blondel, *Decoding-time Realignment of Language Models*, ICML 2024 (not read;
  unverified)
-/

@[expose] public section

open MeasureTheory InformationTheory Finset Filter Topology
open Cslib.MachineLearning.KLRegularizedReward
open scoped ENNReal

namespace Cslib.MachineLearning.KLCoefficientDial

variable {X Y : Type*} [Fintype Y]

/-- **Probability of the answers of largest reward on the support of a reference distribution.** For
a prompt $x$, a finite set $Y$ of answers, a reference distribution $q = \pi_{\mathrm{ref}}(\cdot
\mid x)$ on $Y$ and a reward $r(x, y)$, the sum of $q(y)$ over the answers $y$ with $q(y) > 0$ and
$r(x, y') \le r(x, y)$ for every $y'$ with $q(y') > 0$.

Source: introduced here. -/
noncomputable def maxRewardMass (r : X × Y → ℝ) (πref : X → PMF Y) (x : X) : ℝ :=
  ∑ y with πref x y ≠ 0 ∧ ∀ y', πref x y' ≠ 0 → r (x, y') ≤ r (x, y), (πref x y).toReal

-- The weights of a distribution, as real numbers, add up to `1`.
private theorem sum_toReal (p : PMF Y) : ∑ y, (p y).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a, h, ENNReal.toReal_one]

/-! ### Interpolation -/

-- The geometric interpolation between the reference and the optimal policy at `β`, with exponent
-- `α`, is the optimal policy at `β / α`.
private theorem interpolation (r : X × Y → ℝ) (πref : X → PMF Y) (x : X) (β α : ℝ) :
    ∀ y, πref x y ≠ 0 → (optimalPolicy r πref (β / α) x y).toReal =
      (πref x y).toReal ^ (1 - α) * (optimalPolicy r πref β x y).toReal ^ α /
        ∑ y' with πref x y' ≠ 0,
          (πref x y').toReal ^ (1 - α) * (optimalPolicy r πref β x y').toReal ^ α := by
  classical
  set Z := partitionFunction r πref β x with hZ
  have hZpos : 0 < Z := partitionFunction_pos r πref β x
  have hZα : 0 < Z ^ α := Real.rpow_pos_of_pos hZpos α
  -- each term on the support
  have hterm : ∀ y, πref x y ≠ 0 →
      (πref x y).toReal ^ (1 - α) * (optimalPolicy r πref β x y).toReal ^ α =
        (πref x y).toReal * Real.exp (r (x, y) / (β / α)) / Z ^ α := by
    intro y hy
    have hq : 0 < (πref x y).toReal := ENNReal.toReal_pos hy ((πref x).apply_ne_top y)
    rw [optimalPolicy_toReal, ← hZ, Real.div_rpow (mul_nonneg hq.le (Real.exp_pos _).le) hZpos.le,
      Real.mul_rpow hq.le (Real.exp_pos _).le, ← mul_div_assoc, ← mul_assoc,
      ← Real.rpow_add hq, sub_add_cancel, Real.rpow_one, ← Real.exp_mul, div_div_eq_mul_div,
      mul_div_right_comm]
    ring_nf
  have hsum : ∑ y' with πref x y' ≠ 0,
      (πref x y').toReal ^ (1 - α) * (optimalPolicy r πref β x y').toReal ^ α =
        partitionFunction r πref (β / α) x / Z ^ α := by
    rw [Finset.sum_congr rfl fun y hy ↦ hterm y (Finset.mem_filter.1 hy).2, ← Finset.sum_div,
      partitionFunction]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with h
    · rfl
    · push Not at h
      simp [h]
  intro y hy
  rw [hterm y hy, hsum, optimalPolicy_toReal]
  have hZ' := partitionFunction_pos r πref (β / α) x
  field_simp

-- The optimal policy at `β = 0` is the reference distribution.
private theorem optimalPolicy_zero (r : X × Y → ℝ) (πref : X → PMF Y) (x : X) :
    optimalPolicy r πref 0 x = πref x := by
  ext y
  have h := optimalPolicy_toReal r πref 0 x y
  simp only [div_zero, Real.exp_zero, mul_one] at h
  have hZ : partitionFunction r πref 0 x = 1 := by
    simp [partitionFunction, sum_toReal]
  rw [hZ, div_one] at h
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 h

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-! ### The best policy under a divergence constraint -/

-- With the divergence finite, the objective at `π` is the real number `E_π r - β KL(π ‖ q)`.
private theorem promptObjective_coe (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X)
    (π : PMF Y) (htop : klDiv π.toMeasure (πref x).toMeasure ≠ ⊤) :
    promptObjective r πref β x π = ((∑ y, (π y).toReal * r (x, y) -
      β * (klDiv π.toMeasure (πref x).toMeasure).toReal : ℝ) : EReal) := by
  rw [promptObjective, ← EReal.coe_ennreal_toReal htop, ← EReal.coe_mul, ← EReal.coe_sub]

-- The best policy under the constraint `KL(π ‖ q) ≤ KL(π_β ‖ q)`.
private theorem constrained (r : X × Y → ℝ) (πref : X → PMF Y) (x : X) {β : ℝ} (hβ : 0 ≤ β)
    (π : PMF Y) (hπ : klDiv π.toMeasure (πref x).toMeasure ≤
      klDiv (optimalPolicy r πref β x).toMeasure (πref x).toMeasure) :
    ∑ y, (π y).toReal * r (x, y) ≤ ∑ y, (optimalPolicy r πref β x y).toReal * r (x, y) ∧
      (∑ y, (π y).toReal * r (x, y) = ∑ y, (optimalPolicy r πref β x y).toReal * r (x, y) ↔
        π = optimalPolicy r πref β x) := by
  rcases hβ.eq_or_lt with rfl | hβ
  · rw [optimalPolicy_zero, klDiv_self, nonpos_iff_eq_zero] at hπ
    have hπq : π = πref x := PMF.toMeasure_inj.1 (klDiv_eq_zero_iff.1 hπ)
    subst hπq
    rw [optimalPolicy_zero]
    exact ⟨le_rfl, iff_of_true rfl rfl⟩
  have hβtop := (klDiv_optimalPolicy r πref x β).1
  have htop : klDiv π.toMeasure (πref x).toMeasure ≠ ⊤ := ne_top_of_le_ne_top hβtop hπ
  have hKL : (klDiv π.toMeasure (πref x).toMeasure).toReal ≤
      (klDiv (optimalPolicy r πref β x).toMeasure (πref x).toMeasure).toReal :=
    ENNReal.toReal_mono hβtop hπ
  have hle := promptObjective_le r πref hβ x π
  have heq := (promptObjective_eq_iff r πref hβ x (optimalPolicy r πref β x)).2 rfl
  rw [promptObjective_coe r πref β x π htop] at hle
  rw [promptObjective_coe r πref β x _ hβtop] at heq
  rw [← heq, EReal.coe_le_coe_iff] at hle
  have hmul := mul_le_mul_of_nonneg_left hKL hβ.le
  refine ⟨by linarith, ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩⟩
  refine (promptObjective_eq_iff r πref hβ x π).1
    (le_antisymm (promptObjective_le r πref hβ x π) ?_)
  rw [promptObjective_coe r πref β x π htop, ← heq, EReal.coe_le_coe_iff]
  linarith

/-! ### The limits of the divergence -/

-- As the coefficient tends to `∞`, the divergence tends to `0`.
private theorem tendsto_atTop (r : X × Y → ℝ) (πref : X → PMF Y) (x : X) :
    Tendsto (fun b ↦ (klDiv (optimalPolicy r πref b x).toMeasure (πref x).toMeasure).toReal)
      atTop (𝓝 0) := by
  have hexp : ∀ y, Tendsto (fun b : ℝ ↦ Real.exp (r (x, y) / b)) atTop (𝓝 1) := fun y ↦ by
    have h : Tendsto (fun b : ℝ ↦ r (x, y) / b) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 := (Real.continuous_exp.tendsto 0).comp h
    rw [Real.exp_zero] at h2
    exact h2
  have hZ : Tendsto (fun b ↦ partitionFunction r πref b x) atTop (𝓝 1) := by
    have := tendsto_finsetSum (s := univ) fun y _ ↦ (hexp y).const_mul (πref x y).toReal
    simpa [partitionFunction, sum_toReal] using this
  have hm : Tendsto (fun b ↦ ∑ y, (optimalPolicy r πref b x y).toReal * r (x, y)) atTop
      (𝓝 (∑ y, (πref x y).toReal * 1 / 1 * r (x, y))) := by
    refine tendsto_finsetSum _ fun y _ ↦ ?_
    simp only [optimalPolicy_toReal]
    exact ((((hexp y).const_mul _).div hZ one_ne_zero)).mul_const _
  have hk : (fun b ↦ (klDiv (optimalPolicy r πref b x).toMeasure (πref x).toMeasure).toReal) =
      fun b ↦ (∑ y, (optimalPolicy r πref b x y).toReal * r (x, y)) / b -
        Real.log (partitionFunction r πref b x) := funext fun b ↦ (klDiv_optimalPolicy r πref x b).2
  rw [hk]
  have := (hm.div_atTop tendsto_id).sub (hZ.log one_ne_zero)
  simpa using this

-- As the coefficient tends to `0` from above, the divergence tends to minus the logarithm of the
-- probability of the answers of largest reward.
private theorem tendsto_nhdsGT (r : X × Y → ℝ) (πref : X → PMF Y) (x : X) :
    Tendsto (fun b ↦ (klDiv (optimalPolicy r πref b x).toMeasure (πref x).toMeasure).toReal)
      (𝓝[>] 0) (𝓝 (-Real.log (maxRewardMass r πref x))) := by
  classical
  set S := univ.filter fun y ↦ πref x y ≠ 0 with hS
  have hSne : S.Nonempty := by
    obtain ⟨y, hy⟩ := (πref x).support_nonempty
    exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, (PMF.mem_support_iff _ _).1 hy⟩⟩
  set R := S.sup' hSne fun y ↦ r (x, y) with hR
  obtain ⟨ys, hys, hRys⟩ := Finset.exists_mem_eq_sup' hSne fun y ↦ r (x, y)
  have hleR : ∀ y, πref x y ≠ 0 → r (x, y) ≤ R := fun y hy ↦
    Finset.le_sup' (fun y ↦ r (x, y)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)
  have hysq : πref x ys ≠ 0 := (Finset.mem_filter.1 hys).2
  -- the answers of largest reward
  have hmax : ∀ y, (πref x y ≠ 0 ∧ ∀ y', πref x y' ≠ 0 → r (x, y') ≤ r (x, y)) ↔
      (πref x y ≠ 0 ∧ r (x, y) = R) := by
    intro y
    constructor
    · rintro ⟨hy, h⟩
      exact ⟨hy, le_antisymm (hleR y hy) (by rw [hR, hRys]; exact h ys hysq)⟩
    · rintro ⟨hy, h⟩
      exact ⟨hy, fun y' hy' ↦ h ▸ hleR y' hy'⟩
  set L : Y → ℝ := fun y ↦ if πref x y ≠ 0 ∧ r (x, y) = R then (πref x y).toReal else 0 with hL
  have hM : maxRewardMass r πref x = ∑ y, L y := by
    rw [maxRewardMass, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [hL]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hmax y).1 h1) h2
    · exact absurd ((hmax y).2 h2) h1
    · rfl
  have hMpos : 0 < maxRewardMass r πref x := by
    rw [hM]
    refine Finset.sum_pos' (fun y _ ↦ ?_) ⟨ys, Finset.mem_univ _, ?_⟩
    · simp only [hL]
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    · have hc : πref x ys ≠ 0 ∧ r (x, ys) = R := ⟨hysq, by rw [hR, hRys]⟩
      simp only [hL, hc, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      exact ENNReal.toReal_pos hysq ((πref x).apply_ne_top ys)
  -- `d / b → ∞` as `b → 0⁺` for `d > 0`
  have hdiv : ∀ d : ℝ, 0 < d → Tendsto (fun b : ℝ ↦ d * b⁻¹) (𝓝[>] 0) atTop := fun d hd ↦
    tendsto_inv_nhdsGT_zero.const_mul_atTop hd
  set W : ℝ → ℝ := fun b ↦ ∑ y, (πref x y).toReal * Real.exp ((r (x, y) - R) / b) with hW
  set N : ℝ → ℝ := fun b ↦ ∑ y, (πref x y).toReal * Real.exp ((r (x, y) - R) / b) *
    ((r (x, y) - R) / b) with hN
  -- the limits of the terms
  have hWlim : Tendsto W (𝓝[>] 0) (𝓝 (maxRewardMass r πref x)) := by
    rw [hM]
    refine tendsto_finsetSum _ fun y _ ↦ ?_
    by_cases hq : πref x y = 0
    · simp [hL, hq]
    rcases (hleR y hq).lt_or_eq with hlt | heq
    · have hL0 : L y = 0 := by simp [hL, hlt.ne]
      rw [hL0]
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hdiv (R - r (x, y)) (by linarith))
      have e : (fun b : ℝ ↦ (πref x y).toReal * Real.exp ((r (x, y) - R) / b)) =
          fun b ↦ (πref x y).toReal * (Real.exp ∘ fun t ↦ -t) ((R - r (x, y)) * b⁻¹) := by
        funext b
        simp only [Function.comp_apply]
        congr 2
        ring
      rw [e]
      simpa using h.const_mul (πref x y).toReal
    · have hL1 : L y = (πref x y).toReal := by simp [hL, hq, heq]
      rw [hL1]
      simp only [heq, sub_self, zero_div, Real.exp_zero, mul_one]
      exact tendsto_const_nhds
  have hNlim : Tendsto N (𝓝[>] 0) (𝓝 0) := by
    have : (0 : ℝ) = ∑ _y : Y, (0 : ℝ) := by simp
    rw [this]
    refine tendsto_finsetSum _ fun y _ ↦ ?_
    by_cases hq : πref x y = 0
    · simp [hq]
    rcases (hleR y hq).lt_or_eq with hlt | heq
    · have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (hdiv (R - r (x, y)) (by linarith))
      have e : (fun b : ℝ ↦ (πref x y).toReal * Real.exp ((r (x, y) - R) / b) *
          ((r (x, y) - R) / b)) = fun b ↦ -(πref x y).toReal *
            ((fun t ↦ t ^ 1 * Real.exp (-t)) ((R - r (x, y)) * b⁻¹)) := by
        funext b
        simp only [pow_one]
        rw [show (r (x, y) - R) / b = -((R - r (x, y)) * b⁻¹) by ring]
        ring
      rw [e]
      simpa using h.const_mul (-(πref x y).toReal)
    · simp only [heq, sub_self, zero_div, mul_zero]
      exact tendsto_const_nhds
  -- the divergence as `N / W - log W`
  have hk : ∀ b, 0 < b →
      (klDiv (optimalPolicy r πref b x).toMeasure (πref x).toMeasure).toReal =
        N b / W b - Real.log (W b) := by
    intro b hb
    rw [(klDiv_optimalPolicy r πref x b).2]
    have hWpos : 0 < W b := by
      refine Finset.sum_pos' (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
        ⟨ys, Finset.mem_univ _, mul_pos (ENNReal.toReal_pos hysq ((πref x).apply_ne_top ys))
          (Real.exp_pos _)⟩
    have hZ : partitionFunction r πref b x = Real.exp (R / b) * W b := by
      rw [partitionFunction, hW, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [show r (x, y) / b = R / b + (r (x, y) - R) / b by field_simp; ring, Real.exp_add]
      ring
    have hm : ∑ y, (optimalPolicy r πref b x y).toReal * r (x, y) =
        (∑ y, (πref x y).toReal * Real.exp ((r (x, y) - R) / b) * r (x, y)) / W b := by
      simp only [optimalPolicy_toReal, hZ]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [show r (x, y) / b = R / b + (r (x, y) - R) / b by field_simp; ring, Real.exp_add]
      field_simp
    have hNW : N b = (∑ y, (πref x y).toReal * Real.exp ((r (x, y) - R) / b) * r (x, y)) / b -
        R / b * W b := by
      rw [hN, hW, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [hm, hZ, Real.log_mul (Real.exp_pos _).ne' hWpos.ne', Real.log_exp, hNW]
    field_simp
    ring
  have hlim := (hNlim.div hWlim hMpos.ne').sub (hWlim.log hMpos.ne')
  rw [zero_div, zero_sub] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (hk b hb).symm

/-! ### The theorems -/

/-- **For a coefficient $\beta \ge 0$, the exponential tilt $\pi_\beta$, with $\pi_0 = q$ by
convention, is the only best policy among those whose divergence is at most its own.** Let $X$ be a
type of prompts, $x \in X$, $Y$ a finite set of answers, $q = \pi_{\mathrm{ref}}(\cdot \mid x)$ a
reference distribution on $Y$ and $r(x, y)$ a reward. For a coefficient $b$, the exponential tilt is
$\pi_b(y) = q(y)\, e^{r(x, y)/b} / \sum_{y'} q(y')\, e^{r(x, y')/b}$, with $r/0 = 0$, so that
$\pi_0 = q$; for $b > 0$ it is the optimal policy of KL-regularized reward maximization. The
relative entropy $\mathrm{KL}(p \parallel q)$ takes values in $[0,
\infty]$. Let $\beta \ge 0$ and let $\pi$ be a distribution on $Y$ with $\mathrm{KL}(\pi \parallel
q) \le \mathrm{KL}(\pi_\beta \parallel q)$. Then:

1. $\sum_y \pi(y) r(x, y) \le \sum_y \pi_\beta(y) r(x, y)$;
2. equality holds exactly when $\pi = \pi_\beta$.

So $\pi_\beta$ is the only policy of greatest expected reward among those with
$\mathrm{KL}(\pi \parallel q) \le \mathrm{KL}(\pi_\beta \parallel q)$.

Source: for $\beta > 0$, the theorem follows from the theorem of the library on the maximizer of the
KL-regularized objective, whose Source is: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S.
Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*,
NeurIPS 2023, Section 4, equation (4), with its derivation in Appendix A.1 of the supplementary
material (statements 1, 3 and 4, through Gibbs' inequality); M. Gheshlaghi Azar, M. Rowland, B.
Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand
Learning from Human Preferences*, AISTATS 2024, Appendix A.1 (the identity of statement 2 and the
maximizer of statement 3, for distributions on a finite set) (not read; unverified). The use of a
constraint on the divergence in place of a penalty, in policy optimization, is from J. Schulman, S.
Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy Optimization*, ICML 2015 (not
read; unverified). Derived here: the case $\beta = 0$ and the proof. -/
theorem expectedReward_le_of_klDiv_le (r : X × Y → ℝ) (πref : X → PMF Y) (x : X) {β : ℝ}
    (hβ : 0 ≤ β) (π : PMF Y) (hπ : klDiv π.toMeasure (πref x).toMeasure ≤
      klDiv (optimalPolicy r πref β x).toMeasure (πref x).toMeasure) :
    ∑ y, (π y).toReal * r (x, y) ≤ ∑ y, (optimalPolicy r πref β x y).toReal * r (x, y) ∧
      (∑ y, (π y).toReal * r (x, y) = ∑ y, (optimalPolicy r πref β x y).toReal * r (x, y) ↔
        π = optimalPolicy r πref β x) :=
  constrained r πref x hβ π hπ

/-- **The divergence of the optimal policy at the two ends of the coefficient.** Let $X$ be a type
of prompts, $x \in X$, $Y$ a finite set of answers, $q = \pi_{\mathrm{ref}}(\cdot \mid x)$ a
reference distribution on $Y$ and $r(x, y)$ a reward. For a coefficient $b > 0$, the optimal policy
of KL-regularized reward maximization is
$\pi_b(y) = q(y)\, e^{r(x, y)/b} / \sum_{y'} q(y')\, e^{r(x, y')/b}$. Let
$k(b) = \mathrm{KL}(\pi_b \parallel q)$, a real number, and let $\kappa_{\max}$ be minus the
logarithm of the probability that $q$ gives to the answers of largest reward on its support, that
is, to the answers $y$ with $q(y) > 0$ and $r(x, y) \ge r(x, y')$ for every $y'$ with $q(y') > 0$.

1. $k(b) \to 0$ as $b \to \infty$.
2. $k(b) \to \kappa_{\max}$ as $b \to 0^+$.

Source: derived here. -/
theorem tendsto_klDiv_optimalPolicy (r : X × Y → ℝ) (πref : X → PMF Y) (x : X) :
    Tendsto (fun b ↦ (klDiv (optimalPolicy r πref b x).toMeasure (πref x).toMeasure).toReal)
        atTop (𝓝 0) ∧
      Tendsto (fun b ↦ (klDiv (optimalPolicy r πref b x).toMeasure (πref x).toMeasure).toReal)
        (𝓝[>] 0) (𝓝 (-Real.log (maxRewardMass r πref x))) :=
  ⟨tendsto_atTop r πref x, tendsto_nhdsGT r πref x⟩

/-- **When the reward is not constant on the support of the reference, each level of divergence
reached by a positive coefficient is reached by exactly one.** Let $X$ be a type of prompts, $x \in
X$, $Y$ a finite set of answers, $q = \pi_{\mathrm{ref}}(\cdot \mid x)$ a reference distribution on
$Y$ and $r(x, y)$ a reward. For a coefficient $b > 0$, the optimal policy of KL-regularized reward
maximization is $\pi_b(y) = q(y)\, e^{r(x, y)/b} / \sum_{y'} q(y')\, e^{r(x, y')/b}$. Let $k(b) =
\mathrm{KL}(\pi_b \parallel q)$, let $\kappa_{\max}$ be minus the logarithm of the probability that
$q$ gives to the answers of largest reward on its support, and assume that the reward is not
constant on the support of $q$: $r(x, y_1) \ne r(x, y_2)$ for some $y_1, y_2$ with $q(y_1) > 0$ and
$q(y_2) > 0$. Then $\kappa_{\max} > 0$, and:

1. the levels $k(\beta)$ reached by the coefficients $\beta > 0$ are exactly the open interval
   $(0, \kappa_{\max})$;
2. for each level $\kappa$ in $(0, \kappa_{\max})$, exactly one $\beta > 0$ has $k(\beta) = \kappa$,
   and $\pi_\beta$ is the only distribution of greatest expected reward $\sum_y \pi(y) r(x, y)$
   among those with $\mathrm{KL}(\pi \parallel q) \le \kappa$.

Source: derived here. The use of a constraint on the divergence in place of a penalty, in policy
optimization, is from J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region
Policy Optimization*, ICML 2015 (not read; unverified). -/
theorem klDiv_optimalPolicy_level (r : X × Y → ℝ) (πref : X → PMF Y) (x : X)
    (hr : ∃ y₁ y₂, πref x y₁ ≠ 0 ∧ πref x y₂ ≠ 0 ∧ r (x, y₁) ≠ r (x, y₂)) :
    0 < -Real.log (maxRewardMass r πref x) ∧
    (fun b ↦ (klDiv (optimalPolicy r πref b x).toMeasure (πref x).toMeasure).toReal) ''
        Set.Ioi 0 = Set.Ioo 0 (-Real.log (maxRewardMass r πref x)) ∧
    ∀ κ ∈ Set.Ioo 0 (-Real.log (maxRewardMass r πref x)), ∃ β, 0 < β ∧
      (klDiv (optimalPolicy r πref β x).toMeasure (πref x).toMeasure).toReal = κ ∧
      (∀ β', 0 < β' →
        (klDiv (optimalPolicy r πref β' x).toMeasure (πref x).toMeasure).toReal = κ → β' = β) ∧
      ∀ π : PMF Y, klDiv π.toMeasure (πref x).toMeasure ≤ ENNReal.ofReal κ →
        ∑ y, (π y).toReal * r (x, y) ≤ ∑ y, (optimalPolicy r πref β x y).toReal * r (x, y) ∧
          (∑ y, (π y).toReal * r (x, y) = ∑ y, (optimalPolicy r πref β x y).toReal * r (x, y) ↔
            π = optimalPolicy r πref β x) := by
  set k : ℝ → ℝ := fun b ↦
    (klDiv (optimalPolicy r πref b x).toMeasure (πref x).toMeasure).toReal with hk
  set K := -Real.log (maxRewardMass r πref x) with hK
  have hanti : StrictAntiOn k (Set.Ioi 0) :=
    ((antitoneOn_expectedReward_klDiv_optimalPolicy r πref x).2 hr).2
  have hcont : ContinuousOn k (Set.Ioi 0) := fun b hb ↦
    (hasDerivAt_expectedReward_klDiv_optimalPolicy r πref x (β := b) hb).2.1.continuousAt
      |>.continuousWithinAt
  have hinf := tendsto_atTop r πref x
  have hzero := tendsto_nhdsGT r πref x
  -- every value lies in `(0, K)`
  have hpos : ∀ b, 0 < b → 0 < k b := fun b hb ↦
    lt_of_le_of_lt ENNReal.toReal_nonneg
      (hanti hb (show (0 : ℝ) < b + 1 by linarith) (by linarith))
  have hltK : ∀ b, 0 < b → k b < K := by
    intro b hb
    have hb2 : 0 < b / 2 := by linarith
    have hle : k (b / 2) ≤ K := by
      refine ge_of_tendsto hzero ?_
      filter_upwards [Ioo_mem_nhdsGT hb2] with c hc
      exact (hanti.antitoneOn) hc.1 hb2 hc.2.le
    exact lt_of_lt_of_le (hanti hb2 hb (by linarith)) hle
  have hK0 : 0 < K := (hpos 1 one_pos).trans (hltK 1 one_pos)
  -- every level in `(0, K)` is reached
  have hreach : ∀ κ ∈ Set.Ioo 0 K, ∃ β, 0 < β ∧ k β = κ := by
    rintro κ ⟨hκ0, hκK⟩
    obtain ⟨b₁, hb₁⟩ := (eventually_atTop.1 (hinf.eventually (gt_mem_nhds hκ0)))
    obtain ⟨a, ha0, hak⟩ : ∃ a, 0 < a ∧ κ < k a := by
      have h := (hzero.eventually (lt_mem_nhds hκK)).and self_mem_nhdsWithin
      obtain ⟨a, ha, ha0⟩ := h.exists
      exact ⟨a, ha0, ha⟩
    set b := max b₁ (a + 1) with hb
    have hab : a ≤ b := by
      have : a + 1 ≤ b := le_max_right _ _
      linarith
    have hkb : k b < κ := hb₁ b (le_max_left _ _)
    obtain ⟨c, hc, hkc⟩ := intermediate_value_Icc' hab
      (hcont.mono fun t ht ↦ show (0 : ℝ) < t from lt_of_lt_of_le ha0 ht.1) ⟨hkb.le, hak.le⟩
    exact ⟨c, lt_of_lt_of_le ha0 hc.1, hkc⟩
  refine ⟨hK0, ?_, fun κ hκ ↦ ?_⟩
  · ext v
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨hpos b hb, hltK b hb⟩
    · intro hv
      obtain ⟨β, hβ, hkβ⟩ := hreach v hv
      exact ⟨β, hβ, hkβ⟩
  · obtain ⟨β, hβ, hkβ⟩ := hreach κ hκ
    refine ⟨β, hβ, hkβ, fun β' hβ' hk' ↦ hanti.injOn hβ' hβ (hk'.trans hkβ.symm), fun π hπ ↦ ?_⟩
    refine constrained r πref x hβ.le π (hπ.trans ?_)
    rw [← hkβ]
    exact (ENNReal.ofReal_toReal (klDiv_optimalPolicy r πref x β).1).le

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- **Changing the coefficient by interpolating with the reference.** Let $X$ be a type of prompts,
$x \in X$, $Y$ a finite set of answers, $q = \pi_{\mathrm{ref}}(\cdot \mid x)$ a reference
distribution on $Y$ and $r(x, y)$ a reward. For a coefficient $b > 0$, the optimal policy of
KL-regularized reward maximization is
$\pi_b(y) = q(y)\, e^{r(x, y)/b} / \sum_{y'} q(y')\, e^{r(x, y')/b}$. For $\alpha > 0$ and
$\beta > 0$, the distribution proportional to $q^{1-\alpha} \pi_\beta^\alpha$ on the support of $q$
is the optimal policy for the coefficient $\beta/\alpha$: for every answer $y$ with $q(y) > 0$,
$$\pi_{\beta/\alpha}(y) = \frac{q(y)^{1-\alpha} \pi_\beta(y)^\alpha}
{\sum_{y' : q(y') > 0} q(y')^{1-\alpha} \pi_\beta(y')^\alpha}.$$
Interpolating the log-probabilities between the reference and $\pi_\beta$ ($\alpha < 1$) or
extrapolating them ($\alpha > 1$) thus gives the optimal policy for the same reward and the
coefficient $\beta/\alpha$.

Source: that the optimal policy for the coefficient $\beta/\alpha$ is proportional to $q^{1-\alpha}
\pi_\beta^\alpha$, which allows a model trained with $\beta$ to be realigned at decoding time, is
known: T. Liu, S. Guo, L. Bianco, D. Calandriello, Q. Berthet, F. Llinares, J. Hoffmann, L. Dixon,
M. Valko and M. Blondel, *Decoding-time Realignment of Language Models*, ICML 2024 (not read;
unverified). -/
theorem optimalPolicy_interpolation (r : X × Y → ℝ) (πref : X → PMF Y) (x : X) (β α : ℝ) :
    ∀ y, πref x y ≠ 0 → (optimalPolicy r πref (β / α) x y).toReal =
      (πref x y).toReal ^ (1 - α) * (optimalPolicy r πref β x y).toReal ^ α /
        ∑ y' with πref x y' ≠ 0,
          (πref x y').toReal ^ (1 - α) * (optimalPolicy r πref β x y').toReal ^ α :=
  interpolation r πref x β α

end Cslib.MachineLearning.KLCoefficientDial
