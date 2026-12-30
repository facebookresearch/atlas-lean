/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
public import MathlibExt.Analysis.SpecialFunctions.SoftmaxEntropy
import CSLibExt.MachineLearning.VerifiableRewards.NoisyVerifier
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.InformationTheory.TiltedInformationProjection
import MathlibExt.Probability.FiniteProbability

/-!
# Tuning again from the last policy weakens the KL penalty

A policy is often tuned to a reward with a penalty $\beta$ times its relative entropy to a reference
policy. In practice the tuning is repeated, each time with the last policy as the new reference, or
it is stopped after some steps without any penalty. What penalty to the first policy do these amount
to? The policy tuned from a reference $\mu$ with the reward $r$ and the coefficient $\beta$ gives
the answer $y$ the probability $\mu(y)\, e^{r(y)/\beta}/\sum_{y'} \mu(y')\, e^{r(y')/\beta}$; for
$\beta > 0$ it maximizes the expected reward minus $\beta$ times the relative entropy to $\mu$.
Rewards and references may depend on a prompt, and with $u/0 = 0$ the coefficient $0$ leaves the
reference unchanged.

## Results

* `roundsPolicy`: the policy after $t$ rounds, each tuned from the last policy with the reward $r_k$
  and the coefficient $\beta_k$.
* `roundsPolicy_eq`: after $t$ rounds the policy is tuned once from $\mu$ with the reward
  $\sum_{k<t} r_k/\beta_k$ and the coefficient $1$; for one reward, with the coefficient
  $(\sum_{k<t} 1/\beta_k)^{-1}$; for one reward and one coefficient $\beta$, with $\beta/t$; and
  then, for $\beta > 0$, the probability of the answers of largest reward among those of the
  reference tends to $1$. No condition is needed for the first three items.
* `softmax_naturalGradient`: if the logits change by $\eta(r - c_k)$ at each step, as in natural
  policy gradient on the expected reward, then after $t$ steps the softmax policy is tuned from the
  initial softmax policy with the coefficient $1/(\eta t)$.
* `policyGradient_leaves_path`: one step of plain policy gradient on the logits from the reference
  $(1/2, 1/3, 1/6)$ with the rewards $(1, 0, 0)$ lowers the two wrong answers by $\eta/6$ and
  $\eta/12$; for $\eta \ne 0$ the result is tuned with no coefficient, and for $\eta > 0$ a tuned
  policy with the same expected reward is strictly closer to the reference.

Restarting from the last checkpoint weakens the penalty: $t$ rounds with the coefficient $\beta$ are
one round with $\beta/t$, and for $\beta > 0$, with ever more rounds, the policy concentrates on the
best answers that the reference allows. Early stopping of natural policy gradient with a step
$\eta > 0$ is, for $t \ge 1$ steps, a KL penalty with the coefficient $1/(\eta t)$; plain policy
gradient need not be, as the example shows, and among the policies with the expected reward of a
tuned policy, the tuned one is the closest to the reference
(`InformationTheory.tilted_information_projection`). Nothing is claimed on approximate optimization,
sampled rewards, or a reference that is reset with other data.

## Implementation notes

The tuned policy is `KLRegularizedReward.optimalPolicy`, defined for every real coefficient; its law
is the exponential tilt of the law of the reference by $r/\beta$. Two tunings compose because the
exponents add, the identity that Mathlib's `MeasureTheory.tilted_tilted` states for
measures, and a tuning with the reward $s/b$ and the coefficient $1$ is a tuning with $s$ and $b$
(`VerifiableRewards.optimalPolicy_const_mul_add`). The limit in `roundsPolicy_eq` is the case of
finitely many answers of `InformationTheory.tilted_score_concentration`, proved here directly. The
strict comparison of divergences in the example comes from
`InformationTheory.tilted_information_projection`, and the gradient of the expected reward of a
softmax policy is `Real.hasFDerivAt_dotProduct_softmax`.

## References

* M. Tomar, L. Shani, Y. Efroni and M. Ghavamzadeh, *Mirror Descent Policy Optimization*, 2020 (not
  read; unverified)
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August
  16, 2024, Theorem 15.8(d) and Proposition 15.14 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.MovingReference

open MeasureTheory InformationTheory KLRegularizedReward Finset Filter Topology
open Real (softmax log exp dotL)
open MathlibExt.Probability.FiniteProbability (sum_toReal_eq_one)

variable {X Y : Type*} [Fintype Y]

omit [Fintype Y] in
-- Two probability mass functions with the same real values are equal.
private theorem pmf_ext {p q : PMF Y} (h : ∀ y, (p y).toReal = (q y).toReal) : p = q :=
  PMF.ext fun y =>
    (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 (h y)

-- The tilt by the zero reward is the reference.
private theorem optimalPolicy_zero (μ : X → PMF Y) (b : ℝ) :
    optimalPolicy (fun _ => 0) μ b = μ := by
  funext x
  refine pmf_ext fun y => ?_
  rw [optimalPolicy_toReal]
  simp only [zero_div, Real.exp_zero, mul_one, partitionFunction, sum_toReal_eq_one, div_one]

-- Tilting a tilt: the exponents add.
private theorem optimalPolicy_optimalPolicy (g s : X × Y → ℝ) (μ : X → PMF Y) (b : ℝ) :
    optimalPolicy s (optimalPolicy g μ 1) b = optimalPolicy (fun p => g p + s p / b) μ 1 := by
  funext x
  refine pmf_ext fun y => ?_
  have hZg := partitionFunction_pos g μ 1 x
  have hZ := partitionFunction_pos (fun p => g p + s p / b) μ 1 x
  set Zg := partitionFunction g μ 1 x with hZgdef
  have hπg : ∀ y, (optimalPolicy g μ 1 x y).toReal = (μ x y).toReal * exp (g (x, y)) / Zg :=
    fun y => by rw [optimalPolicy_toReal, div_one]
  have hZ' : partitionFunction s (optimalPolicy g μ 1) b x =
      partitionFunction (fun p => g p + s p / b) μ 1 x / Zg := by
    simp only [partitionFunction]
    rw [sum_div]
    refine sum_congr rfl fun y _ => ?_
    rw [hπg, div_one, Real.exp_add]
    ring
  rw [optimalPolicy_toReal s, hZ', hπg, optimalPolicy_toReal, div_one, Real.exp_add]
  field_simp

-- The law of a tuned policy is the exponential tilt of the law of the reference by `r(x, ·) / β`.
private theorem toMeasure_optimalPolicy [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (r : X × Y → ℝ) (μ : X → PMF Y) (β : ℝ) (x : X) :
    (optimalPolicy r μ β x).toMeasure = (μ x).toMeasure.tilted (fun y => r (x, y) / β) := by
  refine Measure.ext_of_singleton fun y => ?_
  have hZ := partitionFunction_pos r μ β x
  have hsum : ∑ a, (μ x a).toReal • exp (r (x, a) / β) = partitionFunction r μ β x := by
    simp only [smul_eq_mul, partitionFunction]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), tilted_apply,
    lintegral_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    PMF.integral_eq_sum, hsum, ← ENNReal.ofReal_toReal (PMF.apply_ne_top (optimalPolicy r μ β x) y),
    optimalPolicy_toReal]
  conv_rhs => rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (μ x) y)]
  rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZ.le)]
  congr 1
  ring

/-- **Tuning in rounds, each with the last policy as reference.** Let $X$ be a set of prompts and
$Y$ a finite set of answers. For a reward $s(x, y)$, a reference $\rho$, which gives each prompt $x$
a probability $\rho(\cdot \mid x)$ on $Y$, and a real coefficient $b$, the policy tuned from $\rho$
with the reward $s$ and the coefficient $b$ gives the answer $y$ to the prompt $x$ the probability
$\rho(y \mid x)\, e^{s(x, y)/b} / \sum_{y'} \rho(y' \mid x)\, e^{s(x, y')/b}$, with $u/0 = 0$, so
that the coefficient $0$ leaves $\rho$ unchanged; for $b > 0$ it is the policy that maximizes the
expected reward minus $b$ times the relative entropy to $\rho$. Given rewards $r_0, r_1, \dots$,
real coefficients $\beta_0, \beta_1, \dots$ and a reference $\mu$, the policy after $0$ rounds is
$\mu$, and the policy after $t + 1$ rounds is tuned from the policy after $t$ rounds with the reward
$r_t$ and the coefficient $\beta_t$.

Source: the iteration of mirror descent policy optimization, in which each policy is tuned with a
relative-entropy penalty to the last one, of M. Tomar, L. Shani, Y. Efroni and M. Ghavamzadeh,
*Mirror Descent Policy Optimization*, 2020 (not read; unverified); here with given rewards $r_t$ and
real coefficients $\beta_t$. -/
noncomputable def roundsPolicy (r : ℕ → X × Y → ℝ) (β : ℕ → ℝ) (μ : X → PMF Y) : ℕ → X → PMF Y
  | 0 => μ
  | t + 1 => optimalPolicy (r t) (roundsPolicy r β μ t) (β t)

open Classical in
/-- **Tuning in rounds, each with the last policy as reference, gives the policy tuned once with the
reward $\sum_k r_k/\beta_k$ and the coefficient $1$; for one reward the inverse coefficients add, so
that $t$ rounds with the coefficient $\beta$ are one round with $\beta/t$, and for $\beta > 0$ the
probability of the best answers of the reference tends to $1$.** Let $X$ be a set of prompts and $Y$
a finite set of answers. For a reward $s(x, y)$, a reference $\rho$, which gives each prompt $x$ a
probability $\rho(\cdot \mid x)$ on $Y$, and a real coefficient $b$, the policy tuned from $\rho$
with the reward $s$ and the coefficient $b$ gives the answer $y$ to the prompt $x$ the probability
$\rho(y \mid x)\, e^{s(x, y)/b} / \sum_{y'} \rho(y' \mid x)\, e^{s(x, y')/b}$, with $u/0 = 0$, so
that the coefficient $0$ leaves $\rho$ unchanged; for $b > 0$ it is the policy that maximizes the
expected reward minus $b$ times the relative entropy to $\rho$. Let $\mu$ be a reference and let
$\pi_t$ be the policy after $t$ rounds of tuning with the rewards $r_0, r_1, \dots$ and the real
coefficients $\beta_0, \beta_1, \dots$: $\pi_0 = \mu$, and $\pi_{t+1}$ is tuned from $\pi_t$ with
$r_t$ and $\beta_t$. Then:

1. $\pi_t$ is tuned from $\mu$ with the reward $\sum_{k < t} r_k/\beta_k$ and the coefficient $1$;
2. if every reward is the same reward $s$, then $\pi_t$ is tuned from $\mu$ with $s$ and the
   coefficient $(\sum_{k < t} 1/\beta_k)^{-1}$, with $1/0 = 0$;
3. if moreover every coefficient is the same real number $\beta$, then $\pi_t$ is tuned from $\mu$
   with $s$ and the coefficient $\beta/t$;
4. in that case, if $\beta > 0$, then for every prompt $x$ the probability under
   $\pi_t(\cdot \mid x)$ of the answers $y$ with $\mu(y \mid x) > 0$ and $s(x, y) \ge s(x, y')$ for
   every $y'$ with $\mu(y' \mid x) > 0$ tends to $1$ as $t \to \infty$.

For $t = 0$ the policy is $\mu$.

Source: item 4 is the case of finitely many answers of the concentration of exponential tilts on the
largest scores: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author
edition of August 16, 2024, Theorem 15.8(d), pp. 298–299 (the two tail limits for the law of a real
random variable) (not read; unverified). Derived here: items 1 to 3, with their proofs. -/
theorem roundsPolicy_eq (μ : X → PMF Y) :
    (∀ (r : ℕ → X × Y → ℝ) (β : ℕ → ℝ) (t : ℕ),
      roundsPolicy r β μ t = optimalPolicy (fun p => ∑ k ∈ range t, r k p / β k) μ 1) ∧
    (∀ (s : X × Y → ℝ) (β : ℕ → ℝ) (t : ℕ),
      roundsPolicy (fun _ => s) β μ t = optimalPolicy s μ (∑ k ∈ range t, (β k)⁻¹)⁻¹) ∧
    (∀ (s : X × Y → ℝ) (b : ℝ) (t : ℕ),
      roundsPolicy (fun _ => s) (fun _ => b) μ t = optimalPolicy s μ (b / t)) ∧
    ∀ (s : X × Y → ℝ) {b : ℝ}, 0 < b → ∀ x,
      Tendsto (fun t : ℕ => ∑ y ∈ univ.filter
          (fun y => μ x y ≠ 0 ∧ ∀ y', μ x y' ≠ 0 → s (x, y') ≤ s (x, y)),
        (roundsPolicy (fun _ => s) (fun _ => b) μ t x y).toReal) atTop (𝓝 1) := by
  -- the rounds in closed form
  have h1 : ∀ (r : ℕ → X × Y → ℝ) (β : ℕ → ℝ) (t : ℕ),
      roundsPolicy r β μ t = optimalPolicy (fun p => ∑ k ∈ range t, r k p / β k) μ 1 := by
    intro r β t
    induction t with
    | zero => simp only [range_zero, sum_empty]; exact (optimalPolicy_zero μ 1).symm
    | succ t ih =>
      rw [roundsPolicy, ih, optimalPolicy_optimalPolicy]
      congr 1
      funext p
      rw [sum_range_succ]
  -- one reward
  have h2 : ∀ (s : X × Y → ℝ) (β : ℕ → ℝ) (t : ℕ),
      roundsPolicy (fun _ => s) β μ t = optimalPolicy s μ (∑ k ∈ range t, (β k)⁻¹)⁻¹ := by
    intro s β t
    have e := VerifiableRewards.optimalPolicy_const_mul_add (∑ k ∈ range t, (β k)⁻¹) (fun _ => 0)
      s μ 1
    rw [one_div] at e
    rw [h1, ← e]
    congr 1
    funext p
    simp only [div_eq_mul_inv, ← mul_sum, add_zero]
    ring
  -- one reward and one coefficient
  have h3 : ∀ (s : X × Y → ℝ) (b : ℝ) (t : ℕ),
      roundsPolicy (fun _ => s) (fun _ => b) μ t = optimalPolicy s μ (b / t) := by
    intro s b t
    rw [h2]
    congr 1
    simp only [sum_const, card_range, nsmul_eq_mul, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  refine ⟨h1, h2, h3, fun s b hb x => ?_⟩
  -- an answer beaten by an answer of the reference loses its probability
  have hlim : ∀ y, ¬ (μ x y ≠ 0 ∧ ∀ y', μ x y' ≠ 0 → s (x, y') ≤ s (x, y)) →
      Tendsto (fun t : ℕ => (roundsPolicy (fun _ => s) (fun _ => b) μ t x y).toReal) atTop
        (𝓝 0) := by
    intro y hy
    simp only [h3]
    by_cases h0 : μ x y = 0
    · have : ∀ t : ℕ, (optimalPolicy s μ (b / t) x y).toReal = 0 := fun t => by
        rw [(optimalPolicy_eq_zero_iff s μ _ x y).2 h0, ENNReal.toReal_zero]
      simp only [this]
      exact tendsto_const_nhds
    obtain ⟨y', hy'0, hy'⟩ : ∃ y', μ x y' ≠ 0 ∧ s (x, y) < s (x, y') := by
      by_contra hc
      push Not at hc
      exact hy ⟨h0, fun y' h => hc y' h⟩
    have hw : 0 < (μ x y').toReal := ENNReal.toReal_pos hy'0 (PMF.apply_ne_top _ _)
    set a := s (x, y') - s (x, y) with ha
    have ha0 : 0 < a := by rw [ha]; linarith
    -- the bound `π_t(y) ≤ (μ(y) / μ(y')) e^{-a t / b}`
    have hbound : ∀ t : ℕ, (optimalPolicy s μ (b / t) x y).toReal ≤
        (μ x y).toReal / (μ x y').toReal * exp (-(a / b) * t) := by
      intro t
      rw [optimalPolicy_toReal]
      have hZ := partitionFunction_pos s μ (b / t) x
      have hle : (μ x y').toReal * exp (s (x, y') / (b / t)) ≤ partitionFunction s μ (b / t) x :=
        single_le_sum (f := fun y => (μ x y).toReal * exp (s (x, y) / (b / t)))
          (fun _ _ => by positivity) (mem_univ y')
      rw [div_le_iff₀ hZ]
      calc (μ x y).toReal * exp (s (x, y) / (b / t))
          = (μ x y).toReal / (μ x y').toReal * exp (-(a / b) * t) *
              ((μ x y').toReal * exp (s (x, y') / (b / t))) := by
            rw [div_div_eq_mul_div, div_div_eq_mul_div]
            have e : s (x, y) * t / b = -(a / b) * t + s (x, y') * t / b := by
              rw [ha]; field_simp; ring
            rw [e, Real.exp_add]
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
    refine squeeze_zero (fun t => ENNReal.toReal_nonneg) hbound ?_
    have : Tendsto (fun t : ℕ => exp (-(a / b) * t)) atTop (𝓝 0) := by
      have hab : 0 < a / b := div_pos ha0 hb
      exact Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hab))
    simpa using this.const_mul ((μ x y).toReal / (μ x y').toReal)
  -- the answers of largest reward keep the rest
  have hsum : ∀ t : ℕ, ∑ y ∈ univ.filter
      (fun y => μ x y ≠ 0 ∧ ∀ y', μ x y' ≠ 0 → s (x, y') ≤ s (x, y)),
        (roundsPolicy (fun _ => s) (fun _ => b) μ t x y).toReal =
      1 - ∑ y ∈ univ.filter
        (fun y => ¬ (μ x y ≠ 0 ∧ ∀ y', μ x y' ≠ 0 → s (x, y') ≤ s (x, y))),
          (roundsPolicy (fun _ => s) (fun _ => b) μ t x y).toReal := by
    intro t
    rw [← sum_toReal_eq_one (roundsPolicy (fun _ => s) (fun _ => b) μ t x),
      ← sum_filter_add_sum_filter_not univ
        (fun y => μ x y ≠ 0 ∧ ∀ y', μ x y' ≠ 0 → s (x, y') ≤ s (x, y))]
    ring
  simp only [hsum]
  have h0 := tendsto_finsetSum (univ.filter
    (fun y => ¬ (μ x y ≠ 0 ∧ ∀ y', μ x y' ≠ 0 → s (x, y') ≤ s (x, y))))
      (fun y hy => hlim y (mem_filter.1 hy).2)
  simpa using h0.const_sub 1

/-- **After $t$ steps of size $\eta$ of natural policy gradient on the logits, without penalty, the
softmax policy is the policy tuned from the initial one with the coefficient $1/(\eta t)$.** Let $Y$
be a finite set of answers. For a reward $s$ on $Y$, a probability $\rho$ on $Y$ and a real
coefficient $b$, the policy tuned from $\rho$ with the reward $s$ and the coefficient $b$ gives the
answer $y$ the probability $\rho(y)\, e^{s(y)/b} / \sum_{y'} \rho(y')\, e^{s(y')/b}$, with
$u/0 = 0$. For logits $z \in \mathbb{R}^Y$ the softmax policy is
$\mathrm{softmax}(z)(y) = e^{z(y)}/\sum_{y'} e^{z(y')}$. A step of size $\eta$ of natural policy
gradient on the expected reward of the reward $r$ changes the logits by $\eta(r - c)$ for some real
constant $c$. Let $z_0, z_1, \dots$ be logits with $z_{k+1} = z_k + \eta(r - c_k)$ for real numbers
$\eta$ and $c_k$, and let $\mu = \mathrm{softmax}(z_0)$. Then for every $t$, $\mathrm{softmax}(z_t)$
is the policy tuned from $\mu$ with the reward $r$ and the coefficient $1/(\eta t)$, with $1/0 = 0$.

For $t = 0$ or $\eta = 0$ both sides are $\mu$.

Source: derived here. -/
theorem softmax_naturalGradient {z : ℕ → Y → ℝ} {r : Y → ℝ} {η : ℝ}
    (hz : ∀ k, ∃ c : ℝ, ∀ y, z (k + 1) y = z k y + η * (r y - c)) {μ : PMF Y}
    (hμ : ∀ y, (μ y).toReal = softmax (z 0) y) (t : ℕ) (y : Y) :
    softmax (z t) y =
      (optimalPolicy (fun p : Unit × Y => r p.2) (fun _ => μ) (η * t)⁻¹ () y).toReal := by
  have : Nonempty Y := ⟨μ.support_nonempty.some⟩
  -- every step adds `η r` up to a constant
  have hc : ∀ t : ℕ, ∃ C : ℝ, ∀ y, z t y = z 0 y + η * t * r y + C := by
    intro t
    induction t with
    | zero => exact ⟨0, fun y => by simp⟩
    | succ t ih =>
      obtain ⟨C, hC⟩ := ih
      obtain ⟨c, hc⟩ := hz t
      refine ⟨C - η * c, fun y => ?_⟩
      rw [hc, hC]
      push_cast
      ring
  obtain ⟨C, hC⟩ := hc t
  have e : z t = fun y => (z 0 y + η * t * r y) + C := funext hC
  rw [e, Real.softmax_add_const, optimalPolicy_toReal]
  simp only [partitionFunction, hμ, Real.softmax]
  have hS := Real.sum_exp_pos (z 0)
  have hd : ∀ y, r y / (η * t)⁻¹ = η * t * r y := fun y => by rw [div_inv_eq_mul]; ring
  simp only [hd, Real.exp_add, div_mul_eq_mul_div, ← sum_div]
  field_simp

/-- **One step of plain policy gradient on the logits, from the reference $(1/2, 1/3, 1/6)$ with the
rewards $(1, 0, 0)$, gives a policy that is tuned with no coefficient for a step $\eta \ne 0$, and
for $\eta > 0$ some tuned policy has the same average reward and a smaller divergence.** Let $Y$ be
a finite set of answers. For a reward $s$ on $Y$, a probability $\rho$ on $Y$ and a real coefficient
$b$, the policy tuned from $\rho$ with the reward $s$ and the coefficient $b$ gives the answer $y$
the probability $\rho(y)\, e^{s(y)/b} / \sum_{y'} \rho(y')\, e^{s(y')/b}$, with $u/0 = 0$. Here
$\mathrm{KL}(p \| q) = \sum_y p(y) \log(p(y)/q(y))$ is the relative entropy, taken as a real number.
Let $\mu = (1/2, 1/3, 1/6)$ on three answers, $r = (1, 0, 0)$, $z = \log \mu$ the logits of $\mu$,
$J(w) = \sum_y r(y)\, \mathrm{softmax}(w)(y)$ the expected reward of the softmax policy with logits
$w$, $g = (1/4, -1/6, -1/12)$ and $\eta$ a real number. Then:

1. $J$ is differentiable at $z$ with gradient $g$;
2. the softmax policy of the logits $z + \eta g$ after one step of size $\eta$ is the policy $\pi'$
   tuned from $\mu$ with the reward $g$ and the coefficient $1/\eta$;
3. if $\eta \ne 0$, then $\pi'$ is not tuned from $\mu$ with the reward $r$ and any real coefficient
   $\beta$;
4. if $\eta > 0$, there is $\beta > 0$ such that the policy $\pi^\beta$ tuned from $\mu$ with $r$
   and $\beta$ has the expected reward of $\pi'$ and
   $\mathrm{KL}(\pi^\beta \| \mu) < \mathrm{KL}(\pi' \| \mu)$.

Source: the strict comparison of the divergences in item 4 is a case of the minimality of an
exponential tilt among the laws with the same mean score: Y. Polyanskiy and Y. Wu, *Information
Theory: From Coding to Learning*, author edition of August 16, 2024, Proposition 15.14, (15.33), p.
308 (not read; unverified). Derived here: items 1 to 3 and the existence of $\beta$ in item 4, with
their proofs. -/
theorem policyGradient_leaves_path
    {μ : PMF (Fin 3)} (hμ : ∀ y, (μ y).toReal = ![1 / 2, 1 / 3, 1 / 6] y) (η : ℝ) :
    HasFDerivAt (fun w => ![1, 0, 0] ⬝ᵥ softmax w) (dotL ![1 / 4, -1 / 6, -1 / 12])
      (fun y => log (μ y).toReal) ∧
    (∀ y, softmax ((fun y => log (μ y).toReal) + η • ![1 / 4, -1 / 6, -1 / 12]) y =
      (optimalPolicy (fun p : Unit × Fin 3 => ![1 / 4, -1 / 6, -1 / 12] p.2) (fun _ => μ) η⁻¹ ()
        y).toReal) ∧
    (η ≠ 0 → ∀ β : ℝ,
      optimalPolicy (fun p : Unit × Fin 3 => ![1 / 4, -1 / 6, -1 / 12] p.2) (fun _ => μ) η⁻¹ ≠
        optimalPolicy (fun p : Unit × Fin 3 => ![1, 0, 0] p.2) (fun _ => μ) β) ∧
    (0 < η → ∃ β > 0,
      ∑ y, (optimalPolicy (fun p : Unit × Fin 3 => ![1, 0, 0] p.2) (fun _ => μ) β () y).toReal *
          ![1, 0, 0] y =
        ∑ y, (optimalPolicy (fun p : Unit × Fin 3 => ![1 / 4, -1 / 6, -1 / 12] p.2)
          (fun _ => μ) η⁻¹ () y).toReal * ![1, 0, 0] y ∧
      (klDiv (optimalPolicy (fun p : Unit × Fin 3 => ![1, 0, 0] p.2) (fun _ => μ) β ()).toMeasure
          μ.toMeasure).toReal <
        (klDiv (optimalPolicy (fun p : Unit × Fin 3 => ![1 / 4, -1 / 6, -1 / 12] p.2)
          (fun _ => μ) η⁻¹ ()).toMeasure μ.toMeasure).toReal) := by
  -- the values of the reference
  have hv : ∀ y, 0 < (μ y).toReal := fun y => by rw [hμ]; fin_cases y <;> norm_num
  have hne : ∀ y, μ y ≠ 0 := fun y h => by
    have := hv y
    rw [h, ENNReal.toReal_zero] at this
    exact lt_irrefl _ this
  have h0 : (μ 0).toReal = 1 / 2 := by rw [hμ]; rfl
  have h1 : (μ 1).toReal = 1 / 3 := by rw [hμ]; rfl
  have h2 : (μ 2).toReal = 1 / 6 := by rw [hμ]; rfl
  set g : Fin 3 → ℝ := ![1 / 4, -1 / 6, -1 / 12] with hg
  set r : Fin 3 → ℝ := ![1, 0, 0] with hr
  set z : Fin 3 → ℝ := fun y => log (μ y).toReal with hz
  have hsm : ∀ y, softmax z y = (μ y).toReal := by
    intro y
    simp only [Real.softmax, hz, Real.exp_log (hv _), sum_toReal_eq_one, div_one]
  -- the gradient of the expected reward at the reference
  have ha : HasFDerivAt (fun w => r ⬝ᵥ softmax w) (dotL g) z := by
    refine (Real.hasFDerivAt_dotProduct_softmax r z).congr_fderiv ?_
    congr 1
    funext i
    fin_cases i <;> simp [hsm, dotProduct, Fin.sum_univ_three, h0, h1, h2, hr, hg] <;> norm_num
  -- the step is a tilt with the reward `g`
  have hb : ∀ y, softmax (z + η • g) y =
      (optimalPolicy (fun p : Unit × Fin 3 => g p.2) (fun _ => μ) η⁻¹ () y).toReal := by
    intro y
    rw [optimalPolicy_toReal]
    have hd : ∀ y, g y / η⁻¹ = η * g y := fun y => by rw [div_inv_eq_mul, mul_comm]
    simp only [Real.softmax, partitionFunction, hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Real.exp_add, Real.exp_log (hv _), hd]
  -- the probabilities of a tilt of the reference
  have hval : ∀ (f : Fin 3 → ℝ) (c : ℝ) (y : Fin 3),
      (optimalPolicy (fun p : Unit × Fin 3 => f p.2) (fun _ => μ) c () y).toReal =
        (μ y).toReal * exp (f y / c) /
          (1 / 2 * exp (f 0 / c) + 1 / 3 * exp (f 1 / c) + 1 / 6 * exp (f 2 / c)) := by
    intro f c y
    rw [optimalPolicy_toReal, partitionFunction, Fin.sum_univ_three, h0, h1, h2]
  -- the step does not give a tilt with the reward `r`
  have hc : η ≠ 0 → ∀ β : ℝ,
      optimalPolicy (fun p : Unit × Fin 3 => g p.2) (fun _ => μ) η⁻¹ ≠
        optimalPolicy (fun p : Unit × Fin 3 => r p.2) (fun _ => μ) β := by
    intro hη β h
    have e1 := congrArg (fun f => (f () 1).toReal) h
    have e2 := congrArg (fun f => (f () 2).toReal) h
    simp only [hval, h1, h2] at e1 e2
    set Z' := 1 / 2 * exp (g 0 / η⁻¹) + 1 / 3 * exp (g 1 / η⁻¹) + 1 / 6 * exp (g 2 / η⁻¹)
    set Z := 1 / 2 * exp (r 0 / β) + 1 / 3 * exp (r 1 / β) + 1 / 6 * exp (r 2 / β)
    have hZ' : 0 < Z' := by positivity
    have hZ : 0 < Z := by positivity
    have hr1 : r 1 = 0 := rfl
    have hr2 : r 2 = 0 := rfl
    rw [hr1, zero_div, Real.exp_zero] at e1
    rw [hr2, zero_div, Real.exp_zero] at e2
    rw [div_eq_div_iff hZ'.ne' hZ.ne'] at e1 e2
    have he : exp (g 1 / η⁻¹) * Z = exp (g 2 / η⁻¹) * Z := by linear_combination 3 * e1 - 6 * e2
    have he' := Real.exp_eq_exp.1 (mul_right_cancel₀ hZ.ne' he)
    have hg1 : g 1 = -1 / 6 := rfl
    have hg2 : g 2 = -1 / 12 := rfl
    rw [hg1, hg2, div_inv_eq_mul, div_inv_eq_mul] at he'
    exact hη (by linarith)
  refine ⟨ha, hb, hc, fun hη => ?_⟩
  -- the expected reward is the probability of the first answer
  have hE : ∀ q : PMF (Fin 3), ∑ y, (q y).toReal * r y = (q 0).toReal := fun q => by
    simp [hr, Fin.sum_univ_three]
  set π' := optimalPolicy (fun p : Unit × Fin 3 => g p.2) (fun _ => μ) η⁻¹ () with hπ'
  set p := (π' 0).toReal with hp
  have hA : 1 < exp (η / 4) := Real.one_lt_exp_iff.2 (by linarith)
  have hB : exp (-1 / 6 * η) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hC : exp (-1 / 12 * η) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hpv : p = 1 / 2 * exp (η / 4) /
      (1 / 2 * exp (η / 4) + 1 / 3 * exp (-1 / 6 * η) + 1 / 6 * exp (-1 / 12 * η)) := by
    rw [hp, hπ', hval, h0]
    have e0 : g 0 / η⁻¹ = η / 4 := by rw [div_inv_eq_mul]; simp [hg]; ring
    have e1 : g 1 / η⁻¹ = -1 / 6 * η := by rw [div_inv_eq_mul]; simp [hg]
    have e2 : g 2 / η⁻¹ = -1 / 12 * η := by rw [div_inv_eq_mul]; simp [hg]
    rw [e0, e1, e2]
  have hD : 0 < 1 / 2 * exp (η / 4) + 1 / 3 * exp (-1 / 6 * η) + 1 / 6 * exp (-1 / 12 * η) := by
    positivity
  have hp1 : p < 1 := by
    rw [hpv, div_lt_one hD]
    have := Real.exp_pos (-1 / 6 * η)
    have := Real.exp_pos (-1 / 12 * η)
    linarith
  have hp2 : 1 / 2 < p := by
    rw [hpv, lt_div_iff₀ hD]
    have := Real.exp_pos (-1 / 6 * η)
    have := Real.exp_pos (-1 / 12 * η)
    nlinarith
  -- the coefficient with the same expected reward
  set L := log (p / (1 - p)) with hL
  have hq : 1 < p / (1 - p) := by rw [one_lt_div (by linarith)]; linarith
  have hL0 : 0 < L := Real.log_pos hq
  have hexpL : exp L = p / (1 - p) := Real.exp_log (by linarith)
  refine ⟨L⁻¹, inv_pos.2 hL0, ?_⟩
  have hβ : (optimalPolicy (fun p : Unit × Fin 3 => r p.2) (fun _ => μ) L⁻¹ () 0).toReal = p := by
    rw [hval, h0]
    have e0 : r 0 / L⁻¹ = L := by rw [div_inv_eq_mul]; simp [hr]
    have e1 : r 1 / L⁻¹ = 0 := by simp [hr]
    have e2 : r 2 / L⁻¹ = 0 := by simp [hr]
    rw [e0, e1, e2, Real.exp_zero, hexpL]
    have : 1 - p ≠ 0 := by linarith
    field_simp
    ring
  have hrew : ∑ y, (optimalPolicy (fun p : Unit × Fin 3 => r p.2) (fun _ => μ) L⁻¹ () y).toReal *
      r y = ∑ y, (π' y).toReal * r y := by rw [hE, hE, hβ]
  refine ⟨hrew, ?_⟩
  -- the tilt is strictly closer to the reference, by the information projection theorem
  set πb := optimalPolicy (fun p : Unit × Fin 3 => r p.2) (fun _ => μ) L⁻¹ () with hπb
  have hT : πb.toMeasure = μ.toMeasure.tilted (fun y => r y / L⁻¹) :=
    toMeasure_optimalPolicy (fun p : Unit × Fin 3 => r p.2) (fun _ => μ) L⁻¹ ()
  have hbd : ∀ y, |r y / L⁻¹| ≤ ∑ y', |r y' / L⁻¹| := fun y =>
    single_le_sum (f := fun y' => |r y' / L⁻¹|) (fun _ _ => abs_nonneg _) (mem_univ y)
  have hmean : ∫ y, r y / L⁻¹ ∂π'.toMeasure =
      ∫ y, r y / L⁻¹ ∂(μ.toMeasure.tilted fun y => r y / L⁻¹) := by
    rw [← hT, PMF.integral_eq_sum, PMF.integral_eq_sum]
    simp only [smul_eq_mul, mul_div_assoc']
    rw [← sum_div, ← sum_div, hrew]
  obtain ⟨-, hle, hiff⟩ := tilted_information_projection μ.toMeasure π'.toMeasure
    (.of_discrete) hbd hmean
  rw [← hT] at hle hiff
  have hfin : klDiv π'.toMeasure μ.toMeasure ≠ ⊤ :=
    klDiv_ne_top (toMeasure_absolutelyContinuous fun y h => absurd h (hne y)) Integrable.of_finite
  have hne' : klDiv πb.toMeasure μ.toMeasure ≠ klDiv π'.toMeasure μ.toMeasure := fun heq => by
    have h := PMF.toMeasure_inj.1 (hiff.1 heq.symm)
    exact hc hη.ne' L⁻¹ (funext fun u => by cases u; exact h)
  exact (ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top hfin hle) hfin).2 (lt_of_le_of_ne hle hne')

end Cslib.MachineLearning.MovingReference
