/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.SoftmaxBanditGradients
import Mathlib.Topology.Algebra.Monoid

/-!
# Limits of exact and natural policy gradient for a tabular softmax policy with binary rewards

A problem has a finite set $Y$ of answers, some right (reward $1$) and some wrong (reward $0$). A
softmax policy with logits $\theta \in \mathbb{R}^Y$ answers $y$ with probability $\pi_\theta(y) =
e^{\theta(y)} / \sum_z e^{\theta(z)}$ and is right with probability $J(\theta) = \sum_y
\pi_\theta(y) r(y)$. Two exact updates of the logits, with a step $\eta$, are
compared:

* exact policy gradient, $\theta_{t+1}(y) = \theta_t(y) + \eta\, \pi_t(y) (r(y) - J_t)$, gradient
  ascent on $J$ in the logits;
* natural policy gradient, $\theta_{t+1}(y) = \theta_t(y) + \eta (r(y) - b_t)$, with a baseline
  $b_t$ (usually $J_t$).

The results:

* `pg_log_ratio` (no condition): under exact policy gradient, for two answers $a, c$ with the same
  reward, $\log(\pi_{t+1}(a)/\pi_{t+1}(c)) = \log(\pi_t(a)/\pi_t(c)) + \eta (r(a) - J_t) (\pi_t(a) -
  \pi_t(c))$. So for $\eta > 0$ the more likely of the two gains on the other when their reward is
  above $J_t$, and loses when it is below; for two right answers, with rewards in $\{0, 1\}$, it
  gains whenever $J_t < 1$.
* `pg_limit`: assume that $\eta > 0$, that the rewards lie in $\{0, 1\}$, that some answer is
  wrong, and that $a$ is a right answer with $\pi_0(y) \le \pi_0(a)$ for every right answer $y$.
  Let $M$ be the set of right answers $y$ with $\pi_0(y) = \pi_0(a)$. Then under exact policy
  gradient $\pi_t(y) \to 1 / |M|$ for $y \in M$ and $\pi_t(y) \to 0$ for every other answer:
  the limit is the uniform law on the right answers that were the most likely at the start,
  whatever the step and however close the other initial probabilities were. With a strict
  maximum, $M = \{a\}$ and $\pi_t(a) \to 1$: a single right answer is left.
* `npg_softmax` (no condition): under natural policy gradient, with any baselines (which may
  depend on the step and on the logits), $\pi_t$ is the softmax of $\theta_0 + t \eta r$, so two
  answers with the same reward keep the ratio of their probabilities.
* `npg_limit`: if $\eta > 0$, the rewards lie in $\{0, 1\}$ and some answer is right, then under
  natural policy gradient with any baselines, $\pi_t(y) \to \pi_0(y) / J(\theta_0)$ for every
  right answer and $\pi_t(y) \to 0$ for every wrong one: the limit is the initial policy
  conditioned on a right answer.

With both right and wrong answers and a positive constant step, both methods drive the probability
of success to $1$, but their limiting distributions on the right answers can differ. These
statements concern one problem, a tabular softmax policy (one logit per answer), exact updates
(expected gradients) and no regularization; sampled gradients, parameters shared across problems and
regularized objectives are not treated.

## Implementation notes

Under the assumptions of `pg_limit`, exact policy gradient increases the logits of right answers and
decreases those of wrong answers, so $J_t$ increases. Writing $u_t = 1 - J_t$ for the probability of
a wrong answer, each step multiplies the odds $u_t / J_t$ by at least $e^{-2 \eta u_t}$, so $\sum_t
u_t = \infty$: a finite sum would keep the odds, hence $u_t$, away from $0$. By induction the gap
$\theta_t(a) - \theta_t(y)$ to every right answer never shrinks, so $a$ is a most likely right
answer and $\pi_t(a) \ge J_t / |Y| \ge J_0 / |Y|$; the gap to an answer of $M$ stays $0$, since two
answers with the same reward and the same logit receive the same update. Every other gap grows by at
least a constant times $\eta u_t$ per step, for right and for wrong answers $y$, so it tends to
infinity, and $\pi_t(a) = 1 / \sum_z e^{\theta_t(z) - \theta_t(a)} \to 1 / |M|$. Under natural
policy gradient the baselines only add a constant to all the logits, which leaves the softmax
unchanged. The probabilities and the objective are the softmax and the unregularized objective of
softmax bandits.

## References

* J. Mei, C. Xiao, Cs. Szepesvári and D. Schuurmans, *On the Global Convergence Rates of Softmax
  Policy Gradient Methods*, ICML 2020 (not read; unverified).
* G. Cui et al., *The Entropy Mechanism of Reinforcement Learning for Reasoning Language Models*,
  preprint, 2025 (not read; unverified).
* S. M. Kakade, *A Natural Policy Gradient*, Advances in Neural Information Processing Systems 14,
  2001 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.SingleRightAnswer

open Real Finset Filter Topology
open Cslib.MachineLearning.SoftmaxBandit (objective)

variable {Y : Type*} [Fintype Y]

/-- **Exact policy gradient on the logits of a softmax policy.** For a finite set $Y$ of answers, a
reward $r : Y \to \mathbb R$, initial logits $\theta_0 \in \mathbb R^Y$ and a step $\eta \in \mathbb
R$, let $\pi_\theta(y) = e^{\theta(y)} / \sum_z e^{\theta(z)}$ and $J(\theta) = \sum_y \pi_\theta(y)
r(y)$; the logits $\theta_t$ are given by $\theta_{t+1}(y) = \theta_t(y) + \eta\, \pi_{\theta_t}(y)
\bigl(r(y) - J(\theta_t)\bigr)$.

Source: the exact softmax policy gradient on the logits studied by J. Mei, C. Xiao, Cs. Szepesvári
and D. Schuurmans, *On the Global Convergence Rates of Softmax Policy Gradient Methods*, ICML 2020
(not read; unverified). -/
noncomputable def pg (η : ℝ) (r θ₀ : Y → ℝ) : ℕ → Y → ℝ
  | 0 => θ₀
  | t + 1 => fun y => pg η r θ₀ t y + η * SoftmaxBandit.gradient 0 r (pg η r θ₀ t) y

/-- **Natural policy gradient on the logits of a softmax policy, with baselines.** For a finite set
$Y$ of answers, a reward $r : Y \to \mathbb R$, initial logits $\theta_0 \in \mathbb R^Y$, a step
$\eta \in \mathbb R$ and real functions $b_t$ of the logits, the baselines, the logits $\theta_t$
are given by $\theta_{t+1}(y) = \theta_t(y) + \eta \bigl(r(y) - b_t(\theta_t)\bigr)$.

Source: the natural policy gradient of S. M. Kakade, *A Natural Policy Gradient*, Advances in Neural
Information Processing Systems 14, 2001 (not read; unverified); written here for a tabular softmax
policy on one problem, with baselines. -/
noncomputable def npg (η : ℝ) (r θ₀ : Y → ℝ) (b : ℕ → (Y → ℝ) → ℝ) : ℕ → Y → ℝ
  | 0 => θ₀
  | t + 1 => fun y => npg η r θ₀ b t y + η * (r y - b t (npg η r θ₀ b t))

/-! ### Basic facts -/

-- The unregularized objective is the probability-weighted reward.
private lemma objective_zero (r θ : Y → ℝ) : objective 0 r θ = ∑ y, softmax θ y * r y := by
  simp [objective, SoftmaxBandit.regularizedValue]

-- One step of the exact policy gradient.
private lemma pg_succ (η : ℝ) (r θ₀ : Y → ℝ) (t : ℕ) (y : Y) :
    pg η r θ₀ (t + 1) y = pg η r θ₀ t y +
      η * (softmax (pg η r θ₀ t) y * (r y - objective 0 r (pg η r θ₀ t))) := by
  simp [pg, SoftmaxBandit.gradient]

-- The ratio of two softmax probabilities is the exponential of the difference of logits.
private lemma softmax_div (θ : Y → ℝ) (a c : Y) :
    softmax θ a / softmax θ c = exp (θ a - θ c) := by
  have : Nonempty Y := ⟨a⟩
  have hS := sum_exp_pos θ
  simp only [softmax]
  rw [div_div_div_cancel_right₀ hS.ne', exp_sub]

/-- **How exact policy gradient changes the ratio of two equally rewarded answers.**
Let $Y$ be a finite set of answers, $r : Y \to \mathbb{R}$ a reward,
$\theta_0 \in \mathbb{R}^Y$ initial logits and $\eta \in \mathbb{R}$ a step. For logits
$\theta$ let $\pi_\theta(y) = e^{\theta(y)} / \sum_z e^{\theta(z)}$ and
$J(\theta) = \sum_y \pi_\theta(y) r(y)$. Exact policy gradient sets
$$\theta_{t+1}(y) = \theta_t(y) + \eta\, \pi_{\theta_t}(y) \bigl(r(y) - J(\theta_t)\bigr);$$
write $\pi_t = \pi_{\theta_t}$ and $J_t = J(\theta_t)$.
For every $t \ge 0$ and any two answers $a, c$ with $r(a) = r(c)$,
$$\log \frac{\pi_{t+1}(a)}{\pi_{t+1}(c)} = \log \frac{\pi_t(a)}{\pi_t(c)} +
  \eta \bigl(r(a) - J_t\bigr) \bigl(\pi_t(a) - \pi_t(c)\bigr).$$
So for $\eta > 0$ the more likely of the two gains on the other when their reward is above $J_t$,
and loses when it is below.

Source: Derived here from the softmax policy gradient update studied by J. Mei, C. Xiao, Cs.
Szepesvári and D. Schuurmans, *On the Global Convergence Rates of Softmax Policy Gradient Methods*,
ICML 2020 (not read; unverified). -/
theorem pg_log_ratio (η : ℝ) (r θ₀ : Y → ℝ) (t : ℕ) {a c : Y} (hac : r a = r c) :
    Real.log (softmax (pg η r θ₀ (t + 1)) a / softmax (pg η r θ₀ (t + 1)) c) =
      Real.log (softmax (pg η r θ₀ t) a / softmax (pg η r θ₀ t) c) +
        η * (r a - objective 0 r (pg η r θ₀ t)) *
          (softmax (pg η r θ₀ t) a - softmax (pg η r θ₀ t) c) := by
  rw [softmax_div, softmax_div, Real.log_exp, Real.log_exp, pg_succ, pg_succ, hac]
  ring

/-! ### Natural policy gradient -/

omit [Fintype Y] in
-- The logits of natural policy gradient in closed form.
private lemma npg_eq (η : ℝ) (r θ₀ : Y → ℝ) (b : ℕ → (Y → ℝ) → ℝ) (t : ℕ) (y : Y) :
    npg η r θ₀ b t y = θ₀ y + t * η * r y - η * ∑ s ∈ range t, b s (npg η r θ₀ b s) := by
  induction t with
  | zero => simp [npg]
  | succ t ih =>
    simp only [npg] at ih ⊢
    rw [ih, sum_range_succ]
    push_cast
    ring

/-- **The softmax policy under natural policy gradient is independent of the baseline.** Let $Y$ be
a finite set of answers, $r : Y \to \mathbb{R}$ a reward, $\theta_0 \in \mathbb{R}^Y$ initial
logits, $\eta \in \mathbb{R}$ a step, and $b_t$, for $t \ge 0$, real functions of the logits (the
baselines). For logits $\theta$ let $\pi_\theta(y) = e^{\theta(y)} / \sum_z e^{\theta(z)}$. Natural
policy gradient sets $$\theta_{t+1}(y) = \theta_t(y) + \eta \bigl(r(y) - b_t(\theta_t)\bigr);$$
write $\pi_t = \pi_{\theta_t}$. Then for every $t \ge 0$:

1. $\pi_t$ is the softmax of the logits $y \mapsto \theta_0(y) + t \eta\, r(y)$;
2. $\pi_t(a) / \pi_t(c) = \pi_0(a) / \pi_0(c)$ for any two answers $a, c$ with $r(a) = r(c)$.

Source: Derived here for the stated iteration with arbitrary scalar baselines. For convergence rates
in value of ordinary softmax policy gradient, see J. Mei, C. Xiao, Cs. Szepesvári and D. Schuurmans,
*On the Global Convergence Rates of Softmax Policy Gradient Methods*, ICML 2020 (not read;
unverified). -/
theorem npg_softmax (η : ℝ) (r θ₀ : Y → ℝ) (b : ℕ → (Y → ℝ) → ℝ) (t : ℕ) :
    softmax (npg η r θ₀ b t) = softmax (fun y => θ₀ y + t * η * r y) ∧
    ∀ a c, r a = r c → softmax (npg η r θ₀ b t) a / softmax (npg η r θ₀ b t) c =
      softmax θ₀ a / softmax θ₀ c := by
  have h1 : softmax (npg η r θ₀ b t) = softmax (fun y => θ₀ y + t * η * r y) := by
    funext y
    have e : npg η r θ₀ b t = fun z => (θ₀ z + t * η * r z) +
        -(η * ∑ s ∈ range t, b s (npg η r θ₀ b s)) := by
      funext z
      rw [npg_eq]
      ring
    rw [e, softmax_add_const]
  refine ⟨h1, fun a c hac => ?_⟩
  rw [h1, softmax_div, softmax_div, hac]
  congr 1
  ring

/-- **Limit of natural policy gradient for a softmax policy with binary rewards, a right answer and
a positive constant step.** Let $Y$ be a finite set of answers, $r : Y \to \mathbb{R}$ a reward,
$\theta_0 \in \mathbb{R}^Y$ initial logits, $\eta \in \mathbb{R}$ a step, and $b_t$, for $t \ge 0$,
real functions of the logits (the baselines). For logits $\theta$ let $\pi_\theta(y) = e^{\theta(y)}
/ \sum_z e^{\theta(z)}$. Natural policy gradient sets $$\theta_{t+1}(y) = \theta_t(y) + \eta
\bigl(r(y) - b_t(\theta_t)\bigr);$$ write $\pi_t = \pi_{\theta_t}$. Assume that $\eta > 0$, that
$r(y) \in \{0, 1\}$ for every $y$ and that $r(y) = 1$ for some $y$, and let $J_0 = \sum_y \pi_0(y)
r(y)$. Then for every answer $y$, as $t \to \infty$, $\pi_t(y) \to \pi_0(y) / J_0$ if $r(y) = 1$,
and $\pi_t(y) \to 0$ if $r(y) = 0$.

Source: Derived here for binary rewards and arbitrary scalar baselines. G. Cui et al., *The Entropy
Mechanism of Reinforcement Learning for Reasoning Language Models*, preprint, 2025 (not read;
unverified), study policy entropy in language-model reinforcement learning. -/
theorem npg_limit {η : ℝ} (hη : 0 < η) {r θ₀ : Y → ℝ} (hr : ∀ y, r y = 0 ∨ r y = 1)
    (hright : ∃ y, r y = 1) (b : ℕ → (Y → ℝ) → ℝ) (y : Y) :
    Tendsto (fun t => softmax (npg η r θ₀ b t) y) atTop
      (𝓝 (if r y = 1 then softmax θ₀ y / objective 0 r θ₀ else 0)) := by
  have : Nonempty Y := ⟨y⟩
  -- The factor `exp (t η (r z - 1))` is `1` on the right answers and tends to `0` on the others.
  set g : ℕ → Y → ℝ := fun t z => exp (t * η * (r z - 1)) with hg
  have hlim : ∀ z, Tendsto (fun t => g t z) atTop (𝓝 (if r z = 1 then 1 else 0)) := by
    intro z
    rcases hr z with h0 | h1
    · simp only [hg, h0, zero_sub, mul_neg, mul_one, zero_ne_one, ↓reduceIte]
      exact tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.atTop_mul_const hη tendsto_natCast_atTop_atTop)
    · simp only [hg, h1, ↓reduceIte, sub_self, mul_zero, exp_zero]
      exact tendsto_const_nhds
  -- The policy as a ratio of weighted sums.
  have hform : ∀ t, softmax (npg η r θ₀ b t) y =
      exp (θ₀ y) * g t y / ∑ z, exp (θ₀ z) * g t z := by
    intro t
    rw [(npg_softmax η r θ₀ b t).1]
    have e : (fun z => θ₀ z + t * η * r z) = fun z => (θ₀ z + t * η * (r z - 1)) + t * η := by
      funext z
      ring
    rw [e, softmax_add_const]
    simp only [softmax, hg, exp_add]
  simp only [hform]
  have hden : 0 < ∑ z, exp (θ₀ z) * (if r z = 1 then 1 else 0) := by
    obtain ⟨a, ha⟩ := hright
    refine lt_of_lt_of_le (by simpa [ha] using exp_pos (θ₀ a)) (single_le_sum (f := fun z =>
      exp (θ₀ z) * (if r z = 1 then (1 : ℝ) else 0)) (fun z _ => by positivity) (mem_univ a))
  have hT := ((tendsto_const_nhds (x := exp (θ₀ y))).mul (hlim y)).div
    (tendsto_finsetSum _ fun z _ => (tendsto_const_nhds (x := exp (θ₀ z))).mul (hlim z))
    hden.ne'
  convert hT using 2
  -- The limit is the initial law conditioned on a right answer.
  have hS := sum_exp_pos θ₀
  have hJ : objective 0 r θ₀ = (∑ z, exp (θ₀ z) * (if r z = 1 then 1 else 0)) /
      ∑ z, exp (θ₀ z) := by
    rw [objective_zero, sum_div]
    refine sum_congr rfl fun z _ => ?_
    rcases hr z with h0 | h1
    · simp [h0, softmax]
    · simp [h1, softmax]
  split_ifs with h
  · rw [hJ, softmax, mul_one, div_div_div_cancel_right₀ hS.ne']
  · rw [mul_zero, zero_div]

/-! ### Exact policy gradient: masses of the right and the wrong answers -/

-- The unnormalized mass `∑ y, e^{θ(y)} r(y)` of the right answers.
private noncomputable def rmass (r θ : Y → ℝ) : ℝ := ∑ y, exp (θ y) * r y

-- The unnormalized mass `∑ y, e^{θ(y)} (1 - r(y))` of the wrong answers.
private noncomputable def wmass (r θ : Y → ℝ) : ℝ := ∑ y, exp (θ y) * (1 - r y)

-- The two masses add up to the normalizer.
private lemma rmass_add_wmass (r θ : Y → ℝ) : rmass r θ + wmass r θ = ∑ y, exp (θ y) := by
  rw [rmass, wmass, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by ring

-- The probability of a right answer is the normalized right mass.
private lemma objective_eq (r θ : Y → ℝ) : objective 0 r θ = rmass r θ / ∑ y, exp (θ y) := by
  rw [objective_zero, rmass, sum_div]
  exact sum_congr rfl fun y _ => by rw [softmax]; ring

-- The probability of a wrong answer is the normalized wrong mass.
private lemma one_sub_objective [Nonempty Y] (r θ : Y → ℝ) :
    1 - objective 0 r θ = wmass r θ / ∑ y, exp (θ y) := by
  have hS := sum_exp_pos θ
  rw [objective_eq, ← rmass_add_wmass r θ]
  have : rmass r θ + wmass r θ ≠ 0 := by rw [rmass_add_wmass]; exact hS.ne'
  field_simp
  ring

-- With rewards in `{0, 1}` the masses are nonnegative.
private lemma mass_nonneg {r : Y → ℝ} (hr : ∀ y, r y = 0 ∨ r y = 1) (θ : Y → ℝ) :
    0 ≤ rmass r θ ∧ 0 ≤ wmass r θ := by
  constructor <;> refine sum_nonneg fun y _ => mul_nonneg (exp_pos _).le ?_ <;>
    rcases hr y with h | h <;> rw [h] <;> norm_num

-- With rewards in `{0, 1}`, the probability of a right answer lies in `[0, 1]`, and every wrong
-- answer has probability at most that of the wrong answers.
private lemma objective_bounds [Nonempty Y] {r : Y → ℝ} (hr : ∀ y, r y = 0 ∨ r y = 1)
    (θ : Y → ℝ) :
    0 ≤ objective 0 r θ ∧ objective 0 r θ ≤ 1 ∧
      ∀ y, r y = 0 → softmax θ y ≤ 1 - objective 0 r θ := by
  have hS := sum_exp_pos θ
  obtain ⟨hR, hW⟩ := mass_nonneg hr θ
  refine ⟨by rw [objective_eq]; positivity, ?_, fun y hy => ?_⟩
  · have := one_sub_objective r θ
    have : 0 ≤ 1 - objective 0 r θ := by rw [this]; positivity
    linarith
  · rw [one_sub_objective, softmax]
    refine div_le_div_of_nonneg_right ?_ hS.le
    have := single_le_sum (f := fun z => exp (θ z) * (1 - r z))
      (fun z _ => mul_nonneg (exp_pos _).le (by rcases hr z with h | h <;> rw [h] <;> norm_num))
      (mem_univ y)
    simp only [hy, sub_zero, mul_one] at this
    exact this

-- One step of the exact policy gradient moves the masses by at most a factor `e^{η u}`, with
-- `u = 1 - J(θ)`: up for the right answers and down for the wrong ones.
private lemma step_bounds [Nonempty Y] {η : ℝ} (hη : 0 ≤ η) {r : Y → ℝ}
    (hr : ∀ y, r y = 0 ∨ r y = 1) (θ : Y → ℝ) :
    rmass r θ ≤ rmass r (fun y => θ y + η * (softmax θ y * (r y - objective 0 r θ))) ∧
    wmass r (fun y => θ y + η * (softmax θ y * (r y - objective 0 r θ))) ≤ wmass r θ ∧
    rmass r (fun y => θ y + η * (softmax θ y * (r y - objective 0 r θ))) ≤
      exp (η * (1 - objective 0 r θ)) * rmass r θ ∧
    exp (-(η * (1 - objective 0 r θ))) * wmass r θ ≤
      wmass r (fun y => θ y + η * (softmax θ y * (r y - objective 0 r θ))) := by
  obtain ⟨hJ0, hJ1, hwr⟩ := objective_bounds hr θ
  set J := objective 0 r θ with hJ
  have hπ0 : ∀ y, 0 ≤ softmax θ y := fun y => (softmax_pos θ y).le
  have hπ1 : ∀ y, softmax θ y ≤ 1 := fun y => by
    have := single_le_sum (f := fun z => softmax θ z) (fun z _ => hπ0 z) (mem_univ y)
    rwa [sum_softmax] at this
  have hu : 0 ≤ 1 - J := by linarith
  -- The moves of the logits.
  have hright : ∀ y, r y = 1 → 0 ≤ η * (softmax θ y * (r y - J)) ∧
      η * (softmax θ y * (r y - J)) ≤ η * (1 - J) := fun y h => by
    rw [h]
    exact ⟨mul_nonneg hη (mul_nonneg (hπ0 y) hu), mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hu (hπ1 y)) hη⟩
  have hwrong : ∀ y, r y = 0 → η * (softmax θ y * (r y - J)) ≤ 0 ∧
      -(η * (1 - J)) ≤ η * (softmax θ y * (r y - J)) := fun y h => by
    rw [h, zero_sub, mul_neg, mul_neg]
    refine ⟨neg_nonpos.2 (mul_nonneg hη (mul_nonneg (hπ0 y) hJ0)), neg_le_neg ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ hη
    exact (mul_le_of_le_one_right (hπ0 y) hJ1).trans (hwr y h)
  refine ⟨sum_le_sum fun y _ => ?_, sum_le_sum fun y _ => ?_, ?_, ?_⟩
  · dsimp only
    rcases hr y with h | h
    · simp [h]
    · have := hright y h
      rw [h] at this
      rw [h, mul_one, mul_one]
      exact exp_le_exp.2 (by linarith)
  · dsimp only
    rcases hr y with h | h
    · have := hwrong y h
      rw [h] at this
      rw [h, sub_zero, mul_one, mul_one]
      exact exp_le_exp.2 (by linarith)
    · simp [h]
  · rw [rmass, rmass, mul_sum]
    refine sum_le_sum fun y _ => ?_
    rcases hr y with h | h
    · simp [h]
    · have := hright y h
      rw [h] at this
      rw [h, mul_one, mul_one, ← exp_add]
      exact exp_le_exp.2 (by linarith)
  · rw [wmass, wmass, mul_sum]
    refine sum_le_sum fun y _ => ?_
    rcases hr y with h | h
    · have := hwrong y h
      rw [h] at this
      rw [h, sub_zero, mul_one, mul_one, ← exp_add]
      exact exp_le_exp.2 (by linarith)
    · simp [h]

/-! ### Exact policy gradient: the trajectory -/

section Trajectory

-- The logits of the next step, as a function.
private lemma pg_succ_eq (η : ℝ) (r θ₀ : Y → ℝ) (t : ℕ) :
    pg η r θ₀ (t + 1) = fun y => pg η r θ₀ t y +
      η * (softmax (pg η r θ₀ t) y * (r y - objective 0 r (pg η r θ₀ t))) :=
  funext (pg_succ η r θ₀ t)

-- With a right answer, the right mass is positive.
private lemma rmass_pos {r : Y → ℝ} (hr : ∀ y, r y = 0 ∨ r y = 1) (hright : ∃ y, r y = 1)
    (θ : Y → ℝ) :
    0 < rmass r θ := by
  obtain ⟨a, ha⟩ := hright
  refine lt_of_lt_of_le (by simpa [ha] using exp_pos (θ a)) (single_le_sum (f := fun z =>
    exp (θ z) * r z) (fun z _ => mul_nonneg (exp_pos _).le ?_) (mem_univ a))
  rcases hr z with h | h <;> simp [h]

-- With a wrong answer, the wrong mass is positive.
private lemma wmass_pos {r : Y → ℝ} (hr : ∀ y, r y = 0 ∨ r y = 1) (hwrong : ∃ y, r y = 0)
    (θ : Y → ℝ) :
    0 < wmass r θ := by
  obtain ⟨a, ha⟩ := hwrong
  refine lt_of_lt_of_le (by simpa [ha] using exp_pos (θ a)) (single_le_sum (f := fun z =>
    exp (θ z) * (1 - r z)) (fun z _ => mul_nonneg (exp_pos _).le ?_) (mem_univ a))
  rcases hr z with h | h <;> simp [h]

variable [Nonempty Y] {η : ℝ} {r θ₀ : Y → ℝ}

-- The probability `u_t = 1 - J_t` of a wrong answer along the exact policy gradient.
private noncomputable def gap (η : ℝ) (r θ₀ : Y → ℝ) (t : ℕ) : ℝ :=
  1 - objective 0 r (pg η r θ₀ t)

-- The probability of a right answer never decreases.
private lemma objective_pg_mono (hη : 0 ≤ η) (hr : ∀ y, r y = 0 ∨ r y = 1) :
    Monotone fun t => objective 0 r (pg η r θ₀ t) := by
  refine monotone_nat_of_le_succ fun t => ?_
  obtain ⟨h1, h2, -, -⟩ := step_bounds hη hr (pg η r θ₀ t)
  rw [← pg_succ_eq] at h1 h2
  obtain ⟨hR, hW⟩ := mass_nonneg hr (pg η r θ₀ t)
  obtain ⟨hR', hW'⟩ := mass_nonneg hr (pg η r θ₀ (t + 1))
  have hS := sum_exp_pos (pg η r θ₀ t)
  have hS' := sum_exp_pos (pg η r θ₀ (t + 1))
  simp only [objective_eq]
  rw [← rmass_add_wmass r] at hS hS' ⊢
  rw [← rmass_add_wmass r, div_le_div_iff₀ hS hS']
  nlinarith

-- The odds of a wrong answer shrink by at most `e^{-2 η u_t}` per step.
private lemma odds_pg (hη : 0 ≤ η) (hr : ∀ y, r y = 0 ∨ r y = 1) (hright : ∃ y, r y = 1)
    (t : ℕ) : wmass r θ₀ / rmass r θ₀ * exp (-(2 * η * ∑ s ∈ range t, gap η r θ₀ s)) ≤
      wmass r (pg η r θ₀ t) / rmass r (pg η r θ₀ t) := by
  induction t with
  | zero => simp [pg]
  | succ t ih =>
    obtain ⟨-, -, h3, h4⟩ := step_bounds hη hr (pg η r θ₀ t)
    rw [← pg_succ_eq] at h3 h4
    have hR := rmass_pos hr hright (pg η r θ₀ t)
    have hR' := rmass_pos hr hright (pg η r θ₀ (t + 1))
    have hW := (mass_nonneg hr (pg η r θ₀ t)).2
    set u := 1 - objective 0 r (pg η r θ₀ t) with hu
    have hstep : wmass r (pg η r θ₀ t) / rmass r (pg η r θ₀ t) * exp (-(2 * η * u)) ≤
        wmass r (pg η r θ₀ (t + 1)) / rmass r (pg η r θ₀ (t + 1)) := by
      calc wmass r (pg η r θ₀ t) / rmass r (pg η r θ₀ t) * exp (-(2 * η * u))
          = exp (-(η * u)) * wmass r (pg η r θ₀ t) /
              (exp (η * u) * rmass r (pg η r θ₀ t)) := by
            rw [show -(2 * η * u) = -(η * u) + -(η * u) by ring, exp_add, exp_neg (η * u)]
            field_simp
        _ ≤ _ := div_le_div₀ (mass_nonneg hr (pg η r θ₀ (t + 1))).2 h4 hR' h3
    calc wmass r θ₀ / rmass r θ₀ * exp (-(2 * η * ∑ s ∈ range (t + 1), gap η r θ₀ s))
        = wmass r θ₀ / rmass r θ₀ * exp (-(2 * η * ∑ s ∈ range t, gap η r θ₀ s)) *
            exp (-(2 * η * u)) := by
          have e : -(2 * η * ∑ s ∈ range (t + 1), gap η r θ₀ s) =
              -(2 * η * ∑ s ∈ range t, gap η r θ₀ s) + -(2 * η * u) := by
            rw [sum_range_succ]
            simp only [gap, hu]
            ring
          rw [e, exp_add]
          ring
      _ ≤ wmass r (pg η r θ₀ t) / rmass r (pg η r θ₀ t) * exp (-(2 * η * u)) :=
          mul_le_mul_of_nonneg_right ih (exp_pos _).le
      _ ≤ _ := hstep

-- The probabilities of a wrong answer are not summable: their partial sums tend to infinity.
private lemma tendsto_sum_gap (hη : 0 ≤ η) (hr : ∀ y, r y = 0 ∨ r y = 1)
    (hright : ∃ y, r y = 1) (hwrong : ∃ y, r y = 0) :
    Tendsto (fun t => ∑ s ∈ range t, gap η r θ₀ s) atTop atTop := by
  have hgap0 : ∀ t, 0 ≤ gap η r θ₀ t := fun t => by
    have := (objective_bounds hr (pg η r θ₀ t)).2.1
    simp only [gap]
    linarith
  refine tendsto_atTop_atTop_of_monotone (monotone_nat_of_le_succ fun t => by
    rw [sum_range_succ]; linarith [hgap0 t]) fun M => ?_
  by_contra hM
  simp only [not_exists, not_le] at hM
  -- If the partial sums stayed below `M`, the odds would stay above `κ > 0`.
  set κ := wmass r θ₀ / rmass r θ₀ * exp (-(2 * η * M)) with hκ
  have hκ0 : 0 < κ :=
    mul_pos (div_pos (wmass_pos hr hwrong θ₀) (rmass_pos hr hright θ₀)) (exp_pos _)
  have hodds : ∀ t, κ ≤ wmass r (pg η r θ₀ t) / rmass r (pg η r θ₀ t) := fun t => by
    refine le_trans ?_ (odds_pg hη hr hright t)
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_)
      (div_nonneg (mass_nonneg hr θ₀).2 (mass_nonneg hr θ₀).1)
    have := (hM t).le
    nlinarith
  -- Then every probability of a wrong answer is at least `κ / (1 + κ)`.
  have hc : ∀ t, κ / (1 + κ) ≤ gap η r θ₀ t := fun t => by
    have hR := rmass_pos hr hright (pg η r θ₀ t)
    have hW := (mass_nonneg hr (pg η r θ₀ t)).2
    have h := hodds t
    rw [le_div_iff₀ hR] at h
    simp only [gap]
    rw [one_sub_objective, ← rmass_add_wmass, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  obtain ⟨n, hn⟩ := exists_nat_ge (M / (κ / (1 + κ)))
  have hsum : n * (κ / (1 + κ)) ≤ ∑ s ∈ range n, gap η r θ₀ s := by
    have := sum_le_sum fun s (_ : s ∈ range n) => hc s
    simpa [sum_const, card_range, nsmul_eq_mul] using this
  have hpos : 0 < κ / (1 + κ) := by positivity
  have := (div_le_iff₀ hpos).1 hn
  linarith [hM n]

end Trajectory

-- The softmax is monotone in each logit.
private lemma softmax_le_softmax [Nonempty Y] (θ : Y → ℝ) {y z : Y} (h : θ y ≤ θ z) :
    softmax θ y ≤ softmax θ z :=
  div_le_div_of_nonneg_right (exp_le_exp.2 h) (sum_exp_pos θ).le

-- The softmax probability of `a` is the inverse of `∑ z, e^{θ(z) - θ(a)}`.
private lemma softmax_eq_inv (θ : Y → ℝ) (a : Y) :
    softmax θ a = (∑ z, exp (θ z - θ a))⁻¹ := by
  simp only [softmax, exp_sub, ← sum_div]
  rw [inv_div]

/-- **Limit of exact policy gradient for a softmax policy with both right and wrong answers, binary
rewards and a positive constant step.** Let $Y$ be a finite set of answers, $r : Y \to \mathbb{R}$ a
reward, $\theta_0 \in \mathbb{R}^Y$ initial logits and $\eta \in \mathbb{R}$ a step. For logits
$\theta$ let $\pi_\theta(y) = e^{\theta(y)} / \sum_z e^{\theta(z)}$ and $J(\theta) = \sum_y
\pi_\theta(y) r(y)$. Exact policy gradient sets $$\theta_{t+1}(y) = \theta_t(y) + \eta\,
\pi_{\theta_t}(y) \bigl(r(y) - J(\theta_t)\bigr);$$ write $\pi_t = \pi_{\theta_t}$ and $J_t =
J(\theta_t)$. Assume that $\eta > 0$, that $r(y) \in \{0, 1\}$ for every $y$, that $r(y) = 0$ for
some $y$, and that $a$ is an answer with $r(a) = 1$ and $\pi_0(y) \le \pi_0(a)$ for every answer $y$
with $r(y) = 1$. Let $M$ be the set of answers $y$ with $r(y) = 1$ and $\pi_0(y) = \pi_0(a)$. Then:

1. for every answer $y$, as $t \to \infty$, $\pi_t(y) \to 1 / |M|$ if $y \in M$, and
   $\pi_t(y) \to 0$ otherwise;
2. if moreover $\pi_0(y) < \pi_0(a)$ for every answer $y \ne a$ with $r(y) = 1$, then
   $\pi_t(a) \to 1$, and $\pi_t(y) \to 0$ for every answer $y \ne a$.

Source: J. Mei, C. Xiao, Cs. Szepesvári and D. Schuurmans, *On the Global Convergence Rates of
Softmax Policy Gradient Methods*, ICML 2020 (not read; unverified), give convergence rates in value.
G. Cui et al., *The Entropy Mechanism of Reinforcement Learning for Reasoning Language Models*,
preprint, 2025 (not read; unverified), study policy entropy in language-model reinforcement
learning. Derived here: the limiting distribution over the initially most probable right answers and
the strict-maximum case. -/
theorem pg_limit {η : ℝ} (hη : 0 < η) {r θ₀ : Y → ℝ}
    (hr : ∀ y, r y = 0 ∨ r y = 1) (hwrong : ∃ y, r y = 0) {a : Y} (ha : r a = 1)
    (hmax : ∀ y, r y = 1 → softmax θ₀ y ≤ softmax θ₀ a) :
    (∀ y, Tendsto (fun t => softmax (pg η r θ₀ t) y) atTop
      (𝓝 (if r y = 1 ∧ softmax θ₀ y = softmax θ₀ a then
        ((univ.filter fun z => r z = 1 ∧ softmax θ₀ z = softmax θ₀ a).card : ℝ)⁻¹ else 0))) ∧
    ((∀ y, y ≠ a → r y = 1 → softmax θ₀ y < softmax θ₀ a) →
      Tendsto (fun t => softmax (pg η r θ₀ t) a) atTop (𝓝 1) ∧
      ∀ y, y ≠ a → Tendsto (fun t => softmax (pg η r θ₀ t) y) atTop (𝓝 0)) := by
  classical
  have : Nonempty Y := ⟨a⟩
  have hJmono := objective_pg_mono hη.le hr (θ₀ := θ₀)
  have hJ0 : 0 < objective 0 r θ₀ := by
    rw [objective_eq]
    exact div_pos (rmass_pos hr ⟨a, ha⟩ θ₀) (sum_exp_pos θ₀)
  have hstep := pg_succ η r θ₀
  -- Initial probabilities compare as the initial logits.
  have hcmp : ∀ y, softmax θ₀ y ≤ softmax θ₀ a ↔ θ₀ y ≤ θ₀ a := fun y => by
    simp only [softmax]
    rw [div_le_div_iff_of_pos_right (sum_exp_pos θ₀), exp_le_exp]
  have heq : ∀ y, softmax θ₀ y = softmax θ₀ a ↔ θ₀ y = θ₀ a := fun y => by
    simp only [softmax]
    rw [div_left_inj₀ (sum_exp_pos θ₀).ne', exp_eq_exp]
  have hmax' : ∀ y, r y = 1 → θ₀ y ≤ θ₀ a := fun y h1 => (hcmp y).1 (hmax y h1)
  -- The logit gaps from `a` to the other right answers never shrink.
  have hmono : ∀ t y, r y = 1 → θ₀ a - θ₀ y ≤ pg η r θ₀ t a - pg η r θ₀ t y := by
    intro t
    induction t with
    | zero => intro y _; exact le_rfl
    | succ t ih =>
      intro y h1
      have hle : softmax (pg η r θ₀ t) y ≤ softmax (pg η r θ₀ t) a :=
        softmax_le_softmax _ (by linarith [ih y h1, hmax' y h1])
      have hu : 0 ≤ 1 - objective 0 r (pg η r θ₀ t) := by
        linarith [(objective_bounds hr (pg η r θ₀ t)).2.1]
      rw [hstep, hstep, ha, h1]
      nlinarith [ih y h1, mul_nonneg hη.le (mul_nonneg (sub_nonneg.2 hle) hu)]
  -- Right answers as likely as `a` at the start stay as likely: their logits stay equal.
  have hsame : ∀ t y, r y = 1 → θ₀ y = θ₀ a → pg η r θ₀ t y = pg η r θ₀ t a := by
    intro t
    induction t with
    | zero => intro y _ h; exact h
    | succ t ih =>
      intro y h1 h
      have e := ih y h1 h
      have ep : softmax (pg η r θ₀ t) y = softmax (pg η r θ₀ t) a := by
        simp only [softmax, e]
      rw [hstep, hstep, e, ep, h1, ha]
  -- The answer `a` keeps a probability at least `J_0 / |Y|`.
  have hcard : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hpa : ∀ t, objective 0 r θ₀ / Fintype.card Y ≤ softmax (pg η r θ₀ t) a := by
    intro t
    rw [div_le_iff₀ hcard]
    calc objective 0 r θ₀ ≤ objective 0 r (pg η r θ₀ t) := hJmono (Nat.zero_le t)
      _ = ∑ z, softmax (pg η r θ₀ t) z * r z := objective_zero _ _
      _ ≤ ∑ _z : Y, softmax (pg η r θ₀ t) a := sum_le_sum fun z _ => by
          rcases hr z with h | h
          · rw [h, mul_zero]
            exact (softmax_pos _ _).le
          · rw [h, mul_one]
            exact softmax_le_softmax _ (by linarith [hmono t z h, hmax' z h])
      _ = softmax (pg η r θ₀ t) a * Fintype.card Y := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  -- Every other logit gap from `a` grows at least like the partial sums of `u_t`.
  set M := univ.filter fun z => r z = 1 ∧ softmax θ₀ z = softmax θ₀ a with hM
  have hgrow : ∀ y, y ∉ M → ∃ c > 0, ∀ t,
      θ₀ a - θ₀ y + η * c * ∑ s ∈ range t, gap η r θ₀ s ≤ pg η r θ₀ t a - pg η r θ₀ t y := by
    intro y hyM
    set q := objective 0 r θ₀ / Fintype.card Y with hq
    have hq0 : 0 < q := div_pos hJ0 hcard
    rcases hr y with h0 | h1
    · refine ⟨q, hq0, fun t => ?_⟩
      induction t with
      | zero => simp [pg]
      | succ t ih =>
        have hJ := objective_bounds hr (pg η r θ₀ t)
        have hu : 0 ≤ 1 - objective 0 r (pg η r θ₀ t) := by linarith [hJ.2.1]
        have h1 := mul_le_mul_of_nonneg_left (hpa t) (mul_nonneg hη.le hu)
        have h2 := mul_nonneg hη.le (mul_nonneg (softmax_pos (pg η r θ₀ t) y).le hJ.1)
        rw [sum_range_succ, hstep, hstep, ha, h0]
        simp only [gap] at ih ⊢
        nlinarith
    · have hlt : θ₀ y < θ₀ a := lt_of_le_of_ne (hmax' y h1) fun h =>
        hyM (mem_filter.2 ⟨mem_univ _, h1, (heq y).2 h⟩)
      set e := exp (-(θ₀ a - θ₀ y)) with he
      have he1 : e < 1 := by
        rw [he, ← exp_zero]
        exact exp_lt_exp.2 (by linarith)
      refine ⟨q * (1 - e), mul_pos hq0 (by linarith), fun t => ?_⟩
      induction t with
      | zero => simp [pg]
      | succ t ih =>
        have hJ := objective_bounds hr (pg η r θ₀ t)
        have hu : 0 ≤ 1 - objective 0 r (pg η r θ₀ t) := by linarith [hJ.2.1]
        -- `π(a) - π(y) = π(a) (1 - e^{θ(y) - θ(a)}) ≥ q (1 - e)`.
        have hy' : softmax (pg η r θ₀ t) y =
            softmax (pg η r θ₀ t) a * exp (pg η r θ₀ t y - pg η r θ₀ t a) := by
          rw [← softmax_div, mul_div_cancel₀ _ (softmax_pos _ _).ne']
        have hexp : exp (pg η r θ₀ t y - pg η r θ₀ t a) ≤ e :=
          exp_le_exp.2 (by linarith [hmono t y h1])
        have hdiff : q * (1 - e) ≤ softmax (pg η r θ₀ t) a - softmax (pg η r θ₀ t) y := by
          rw [hy']
          have := hpa t
          nlinarith [softmax_pos (pg η r θ₀ t) a, exp_pos (pg η r θ₀ t y - pg η r θ₀ t a)]
        have h3 := mul_le_mul_of_nonneg_left hdiff (mul_nonneg hη.le hu)
        rw [sum_range_succ, hstep, hstep, ha, h1]
        simp only [gap] at ih ⊢
        nlinarith
  -- The gaps outside `M` tend to infinity.
  have hU := tendsto_sum_gap hη.le hr ⟨a, ha⟩ hwrong (θ₀ := θ₀)
  have hΔ : ∀ y, y ∉ M → Tendsto (fun t => pg η r θ₀ t a - pg η r θ₀ t y) atTop atTop := by
    intro y hy
    obtain ⟨c, hc, hb⟩ := hgrow y hy
    refine tendsto_atTop_mono hb (tendsto_atTop_add_const_left _ _ ?_)
    exact hU.const_mul_atTop (mul_pos hη hc)
  -- Hence `e^{θ_t(y) - θ_t(a)}` is `1` on `M` and tends to `0` outside.
  have hf : ∀ z, Tendsto (fun t => exp (pg η r θ₀ t z - pg η r θ₀ t a)) atTop
      (𝓝 (if z ∈ M then 1 else 0)) := by
    intro z
    by_cases hz : z ∈ M
    · obtain ⟨-, h1, h⟩ := mem_filter.1 hz
      simp only [hz, ite_true]
      refine tendsto_const_nhds.congr fun t => ?_
      rw [hsame t z h1 ((heq z).1 h), sub_self, exp_zero]
    · simp only [hz, ite_false]
      have := tendsto_exp_neg_atTop_nhds_zero.comp (hΔ z hz)
      refine this.congr fun t => ?_
      simp only [Function.comp_apply, neg_sub]
  have haM : a ∈ M := mem_filter.2 ⟨mem_univ _, ha, rfl⟩
  have hMpos : (0 : ℝ) < M.card := Nat.cast_pos.2 (card_pos.2 ⟨a, haM⟩)
  have hsum := tendsto_finsetSum (univ : Finset Y) fun z _ => hf z
  simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one] at hsum
  have ha1 : Tendsto (fun t => softmax (pg η r θ₀ t) a) atTop (𝓝 (M.card : ℝ)⁻¹) :=
    (hsum.inv₀ hMpos.ne').congr fun t => (softmax_eq_inv _ a).symm
  have hlim : ∀ y, Tendsto (fun t => softmax (pg η r θ₀ t) y) atTop
      (𝓝 (if y ∈ M then (M.card : ℝ)⁻¹ else 0)) := by
    intro y
    have := (hf y).mul ha1
    refine (this.congr fun t => ?_).trans (le_of_eq ?_)
    · rw [← softmax_div, div_mul_cancel₀ _ (softmax_pos _ _).ne']
    · split_ifs <;> simp
  refine ⟨fun y => ?_, fun hstrict => ?_⟩
  · convert hlim y using 2
    simp [hM]
  · -- With a strict maximum, `M = {a}`.
    have hMa : M = {a} := by
      ext z
      simp only [hM, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨h1, h⟩
        by_contra hz
        exact (hstrict z hz h1).ne h
      · rintro rfl
        exact ⟨ha, rfl⟩
    refine ⟨?_, fun y hy => ?_⟩
    · convert hlim a using 2
      simp [hMa]
    · convert hlim y using 2
      simp [hMa, hy]

end Cslib.MachineLearning.VerifiableRewards.SingleRightAnswer
