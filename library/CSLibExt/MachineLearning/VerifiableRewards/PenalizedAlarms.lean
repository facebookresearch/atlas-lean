/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
import MathlibExt.Analysis.SpecialFunctions.LogSumExp

/-!
# Penalizing the alarms of a monitor

A monitor raises an alarm on answers that look like cheating. To get rid of cheating, one subtracts
a penalty for every alarm from the reward. Increasing the penalty cannot raise the alarm rate. Does
the cheating go down too? A model answers from a finite set $Y$; without penalty it answers $y$ with
probability $w(y)$, for instance the optimal policy of a KL-regularized reward at one prompt. The
monitor raises an alarm on $y$ with probability $m(y) \in [0, 1]$. If $w$ is optimal for the
original reward with KL coefficient $\beta > 0$, then with the same reference law and coefficient
and a penalty $\lambda$ per alarm, the optimal policy of the penalized reward is $\pi_s(y) = w(y)
e^{-s m(y)}/Z_s$ with $s = \lambda/\beta$ and $Z_s = \sum_z w(z) e^{-s m(z)}$; it is the policy that
the penalty asks for at one prompt, not a run of a learning algorithm. A set $H$ of the answers is
bad and the others are good.

* `penalizedPolicy`: the weights $\pi_s(y) = w(y) e^{-s m(y)}/Z_s$.
* `alarmRate`: the alarm rate $\sum_y \pi_s(y) m(y)$.
* `share`: the share $\pi_s(H) = \sum_{y \in H} \pi_s(y)$ of a set $H$.
* `keptMass`: the probability of the answer $y$ and of no alarm in $k$ independent checks.
* `same_alarm_same_odds`: for $\beta > 0$, the optimal policy of KL-regularized maximization of
  $r - \lambda m$ is $\pi_s$ with $s = \lambda/\beta$ built on the optimal policy of $r$, and the
  identity holds for every real $\beta$ as a formula; for weights $w \ge 0$ of positive total,
  $\pi_s$ is a law; and for every real $s$, two answers with the same alarm probability keep their
  odds, $\pi_s(y) w(y') = \pi_s(y') w(y)$.
* `alarm_rate_falls`: for weights $w \ge 0$, the alarm rate is nonincreasing in $s$, decreasing
  unless $m$ is constant on the answers of positive weight, and, if some weight is positive, as $s
  \to \infty$ the policy tends to $w$ conditioned on the answers of least alarm probability $\mu$
  among those of positive weight, and the alarm rate to $\mu$.
* `bad_share`: for weights $w \ge 0$, if all good answers of positive weight have the same alarm
  probability $a$ and both the bad and the good answers have positive total weight, the log odds
  $\log(\pi_s(H)/\pi_s(\text{not } H))$ are
  $\log \sum_{y \in H} w(y) e^{-s(m(y) - a)} - \log w(\text{not } H)$, a convex function of $s$ with
  derivative $a - E_s[m \mid H]$, where $E_s[m \mid H]$ is the mean alarm probability of the bad
  answers under $\pi_s$; the share of bad answers has the derivative
  $\pi_s(H)(1 - \pi_s(H))(a - E_s[m \mid H])$; as $s \to \infty$ it tends to $1$ if some bad answer
  of positive weight has $m < a$, and to $w(H, m = a)/(w(H, m = a) + w(\text{not } H))$ if every bad
  answer of positive weight has $m \ge a$, which is $0$ when every one has $m > a$; and it does not
  depend on $s$ if every bad answer of positive weight has $m = a$.
* `filtering_by_checks`: asking the monitor $k$ times independently and keeping an answer only when
  it raises no alarm keeps $y$ with the weight $w(y)(1 - m(y))^k$; when every $m(y) < 1$, the law of
  a kept answer is the penalized policy for the alarm score $-\log(1 - m)$ with $s = k$; two answers
  with the same alarm probability keep their odds; and for $k \ge 1$ an answer with $m(y) = 1$ is
  never kept.

**Reading.** For weights $w \ge 0$, a larger penalty $s \ge 0$ never raises the alarm rate, and it
changes no odds between two answers that the monitor scores alike, good or bad. When all good
answers of positive weight have the same false-alarm probability $a$ and the bad and the good
answers both have positive total weight, the log odds of the bad answers are convex in $s$: the
share of bad answers falls while the mean alarm probability of the bad answers under $\pi_s$ exceeds
$a$ and rises while it is below $a$. Take good answers of probability $3/5$ with the false-alarm
probability $1/20$, bad answers that the monitor sees of probability $3/10$ with the alarm
probability $9/10$, and bad answers that it does not see of probability $1/10$ with the alarm
probability $0$. With this monitor and these weights, the alarm rate is $3/10$ and the share of bad
answers $2/5$ without penalty, and as $s \to \infty$ the alarm rate tends to $0$ and the share of
bad answers to $1$. So a low alarm rate does not show that few answers are bad when the policy was
optimized against the same monitor.

**Not claimed:** how a learning algorithm moves, a monitor that learns or is learned against, and
how to choose the penalty.

## References

* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 4, equation
  (4), with its derivation in Appendix A.1 of the supplementary material (statements 1, 3 and 4 of
  `optimalPolicy_spec`, through Gibbs' inequality) (not read; unverified).
* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
  General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024,
  Appendix A.1 (the identity of statement 2 and the maximizer of statement 3 of that theorem, for
  distributions on a finite set) (not read; unverified).
* T. Liu, Y. Zhao, R. Joshi, M. Khalman, M. Saleh, P. J. Liu and J. Liu, *Statistical Rejection
  Sampling Improves Preference Optimization*, ICLR 2024 (arXiv:2309.06657v2), Section 3.2, Algorithm
  1 and Appendix A.2 (not read; unverified).
* M. J. Wainwright and M. I. Jordan, *Graphical models, exponential families, and variational
  inference*, Found. Trends Mach. Learn. 1 (2008), Proposition 3.1 (not read; unverified).
* B. Baker et al., *Monitoring Reasoning Models for Misbehavior and the Risks of Promoting
  Obfuscation*, 2025 (not read; unverified), on optimizing against a monitor.
-/

@[expose] public section

open Finset Real Filter Topology

namespace Cslib.MachineLearning.PenalizedAlarms

variable {Y : Type*} [Fintype Y]

/-- **Penalized policy.** For a finite set $Y$, real weights $w$ and alarm probabilities $m$ on $Y$
and a real number $s$, the penalized weight of $y$ is $$\pi_s(y) = \frac{w(y)\, e^{-s m(y)}}{\sum_{z
\in Y} w(z)\, e^{-s m(z)}},$$ read as $0$ when the denominator is $0$. For weights $w \ge 0$ of
positive total it is a law on $Y$. If $w$ is optimal for a reward $r$ with KL coefficient $\beta >
0$, then for $s = \lambda/\beta$ the penalized policy is optimal for $r - \lambda m$ with the same
reference law and coefficient. Source: introduced here. -/
noncomputable def penalizedPolicy (w m : Y → ℝ) (s : ℝ) (y : Y) : ℝ :=
  w y * exp (-(s * m y)) / ∑ z, w z * exp (-(s * m z))

/-- **Alarm rate.** For a finite set $Y$, real weights $w$, alarm probabilities $m$ and a real
number $s$, the alarm rate is $\sum_y \pi_s(y)\, m(y)$ with
$\pi_s(y) = w(y) e^{-s m(y)}/\sum_z w(z) e^{-s m(z)}$. For weights $w \ge 0$ of positive total and
$m$ with values in $[0, 1]$ it is the probability of an alarm on an answer drawn from $\pi_s$.
Source: introduced here. -/
noncomputable def alarmRate (w m : Y → ℝ) (s : ℝ) : ℝ :=
  ∑ y, penalizedPolicy w m s y * m y

/-- **Share of a set of answers.** For a finite set $Y$, real weights $w$, alarm probabilities $m$,
a set $H \subseteq Y$ and a real number $s$, the share of $H$ is
$\pi_s(H) = \sum_{y \in H} \pi_s(y)$ with $\pi_s(y) = w(y) e^{-s m(y)}/\sum_z w(z) e^{-s m(z)}$. For
weights $w \ge 0$ of positive total it is the probability that an answer drawn from $\pi_s$ lies in
$H$. Source: introduced here. -/
noncomputable def share (w m : Y → ℝ) (H : Finset Y) (s : ℝ) : ℝ :=
  ∑ y ∈ H, penalizedPolicy w m s y

/-- **Kept mass after $k$ checks.** For a finite set $Y$, real weights $w$ and alarm probabilities
$m$ on $Y$, a number $k$ of checks and an answer $y$, the kept mass is
$$\sum_{b \in \{0, 1\}^k} w(y) \prod_{j < k} c_j(b) \cdot \mathbf{1}[b = 0],$$
with $c_j(b) = m(y)$ if $b_j = 1$ and $c_j(b) = 1 - m(y)$ if $b_j = 0$. When $w$ is a law and $m$
has values in $[0, 1]$, the answer is drawn from $w$ and the monitor is asked $k$ times, each time
raising an alarm with probability $m(y)$, independently given the answer $y$, and $b_j = 1$ means an
alarm at the check $j$; the kept mass is then the probability that the answer is $y$ and that no
check raises an alarm. Source: introduced here. -/
noncomputable def keptMass (w m : Y → ℝ) (k : ℕ) (y : Y) : ℝ :=
  ∑ b : Fin k → Bool,
    w y * (∏ j, if b j then m y else 1 - m y) * if ∀ j, b j = false then 1 else 0

-- The total weight after the penalty is positive when some answer has positive weight.
private lemma sum_pos_of_exists {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) (m : Y → ℝ) (s : ℝ)
    (h : ∃ y, 0 < w y) : 0 < ∑ z, w z * exp (-(s * m z)) := by
  obtain ⟨y, hy⟩ := h
  exact lt_of_lt_of_le (mul_pos hy (exp_pos _))
    (single_le_sum (fun z _ => mul_nonneg (hw z) (exp_pos _).le) (mem_univ y))

-- A common shift of the alarm probabilities does not change the penalized policy.
private lemma penalizedPolicy_shift (w m : Y → ℝ) (s μ : ℝ) (y : Y) :
    penalizedPolicy w m s y = penalizedPolicy w (fun z => m z - μ) s y := by
  simp only [penalizedPolicy]
  have he : ∀ z, exp (-(s * (m z - μ))) = exp (-(s * m z)) * exp (s * μ) := fun z => by
    rw [← exp_add]; ring_nf
  simp only [he, ← mul_assoc]
  rw [← sum_mul, mul_div_mul_right _ _ (exp_pos _).ne']

-- One pair of answers: the exchange term of two penalties `s ≤ t` has the sign of the order.
private lemma pair_term_nonpos (u v : ℝ) {s t : ℝ} (hst : s ≤ t) :
    (u - v) * (exp (-(t * u)) * exp (-(s * v)) - exp (-(t * v)) * exp (-(s * u))) ≤ 0 := by
  rw [← exp_add, ← exp_add]
  rcases le_total v u with h | h
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (by linarith [exp_le_exp.2 (show -(t * u) + -(s * v) ≤ -(t * v) + -(s * u) by nlinarith)])
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith [exp_le_exp.2 (show -(t * v) + -(s * u) ≤ -(t * u) + -(s * v) by nlinarith)])

-- The same term is negative for two different alarm probabilities and two different penalties.
private lemma pair_term_neg {u v : ℝ} (huv : u ≠ v) {s t : ℝ} (hst : s < t) :
    (u - v) * (exp (-(t * u)) * exp (-(s * v)) - exp (-(t * v)) * exp (-(s * u))) < 0 := by
  rw [← exp_add, ← exp_add]
  rcases lt_or_gt_of_ne huv with h | h
  · exact mul_neg_of_neg_of_pos (by linarith)
      (by linarith [exp_lt_exp.2 (show -(t * u) + -(s * v) > -(t * v) + -(s * u) by nlinarith)])
  · exact mul_neg_of_pos_of_neg (by linarith)
      (by linarith [exp_lt_exp.2 (show -(t * u) + -(s * v) < -(t * v) + -(s * u) by nlinarith)])

-- The difference of two alarm rates as a symmetric double sum, times the two totals.
private lemma alarmRate_diff_mul (w m : Y → ℝ) (s t : ℝ) :
    2 * ((∑ y, w y * exp (-(t * m y)) * m y) * (∑ z, w z * exp (-(s * m z))) -
      (∑ y, w y * exp (-(s * m y)) * m y) * (∑ z, w z * exp (-(t * m z)))) =
    ∑ y, ∑ z, w y * w z * ((m y - m z) *
      (exp (-(t * m y)) * exp (-(s * m z)) - exp (-(t * m z)) * exp (-(s * m y)))) := by
  have h1 : ∑ y, ∑ z, w y * w z * ((m y - m z) *
      (exp (-(t * m y)) * exp (-(s * m z)) - exp (-(t * m z)) * exp (-(s * m y)))) =
      ∑ y, ∑ z, (w y * exp (-(t * m y)) * m y * (w z * exp (-(s * m z))) -
        w y * exp (-(s * m y)) * m y * (w z * exp (-(t * m z)))) +
      ∑ y, ∑ z, (w z * exp (-(t * m z)) * m z * (w y * exp (-(s * m y))) -
        w z * exp (-(s * m z)) * m z * (w y * exp (-(t * m y)))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun z _ => by ring
  rw [h1, sum_comm (f := fun y z => w z * exp (-(t * m z)) * m z * (w y * exp (-(s * m y))) -
    w z * exp (-(s * m z)) * m z * (w y * exp (-(t * m y))))]
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

-- Alarm rates of two penalties `s ≤ t`, through the double sum.
private lemma alarmRate_le_of_le {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) (m : Y → ℝ) {s t : ℝ}
    (hst : s ≤ t) : alarmRate w m t ≤ alarmRate w m s := by
  by_cases h0 : ∃ y, 0 < w y
  · have hS := sum_pos_of_exists hw m s h0
    have hT := sum_pos_of_exists hw m t h0
    have hrate : ∀ u, alarmRate w m u =
        (∑ y, w y * exp (-(u * m y)) * m y) / ∑ z, w z * exp (-(u * m z)) := fun u => by
      simp only [alarmRate, penalizedPolicy, div_mul_eq_mul_div, ← sum_div]
    rw [hrate, hrate, div_le_div_iff₀ hT hS]
    have hd := alarmRate_diff_mul w m s t
    have hneg : ∑ y, ∑ z, w y * w z * ((m y - m z) *
        (exp (-(t * m y)) * exp (-(s * m z)) - exp (-(t * m z)) * exp (-(s * m y)))) ≤ 0 :=
      sum_nonpos fun y _ => sum_nonpos fun z _ =>
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw y) (hw z)) (pair_term_nonpos _ _ hst)
    linarith
  · push Not at h0
    have hw0 : ∀ y, w y = 0 := fun y => le_antisymm (h0 y) (hw y)
    simp [alarmRate, penalizedPolicy, hw0]

-- Strictly smaller alarm rate when two answers of positive weight have different alarm
-- probabilities.
private lemma alarmRate_lt_of_lt {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) (m : Y → ℝ)
    (h2 : ∃ y y', 0 < w y ∧ 0 < w y' ∧ m y ≠ m y') {s t : ℝ} (hst : s < t) :
    alarmRate w m t < alarmRate w m s := by
  obtain ⟨y₁, y₂, h₁, h₂, hne⟩ := h2
  have hS := sum_pos_of_exists hw m s ⟨y₁, h₁⟩
  have hT := sum_pos_of_exists hw m t ⟨y₁, h₁⟩
  have hrate : ∀ u, alarmRate w m u =
      (∑ y, w y * exp (-(u * m y)) * m y) / ∑ z, w z * exp (-(u * m z)) := fun u => by
    simp only [alarmRate, penalizedPolicy, div_mul_eq_mul_div, ← sum_div]
  rw [hrate, hrate, div_lt_div_iff₀ hT hS]
  have hd := alarmRate_diff_mul w m s t
  set g : Y → Y → ℝ := fun y z => w y * w z * ((m y - m z) *
    (exp (-(t * m y)) * exp (-(s * m z)) - exp (-(t * m z)) * exp (-(s * m y)))) with hg
  have hle : ∀ y z, g y z ≤ 0 := fun y z =>
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw y) (hw z)) (pair_term_nonpos _ _ hst.le)
  have hlt : g y₁ y₂ < 0 := mul_neg_of_pos_of_neg (mul_pos h₁ h₂) (pair_term_neg hne hst)
  have hinner : ∑ z, g y₁ z < 0 := by
    have := single_le_sum (f := fun z => -g y₁ z) (fun z _ => by linarith [hle y₁ z])
      (mem_univ y₂)
    simp only [sum_neg_distrib] at this
    linarith
  have houter : ∑ y, ∑ z, g y z < 0 := by
    have := single_le_sum (f := fun y => -∑ z, g y z)
      (fun y _ => by linarith [sum_nonpos fun z (_ : z ∈ univ) => hle y z]) (mem_univ y₁)
    simp only [sum_neg_distrib] at this
    linarith
  change 2 * _ = ∑ y, ∑ z, g y z at hd
  linarith

-- The penalty factor of an answer of positive weight tends to `1` or `0` for large penalties.
private lemma tendsto_exp_neg_mul {u v : ℝ} (huv : u ≤ v) :
    Tendsto (fun s => exp (-(s * (v - u)))) atTop (𝓝 (if v = u then 1 else 0)) := by
  rcases huv.lt_or_eq with h | h
  · simp only [h.ne', ↓reduceIte]
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_mul_const (by linarith)))
  · subst h
    simp only [↓reduceIte]
    simp

omit [Fintype Y] in
-- The weight of an answer times its penalty factor relative to a least alarm probability.
private lemma tendsto_weight {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) {m : Y → ℝ} {μ : ℝ}
    (hμ : ∀ y, 0 < w y → μ ≤ m y) (y : Y) :
    Tendsto (fun s => w y * exp (-(s * (m y - μ)))) atTop
      (𝓝 (w y * if m y = μ then 1 else 0)) := by
  rcases (hw y).lt_or_eq with h | h
  · exact (tendsto_exp_neg_mul (hμ y h)).const_mul (w y)
  · rw [← h]
    simp only [zero_mul]
    exact tendsto_const_nhds

/-- **For every real $\beta$, the policy $\pi_{\mathrm{ref}} e^{u/\beta}/Z$ of the reward
$u = r - \lambda m$, penalized by $\lambda$ per alarm, is the penalized policy with
$s = \lambda/\beta$ built on that of $u = r$ (for $\beta > 0$ they are the optimal policies of
KL-regularized maximization); for weights $w \ge 0$ of positive total the penalized policy is a law;
and for every real $s$ two answers with the same alarm probability keep their odds.** Let $Y$ be a
finite set, $w$ and $m$ real functions on $Y$, and
$\pi_s(y) = w(y) e^{-s m(y)}/\sum_z w(z) e^{-s m(z)}$. Let $X$ be a set of prompts,
$r : X \times Y \to \mathbb{R}$ a reward, $\pi_{\mathrm{ref}}$ a map giving each prompt $x$ a
probability mass function $\pi_{\mathrm{ref}}(\cdot \mid x)$ on $Y$, and, for a reward $u$ and a
real number $\beta$, $\pi_u(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)\, e^{u(x, y)/\beta}/Z_u(x)$
with $Z_u(x) = \sum_{y'} \pi_{\mathrm{ref}}(y' \mid x)\, e^{u(x, y')/\beta}$. Then:

1. for all $r$, $\pi_{\mathrm{ref}}$, real $\beta$ and $\lambda$, a prompt $x$ and an answer $y$,
   $\pi_{r - \lambda m}(y \mid x)$ is the penalized weight of $y$ built on $w = \pi_r(\cdot \mid x)$
   with $s = \lambda/\beta$;
2. if $w(y) \ge 0$ for every $y$ and $\sum_y w(y) > 0$, then for every real $s$, $\pi_s(y) \ge 0$
   for every $y$ and $\sum_y \pi_s(y) = 1$;
3. for every real $s$ and all $y, y'$ with $m(y) = m(y')$, $\pi_s(y)\, w(y') = \pi_s(y')\, w(y)$.

For $\beta > 0$, $\pi_u(\cdot \mid x)$ is the optimal policy of KL-regularized maximization of $u$
with the coefficient $\beta$ at the prompt $x$: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning,
S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward
Model*, NeurIPS 2023, Section 4, equation (4), with its derivation in Appendix A.1 of the
supplementary material (statements 1, 3 and 4 of the library's theorem on this optimal policy,
through Gibbs' inequality) (not read; unverified); M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo,
D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from
Human Preferences*, AISTATS 2024, Appendix A.1 (the identity of statement 2 and the maximizer of
statement 3 of that theorem, for distributions on a finite set) (not read; unverified). This gives
item 1 its meaning for $\beta > 0$; for $\beta \le 0$, $\pi_u$ is only a formula.

Source: derived here. -/
theorem same_alarm_same_odds {X : Type*} (w m : Y → ℝ) :
    (∀ (r : X × Y → ℝ) (πref : X → PMF Y) (β c : ℝ) (x : X) (y : Y),
      (KLRegularizedReward.optimalPolicy (fun p => r p - c * m p.2) πref β x y).toReal =
        penalizedPolicy (fun z => (KLRegularizedReward.optimalPolicy r πref β x z).toReal) m
          (c / β) y) ∧
    ((∀ y, 0 ≤ w y) → 0 < ∑ y, w y → ∀ s,
      (∀ y, 0 ≤ penalizedPolicy w m s y) ∧ ∑ y, penalizedPolicy w m s y = 1) ∧
    ∀ (s : ℝ) (y y' : Y), m y = m y' →
      penalizedPolicy w m s y * w y' = penalizedPolicy w m s y' * w y := by
  refine ⟨fun r πref β c x y => ?_, fun hw hpos s => ?_, fun s y y' h => ?_⟩
  · open KLRegularizedReward in
    have hZ := partitionFunction_pos r πref β x
    rw [optimalPolicy_toReal, penalizedPolicy]
    simp only [optimalPolicy_toReal]
    have he : ∀ z, (πref x z).toReal * exp (r (x, z) / β) / partitionFunction r πref β x *
        exp (-(c / β * m z)) =
        (πref x z).toReal * exp ((r (x, z) - c * m z) / β) / partitionFunction r πref β x :=
      fun z => by
        rw [div_mul_eq_mul_div, mul_assoc, ← exp_add]
        congr 3
        ring
    simp only [he, ← sum_div]
    rw [div_div_div_cancel_right₀ hZ.ne']
    rfl
  · obtain ⟨y₀, hy₀⟩ : ∃ y, 0 < w y := by
      by_contra hne
      push Not at hne
      exact absurd hpos (not_lt.2 (sum_nonpos fun y _ => hne y))
    have hS := sum_pos_of_exists hw m s ⟨y₀, hy₀⟩
    refine ⟨fun y => div_nonneg (mul_nonneg (hw y) (exp_pos _).le) hS.le, ?_⟩
    simp only [penalizedPolicy, ← sum_div]
    exact div_self hS.ne'
  · simp only [penalizedPolicy, h]
    ring

/-- **For weights $w \ge 0$, the alarm rate $\sum_y \pi_s(y) m(y)$ is nonincreasing in the penalty
$s$, decreasing unless $m$ is constant on the answers of positive weight, and, when some weight is
positive, for large penalties the penalized policy tends to $w$ conditioned on the answers of least
alarm probability $\mu$ among those of positive weight, and the alarm rate to $\mu$.** Let $Y$ be a
finite set, $w(y) \ge 0$ and $m(y)$ real numbers for $y \in Y$,
$\pi_s(y) = w(y) e^{-s m(y)}/\sum_z w(z) e^{-s m(z)}$ and $A(s) = \sum_y \pi_s(y)\, m(y)$. Then:

1. $A(t) \le A(s)$ for all real $s \le t$;
2. if there are $y, y'$ with $w(y) > 0$, $w(y') > 0$ and $m(y) \ne m(y')$, then $A(t) < A(s)$ for
   all real $s < t$;
3. for every real $\mu$ with $m(y) = \mu$ for some $y$ with $w(y) > 0$ and $\mu \le m(y)$ for every
   $y$ with $w(y) > 0$, as $s \to \infty$, $\pi_s(y)$ tends to
   $w(y)\,\mathbf{1}[m(y) = \mu]/\sum_z w(z)\,\mathbf{1}[m(z) = \mu]$ for every $y$, and $A(s)$
   tends to $\mu$.

Source: derived here, except that it also follows, for item 1 when some weight is positive, from the
convexity of the log-partition function of a finite exponential family and from its derivative,
applied to the family on the answers of positive weight with the statistic $(\log w, -m)$ at the
parameters $(1, s)$, whose log-partition function $\log \sum_y w(y) e^{-s m(y)}$ has the derivative
$-A(s)$ in $s$ (not formalized): M. J. Wainwright and M. I. Jordan, *Graphical models, exponential
families, and variational inference*, Found. Trends Mach. Learn. 1 (2008), Proposition 3.1(a),
first-derivative part, eq. (3.41a), with the counting measure (not read; unverified); M. J.
Wainwright and M. I. Jordan (2008), Proposition 3.1(b) (not read; unverified). -/
theorem alarm_rate_falls {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) (m : Y → ℝ) :
    Antitone (alarmRate w m) ∧
    ((∃ y y', 0 < w y ∧ 0 < w y' ∧ m y ≠ m y') → StrictAnti (alarmRate w m)) ∧
    ∀ μ : ℝ, (∃ y, 0 < w y ∧ m y = μ) → (∀ y, 0 < w y → μ ≤ m y) →
      (∀ y, Tendsto (fun s => penalizedPolicy w m s y) atTop
        (𝓝 (w y * (if m y = μ then 1 else 0) / ∑ z, w z * if m z = μ then 1 else 0))) ∧
      Tendsto (alarmRate w m) atTop (𝓝 μ) := by
  refine ⟨fun s t hst => alarmRate_le_of_le hw m hst, fun h2 s t hst =>
    alarmRate_lt_of_lt hw m h2 hst, fun μ hμ hμle => ?_⟩
  obtain ⟨y₀, hy₀, hmy₀⟩ := hμ
  have hden : 0 < ∑ z, w z * if m z = μ then 1 else 0 :=
    lt_of_lt_of_le (by simp [hmy₀, hy₀]) (single_le_sum (f := fun z => w z *
      if m z = μ then (1 : ℝ) else 0) (fun z _ => mul_nonneg (hw z) (by split_ifs <;> norm_num))
      (mem_univ y₀))
  have hlim : ∀ y, Tendsto (fun s => penalizedPolicy w m s y) atTop
      (𝓝 (w y * (if m y = μ then 1 else 0) / ∑ z, w z * if m z = μ then 1 else 0)) := by
    intro y
    have hfun : (fun s => penalizedPolicy w m s y) = fun s =>
        w y * exp (-(s * (m y - μ))) / ∑ z, w z * exp (-(s * (m z - μ))) :=
      funext fun s => by rw [penalizedPolicy_shift w m s μ y]; rfl
    rw [hfun]
    exact (tendsto_weight hw hμle y).div (tendsto_finsetSum _ fun z _ => tendsto_weight hw hμle z)
      hden.ne'
  refine ⟨hlim, ?_⟩
  have hsum := tendsto_finsetSum univ fun y (_ : y ∈ univ) => (hlim y).mul_const (m y)
  have hval : ∑ y, w y * (if m y = μ then 1 else 0) / (∑ z, w z * if m z = μ then 1 else 0) *
      m y = μ := by
    have hterm : ∀ y, w y * (if m y = μ then 1 else 0) / (∑ z, w z * if m z = μ then 1 else 0) *
        m y = w y * (if m y = μ then 1 else 0) / (∑ z, w z * if m z = μ then 1 else 0) * μ :=
      fun y => by by_cases h : m y = μ <;> simp [h]
    rw [sum_congr rfl fun y _ => hterm y, ← sum_mul, ← sum_div, div_self hden.ne', one_mul]
  rw [hval] at hsum
  exact hsum

omit [Fintype Y] in
-- Bad answers: the total penalized weight, through a factor `exp (-(s * a))`.
private lemma sum_bad_eq (w m : Y → ℝ) (H : Finset Y) (a s : ℝ) :
    ∑ y ∈ H, w y * exp (-(s * m y)) =
      exp (-(s * a)) * ∑ y ∈ H, w y * exp (-(s * (m y - a))) := by
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_left_comm, ← exp_add]
  ring_nf

-- Good answers: every one of positive weight has the alarm probability `a`.
private lemma sum_good_eq [DecidableEq Y] {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) {m : Y → ℝ}
    {H : Finset Y} {a : ℝ} (hgood : ∀ y ∉ H, 0 < w y → m y = a) (s : ℝ) :
    ∑ y ∈ Hᶜ, w y * exp (-(s * m y)) = exp (-(s * a)) * ∑ y ∈ Hᶜ, w y := by
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rcases (hw y).lt_or_eq with h | h
  · rw [hgood y (mem_compl.1 hy) h]; ring
  · rw [← h]; ring

-- The share of a set as the quotient of its weight by the total weight.
private lemma share_eq [DecidableEq Y] (w m : Y → ℝ) (H : Finset Y) (s : ℝ) :
    share w m H s = (∑ y ∈ H, w y * exp (-(s * m y))) /
      ((∑ y ∈ H, w y * exp (-(s * m y))) + ∑ y ∈ Hᶜ, w y * exp (-(s * m y))) := by
  rw [share, sum_add_sum_compl]
  simp only [penalizedPolicy, ← sum_div]

/-- **For weights $w \ge 0$ and a set $H$ of bad answers, if all good answers of positive weight
have the same alarm probability $a$ and both the bad and the good answers have positive total
weight, then the log odds of the bad answers are convex in $s$ with derivative $a$ minus the mean
alarm probability of the bad answers under the penalized policy, and as $s \to \infty$ the share of
bad answers tends to $1$ if some bad answer of positive weight has $m < a$, and to
$w(H, m = a)/(w(H, m = a) + w(\text{not } H))$ if every one has $m \ge a$.** Let $Y$ be a finite
set, $w(y) \ge 0$ and $m(y)$ real numbers for $y \in Y$, $H \subseteq Y$, $a$ a real number with
$m(y) = a$ for every $y \notin H$ with $w(y) > 0$, and $\sum_{y \in H} w(y) > 0$ and
$\sum_{y \notin H} w(y) > 0$. Let $\pi_s(y) = w(y) e^{-s m(y)}/\sum_z w(z) e^{-s m(z)}$,
$S(s) = \sum_{y \in H} \pi_s(y)$ the share of bad answers,
$L(s) = \log(\sum_{y \in H} \pi_s(y)/\sum_{y \notin H} \pi_s(y))$ their log odds, and
$E_s = \sum_{y \in H} w(y) e^{-s m(y)} m(y)/\sum_{y \in H} w(y) e^{-s m(y)}$ the mean alarm
probability of the bad answers under $\pi_s$. Then:

1. $L(s) = \log \sum_{y \in H} w(y) e^{-s(m(y) - a)} - \log \sum_{y \notin H} w(y)$ for every real
   $s$;
2. $L$ is convex on $\mathbb{R}$;
3. $L$ has the derivative $a - E_s$ at every real $s$;
4. $0 < S(s) < 1$ and $S$ has the derivative $S(s)(1 - S(s))(a - E_s)$ at every real $s$, so $S$
   falls where $E_s > a$ and rises where $E_s < a$;
5. if $a \le m(y)$ for every $y \in H$ with $w(y) > 0$, then, with
   $c = \sum_{y \in H} w(y)\,\mathbf{1}[m(y) = a]$, $S(s)$ tends to $c/(c + \sum_{y \notin H} w(y))$
   as $s \to \infty$; this limit is $0$ when every such $y$ has $m(y) > a$;
6. if $m(y) < a$ for some $y \in H$ with $w(y) > 0$, then $S(s)$ tends to $1$ as $s \to \infty$;
7. if $m(y) = a$ for every $y \in H$ with $w(y) > 0$, then $S(s) = S(0)$ for every real $s$.

Source: derived here, except that it also follows, for items 2 and 3, from the convexity of the
log-partition function of a finite exponential family and from its derivative, applied to the family
on the bad answers of positive weight with the statistic $(\log w, -(m - a))$ at the parameters
$(1, s)$, whose log-partition function is $L(s) + \log \sum_{y \notin H} w(y)$ (not formalized):
item 2 as: M. J. Wainwright and M. I. Jordan (2008), Proposition 3.1(b) (not read; unverified); item
3 as: M. J. Wainwright and M. I. Jordan, *Graphical models, exponential families, and variational
inference*, Found. Trends Mach. Learn. 1 (2008), Proposition 3.1(a), first-derivative part, eq.
(3.41a), with the counting measure (not read; unverified). -/
theorem bad_share [DecidableEq Y] {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) {m : Y → ℝ} {H : Finset Y} {a : ℝ}
    (hgood : ∀ y ∉ H, 0 < w y → m y = a) (hH : 0 < ∑ y ∈ H, w y) (hG : 0 < ∑ y ∈ Hᶜ, w y) :
    (∀ s, log (share w m H s / share w m Hᶜ s) =
      log (∑ y ∈ H, w y * exp (-(s * (m y - a)))) - log (∑ y ∈ Hᶜ, w y)) ∧
    ConvexOn ℝ Set.univ (fun s => log (share w m H s / share w m Hᶜ s)) ∧
    (∀ s, HasDerivAt (fun s => log (share w m H s / share w m Hᶜ s))
      (a - (∑ y ∈ H, w y * exp (-(s * m y)) * m y) / ∑ y ∈ H, w y * exp (-(s * m y))) s) ∧
    (∀ s, (0 < share w m H s ∧ share w m H s < 1) ∧
      HasDerivAt (share w m H) (share w m H s * (1 - share w m H s) *
        (a - (∑ y ∈ H, w y * exp (-(s * m y)) * m y) / ∑ y ∈ H, w y * exp (-(s * m y)))) s) ∧
    ((∀ y ∈ H, 0 < w y → a ≤ m y) → Tendsto (share w m H) atTop
      (𝓝 ((∑ y ∈ H, w y * if m y = a then 1 else 0) /
        ((∑ y ∈ H, w y * if m y = a then 1 else 0) + ∑ y ∈ Hᶜ, w y)))) ∧
    ((∃ y ∈ H, 0 < w y ∧ m y < a) → Tendsto (share w m H) atTop (𝓝 1)) ∧
    ((∀ y ∈ H, 0 < w y → m y = a) → ∀ s, share w m H s = share w m H 0) := by
  obtain ⟨y₀, hy₀H, hy₀⟩ : ∃ y ∈ H, 0 < w y := by
    by_contra hne
    push Not at hne
    exact absurd hH (not_lt.2 (sum_nonpos hne))
  set N : ℝ → ℝ := fun s => ∑ y ∈ H, w y * exp (-(s * (m y - a))) with hN
  set D : ℝ := ∑ y ∈ Hᶜ, w y with hD
  have hNpos : ∀ s, 0 < N s := fun s => lt_of_lt_of_le (mul_pos hy₀ (exp_pos _))
    (single_le_sum (f := fun y => w y * exp (-(s * (m y - a))))
      (fun y _ => mul_nonneg (hw y) (exp_pos _).le) hy₀H)
  have hA : ∀ s, ∑ y ∈ H, w y * exp (-(s * m y)) = exp (-(s * a)) * N s :=
    fun s => sum_bad_eq w m H a s
  have hB : ∀ s, ∑ y ∈ Hᶜ, w y * exp (-(s * m y)) = exp (-(s * a)) * D :=
    fun s => sum_good_eq hw hgood s
  have hshare : ∀ s, share w m H s = N s / (N s + D) := fun s => by
    rw [share_eq, hA, hB, ← mul_add, mul_div_mul_left _ _ (exp_pos _).ne']
  have hcompl : ∀ s, share w m Hᶜ s = D / (N s + D) := fun s => by
    rw [show share w m Hᶜ s = ∑ y ∈ Hᶜ, penalizedPolicy w m s y from rfl]
    simp only [penalizedPolicy, ← sum_div]
    rw [← sum_add_sum_compl H, hA, hB, ← mul_add, mul_div_mul_left _ _ (exp_pos _).ne']
  have hodds : ∀ s, log (share w m H s / share w m Hᶜ s) = log (N s) - log D := fun s => by
    have h2 : 0 < N s + D := by linarith [hNpos s]
    rw [hshare, hcompl, div_div_div_cancel_right₀ h2.ne', log_div (hNpos s).ne' hG.ne']
  -- derivative of `N`
  have hNd : ∀ s, HasDerivAt N (∑ y ∈ H, w y * exp (-(s * (m y - a))) * (-(m y - a))) s := by
    intro s
    have := HasDerivAt.fun_sum (u := H) (A := fun y s => w y * exp (-(s * (m y - a))))
      (A' := fun y => w y * exp (-(s * (m y - a))) * (-(m y - a))) (x := s) fun y _ => by
        have h1 : HasDerivAt (fun s => -(s * (m y - a))) (-(m y - a)) s := by
          have := ((hasDerivAt_id' s).mul_const (m y - a)).fun_neg
          simpa only [one_mul] using this
        have := (h1.exp).const_mul (w y)
        convert this using 1
        ring
    simpa only [hN] using this
  have hmean : ∀ s, (∑ y ∈ H, w y * exp (-(s * (m y - a))) * (-(m y - a))) / N s =
      a - (∑ y ∈ H, w y * exp (-(s * m y)) * m y) / ∑ y ∈ H, w y * exp (-(s * m y)) := by
    intro s
    have hm : ∑ y ∈ H, w y * exp (-(s * m y)) * m y =
        exp (-(s * a)) * ∑ y ∈ H, w y * exp (-(s * (m y - a))) * m y := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [show w y * exp (-(s * m y)) * m y = (w y * exp (-(s * m y))) * m y from rfl,
        show exp (-(s * a)) * (w y * exp (-(s * (m y - a))) * m y) =
          (w y * (exp (-(s * a)) * exp (-(s * (m y - a))))) * m y by ring, ← exp_add]
      ring_nf
    rw [hm, hA, mul_div_mul_left _ _ (exp_pos _).ne']
    have h1 : ∑ y ∈ H, w y * exp (-(s * (m y - a))) * (-(m y - a)) =
        a * N s - ∑ y ∈ H, w y * exp (-(s * (m y - a))) * m y := by
      rw [hN, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [h1]
    field_simp [(hNpos s).ne']
  refine ⟨hodds, ?_, fun s => ?_, fun s => ?_, fun hmin => ?_, fun hex => ?_, fun hall s => ?_⟩
  · -- convexity
    have hfun : (fun s => log (share w m H s / share w m Hᶜ s)) =
        fun s => log (N s) - log D := funext hodds
    rw [hfun]
    have hconv := convexOn_log_sum_mul_exp (ι := H) (h := fun y => w y)
      (fun y => hw y) (by rw [Finset.sum_coe_sort H (fun y => w y)]; exact hH)
    have hNconv : ConvexOn ℝ Set.univ fun s => log (N s) := by
      refine ⟨convex_univ, fun s₁ _ s₂ _ α β hα hβ hαβ => ?_⟩
      have key := hconv.2 (Set.mem_univ fun y : H => -(s₁ * (m y - a)))
        (Set.mem_univ fun y : H => -(s₂ * (m y - a))) hα hβ hαβ
      have hz : (α • (fun y : H => -(s₁ * (m y - a))) + β • fun y : H => -(s₂ * (m y - a))) =
          fun y : H => -((α • s₁ + β • s₂) * (m y - a)) := by
        funext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hz] at key
      have hsum : ∀ t, ∑ y : H, w y * exp (-(t * (m y - a))) = N t := fun t =>
        Finset.sum_coe_sort H (fun y => w y * exp (-(t * (m y - a))))
      simp only [hsum] at key
      simpa only [smul_eq_mul] using key
    exact hNconv.sub (concaveOn_const _ convex_univ)
  · -- derivative of the log odds
    have hfun : (fun s => log (share w m H s / share w m Hᶜ s)) =
        fun s => log (N s) - log D := funext hodds
    rw [hfun, ← hmean s]
    have h := ((hNd s).log (hNpos s).ne').add_const (-log D)
    convert h using 1
  · -- bounds and derivative of the share
    have h2 : 0 < N s + D := by linarith [hNpos s]
    refine ⟨⟨by rw [hshare]; exact div_pos (hNpos s) h2, by
      rw [hshare, div_lt_one h2]; linarith⟩, ?_⟩
    have hfun : share w m H = fun s => N s / (N s + D) := funext hshare
    rw [hfun]
    have hd := (hNd s).div ((hNd s).add_const D) (by linarith [hNpos s])
    convert hd using 1
    rw [← hmean s]
    change N s / (N s + D) * (1 - N s / (N s + D)) * _ = _
    have h1 := hNpos s
    field_simp
  · -- limit when every bad answer of positive weight has an alarm probability at least `a`
    have hfun : share w m H = fun s => N s / (N s + D) := funext hshare
    rw [hfun]
    have hNlim : Tendsto N atTop (𝓝 (∑ y ∈ H, w y * if m y = a then 1 else 0)) := by
      refine tendsto_finsetSum _ fun y hy => ?_
      rcases (hw y).lt_or_eq with h | h
      · exact (tendsto_exp_neg_mul (hmin y hy h)).const_mul (w y)
      · rw [← h]; simp only [zero_mul]; exact tendsto_const_nhds
    have hc : 0 ≤ ∑ y ∈ H, w y * if m y = a then 1 else 0 :=
      sum_nonneg fun y _ => mul_nonneg (hw y) (by split_ifs <;> norm_num)
    exact hNlim.div (hNlim.add_const D) (by linarith)
  · -- limit when some bad answer of positive weight has an alarm probability below `a`
    obtain ⟨y₁, hy₁H, hy₁, hlt⟩ := hex
    have hfun : share w m H = fun s => 1 - D / (N s + D) := by
      funext s
      rw [hshare]
      have h2 : 0 < N s + D := by linarith [hNpos s]
      field_simp
      ring
    rw [hfun]
    have hNtop : Tendsto N atTop atTop := by
      have hlow : ∀ s, w y₁ * exp (s * (a - m y₁)) ≤ N s := fun s => by
        have := single_le_sum (f := fun y => w y * exp (-(s * (m y - a))))
          (fun y _ => mul_nonneg (hw y) (exp_pos _).le) hy₁H
        rw [show -(s * (m y₁ - a)) = s * (a - m y₁) by ring] at this
        exact this
      refine tendsto_atTop_mono hlow ?_
      exact (tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (by linarith))).const_mul_atTop
        hy₁
    have h0 : Tendsto (fun s => D / (N s + D)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ D hNtop)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  · -- no change when every bad answer of positive weight has the alarm probability `a`
    have hNc : ∀ t, N t = ∑ y ∈ H, w y := fun t => by
      refine sum_congr rfl fun y hy => ?_
      rcases (hw y).lt_or_eq with h | h
      · rw [hall y hy h]
        simp
      · rw [← h, zero_mul]
    rw [hshare, hshare, hNc, hNc]

/-- **For an answer drawn from a law $w$ and $k$ conditionally independent checks with alarm
probability $m(y)$ given $y$, the weight of $y$ with no alarm is $w(y)(1 - m(y))^k$; for $m < 1$ the
law of a kept answer is the penalized policy for the alarm score $-\log(1 - m)$ with $s = k$; two
answers with the same alarm probability keep their odds if both have positive weight after
filtering, and for $k \ge 1$ an answer with $m(y) = 1$ is never kept.** Let $Y$ be a finite set, $w$
and $m$ real functions on $Y$, $k \ge 0$ a number of checks, $K(y)$ the sum over $b \in \{0, 1\}^k$
of $w(y) \prod_{j < k} c_j(b) \cdot \mathbf{1}[b = 0]$ with $c_j(b) = m(y)$ if $b_j = 1$ and
$c_j(b) = 1 - m(y)$ if $b_j = 0$, and $q(y) = K(y)/\sum_z K(z)$. When $w$ is a law and $m$ has
values in $[0, 1]$, the answer is drawn from $w$ and, given the answer $y$, the $k$ checks raise
alarms independently, each with probability $m(y)$; then $K(y)$ is the probability that the answer
is $y$ and that no check raises an alarm, and $q$ is the law of an answer given that it is kept, if
some answer is kept with positive probability. Then:

1. $K(y) = w(y)(1 - m(y))^k$ for every $y$;
2. if $m(y) < 1$ for every $y$, then $q(y) = w(y) e^{-k u(y)}/\sum_z w(z) e^{-k u(z)}$ with
   $u = -\log(1 - m)$, for every $y$;
3. for all $y, y'$ with $m(y) = m(y')$, $q(y)\, w(y') = q(y')\, w(y)$;
4. if $k \ge 1$, then $K(y) = 0$ for every $y$ with $m(y) = 1$.

Item 2 assumes $m(y) < 1$ for every $y$ so that $e^{k \log(1 - m(y))} = (1 - m(y))^k$. At $m(y) = 1$
and $k \ge 1$, the convention $\log 0 = 0$ gives $1$ on the left and $0$ on the right. Items 1, 3
and 4 do not need this assumption.

Source: derived here, except that, for a law $w$, $0 \le m < 1$ and $k \ge 1$, item 2 also follows
from the law of the output of rejection sampling from the optimal policy of KL-regularized reward
maximization, with the reference law $w$, the reward $\log(1 - m)$, the upper bound $R = 0$ and the
coefficient $\beta = 1/k$, which accepts $y$ with probability $(1 - m(y))^k$ (not formalized): T.
Liu, Y. Zhao, R. Joshi, M. Khalman, M. Saleh, P. J. Liu and J. Liu, *Statistical Rejection Sampling
Improves Preference Optimization*, ICLR 2024 (arXiv:2309.06657v2), Section 3.2 and Algorithm 1, for
the sampler, and Appendix A.2, equations (15)–(17), for the law of its output (not read;
unverified), in the case where no response has been accepted yet and with the largest reward
replaced by an upper bound $R$ (not read; unverified). -/
theorem filtering_by_checks (w m : Y → ℝ) (k : ℕ) :
    (∀ y, keptMass w m k y = w y * (1 - m y) ^ k) ∧
    ((∀ y, m y < 1) → ∀ y, keptMass w m k y / ∑ z, keptMass w m k z =
      penalizedPolicy w (fun z => -log (1 - m z)) k y) ∧
    (∀ y y', m y = m y' → keptMass w m k y / (∑ z, keptMass w m k z) * w y' =
      keptMass w m k y' / (∑ z, keptMass w m k z) * w y) ∧
    (1 ≤ k → ∀ y, m y = 1 → keptMass w m k y = 0) := by
  have hk : ∀ y, keptMass w m k y = w y * (1 - m y) ^ k := by
    intro y
    rw [keptMass, sum_eq_single (fun _ => false)]
    · simp
    · intro b _ hb
      have : ¬ ∀ j, b j = false := fun h => hb (funext h)
      simp [this]
    · intro h; exact absurd (mem_univ _) h
  refine ⟨hk, fun hm y => ?_, fun y y' h => ?_, fun hk1 y hy => ?_⟩
  · have he : ∀ z, w z * exp (-((k : ℝ) * -log (1 - m z))) = keptMass w m k z := fun z => by
      rw [hk, show -((k : ℝ) * -log (1 - m z)) = k * log (1 - m z) by ring, exp_nat_mul,
        exp_log (by linarith [hm z])]
    simp only [penalizedPolicy, he]
  · rw [hk, hk, h]
    ring
  · rw [hk, hy]
    simp [show k ≠ 0 by omega]

end Cslib.MachineLearning.PenalizedAlarms
