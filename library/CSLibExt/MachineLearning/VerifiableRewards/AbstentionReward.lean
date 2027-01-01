/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
public import MathlibExt.Probability.FiniteProbability

/-!
# Abstention of a KL-regularized policy under 0/1 grading and under a penalty for wrong answers

A model may answer or abstain, saying that it does not know. It is trained to maximize its mean
reward minus a penalty $\beta > 0$ times the relative entropy from a reference model. Which grading
keeps the abstention?

Let $Y$ be a finite set of answers, $\bot$ the abstention and $\pi_0$ a reference law on
$Y \cup \{\bot\}$. A right answer is graded $1$, a wrong one $-c$ and the abstention $0$. If
$q(y) \in [0, 1]$ is the probability that the answer $y$ is right, the mean reward of $y$ is
$f(y) = q(y) - c (1 - q(y))$, and $f(\bot) = 0$. The statements take any real numbers $q(y)$ and
use only the bounds that they name. For $c > -1$ the threshold is $t = c / (1 + c)$: $f(y) \ge 0$
exactly when $q(y) \ge t$, and $f(y) < 0$ exactly when $q(y) < t$. The trained policy is
$\pi_\beta \propto \pi_0 e^{f / \beta}$, the maximizer of the penalized mean reward for
$\beta > 0$, and it abstains with probability
$\pi_\beta(\bot) = \pi_0(\bot) / (\pi_0(\bot) + \sum_y \pi_0(y) e^{f(y)/\beta})$. Below, the
conditions on $q$ are asked only for the answers of positive reference probability, and $f / \beta$
is read as $0$ when $\beta = 0$.

* `trained_none` and `gradedReward_threshold`: the formula for $\pi_\beta(\bot)$, and the
  threshold for $c > -1$.
* `zero_one_grading`: with 0/1 grading ($c = 0$), $\beta \ge 0$ and $q \ge 0$, training never
  raises the probability of abstaining: $\pi_\beta(\bot) \le \pi_0(\bot)$; for $\beta > 0$ and
  $\pi_0(\bot) > 0$, equality holds exactly when $q(y) = 0$ for every answer.
* `penalty_grading`: for $\beta \ge 0$ and $c > -1$, $\pi_\beta(\bot) \ge \pi_0(\bot)$ if
  $q(y) \le t$ for every answer, and $\pi_\beta(\bot) \le \pi_0(\bot)$ if $q(y) \ge t$ for every
  answer.
* `monotone_penalty`: for $\beta \ge 0$ and $q \le 1$, $\pi_\beta(\bot)$ is a nondecreasing
  function of $c$.
* `abstain_tendsto_one`: for $c > -1$, $\pi_0(\bot) > 0$ and $q(y) < t$ for every answer,
  $\pi_\beta(\bot) \to 1$ as $\beta \to 0$ from above.
* `abstain_tendsto_zero`: for $c > -1$ and one answer $y_0$ of positive reference probability with
  $q(y_0) > t$, $\pi_\beta(\bot) \to 0$ as $\beta \to 0$ from above. With 0/1 grading the threshold
  is $0$, so the abstention vanishes as soon as one answer of positive reference probability can be
  right, however unlikely. 

The statements are for one prompt; for several prompts they hold at each prompt.

## Implementation notes

The answers and the abstention form the type of optional answers. For $\beta > 0$ the trained policy
is the KL-regularized optimal policy for one prompt. The comparisons with the reference probability
of abstaining use the weighted sum $\sum_y \pi_0(y) e^{f(y)/\beta}$ and the reference mass $\sum_y
\pi_0(y) = 1 - \pi_0(\bot)$ of the answers. For $c > -1$, the identity $f(y) = (1 + c)(q(y) - t)$
gives the sign of each answer's reward.

## References

* A. T. Kalai, O. Nachum, S. S. Vempala and E. Zhang, *Why Language Models Hallucinate*, 2025,
  arXiv:2509.04664v1, Section 4.2 (pp. 13–14) and Observation 1 (p. 13, proof in Appendix E, p. 33)
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.AbstentionReward

open Finset Real Filter Topology Cslib.MachineLearning.KLRegularizedReward

variable {Y : Type*} [Fintype Y]

/-- **Mean reward of an answer graded with a penalty for wrong answers.** For a finite set $Y$ of
answers, real numbers $q(y)$, $y \in Y$, and a real $c$, the reward of an answer $y$ is $q(y) - c
(1 - q(y))$ and that of the abstention $\bot$ is $0$; when $q(y) \in [0, 1]$ is the probability that
$y$ is right, this is the mean reward with the grades $1$ for a right answer, $-c$ for a wrong one
and $0$ for the abstention.

Source: the grading of A. T. Kalai, O. Nachum, S. S. Vempala and E. Zhang, *Why Language Models
Hallucinate*, 2025, arXiv:2509.04664v1, Section 4.2 (not read; unverified), there with the penalty
$t/(1 - t)$ for a threshold $t$. -/
def gradedReward (q : Y → ℝ) (c : ℝ) : Option Y → ℝ
  | none => 0
  | some y => q y - c * (1 - q y)

/-- **Policy trained with a penalty on the relative entropy from a reference.** For a finite set $Y$
of answers, a probability mass function $\pi_0$ on the answers and the abstention $\bot$, real
numbers $q(y)$ and $c$, and a real $\beta$, let $f(y) = q(y) - c (1 - q(y))$ and $f(\bot) = 0$; the
policy is $\pi_\beta(a) = \pi_0(a) e^{f(a)/\beta} / \sum_b \pi_0(b) e^{f(b)/\beta}$, where $f/\beta$
is read as $0$ when $\beta = 0$.

Source: the law that, for $\beta > 0$, maximizes the mean of $f$ minus $\beta$ times the relative
entropy from $\pi_0$: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn,
*Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023,
Section 4, equation (4), with its derivation in Appendix A.1 of the supplementary material (not
read; unverified); and, for distributions on a finite set, M. Gheshlaghi Azar, M. Rowland, B. Piot,
D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand
Learning from Human Preferences*, AISTATS 2024, Appendix A.1 (not read; unverified). -/
noncomputable def trained (π₀ : PMF (Option Y)) (q : Y → ℝ) (c β : ℝ) : PMF (Option Y) :=
  optimalPolicy (fun p : Unit × Option Y => gradedReward q c p.2) (fun _ => π₀) β ()

/-- **The probability of abstaining after training.** Let $Y$ be a finite set of answers and
$\pi_0$ a probability mass function on the answers and the abstention $\bot$. For real numbers
$q(y)$, $y \in Y$, and $c$, let $f(y) = q(y) - c (1 - q(y))$ and $f(\bot) = 0$: when
$q(y) \in [0, 1]$ is the probability that $y$ is right, this is the mean reward of $y$ with the
grades $1$ for a right answer, $-c$ for a wrong one and $0$ for the abstention. For
$\beta \in \mathbb{R}$ let
$\pi_\beta(a) = \pi_0(a) e^{f(a)/\beta} / \sum_{b} \pi_0(b) e^{f(b)/\beta}$, where $f(a)/\beta$ is
read as $0$ when $\beta = 0$; for $\beta > 0$ this is the law that maximizes the mean of $f$ minus
$\beta$ times the relative entropy from $\pi_0$. Then
$$\pi_\beta(\bot) = \frac{\pi_0(\bot)}{\pi_0(\bot) + \sum_{y \in Y} \pi_0(y)\, e^{f(y)/\beta}}.$$

Source: derived here. That for $\beta > 0$ this law maximizes the mean of $f$ minus $\beta$ times
the relative entropy from $\pi_0$ is known: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S.
Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*,
NeurIPS 2023, Section 4, equation (4), with its derivation in Appendix A.1 of the supplementary
material (not read; unverified); and, for distributions on a finite set, M. Gheshlaghi Azar, M.
Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to
Understand Learning from Human Preferences*, AISTATS 2024, Appendix A.1 (not read; unverified). -/
theorem trained_none (π₀ : PMF (Option Y)) (q : Y → ℝ) (c β : ℝ) :
    (trained π₀ q c β none).toReal = (π₀ none).toReal /
      ((π₀ none).toReal + ∑ y, (π₀ (some y)).toReal * exp ((q y - c * (1 - q y)) / β)) := by
  rw [trained, optimalPolicy_toReal, partitionFunction, Fintype.sum_option]
  simp [gradedReward]

omit [Fintype Y] in
/-- **For a penalty $c > -1$ for wrong answers, the mean reward of an answer is nonnegative exactly
when its probability of being right is at least the threshold $c/(1 + c)$.** For real numbers
$q(y)$, $y \in Y$, and $c > -1$, let $f(y) = q(y) - c (1 - q(y))$ and $t = c / (1 + c)$: when $q(y)
\in [0, 1]$ is the probability that the answer $y$ is right, $f(y)$ is its mean reward with the
grades $1$ for a right answer and $-c$ for a wrong one. Then for every $y \in Y$:

1. $f(y) \ge 0$ if and only if $q(y) \ge t$;
2. $f(y) < 0$ if and only if $q(y) < t$.

Source: items 1 and 2 are known: with a wrong answer penalized by $t/(1 - t)$, answering beats
abstaining exactly when the probability of being right is above $t$, in A. T. Kalai, O. Nachum, S.
S. Vempala and E. Zhang, *Why Language Models Hallucinate*, 2025, arXiv:2509.04664v1, Section 4.2,
pp. 13–14 (not read; unverified); with $c = t/(1 - t)$ this is the threshold $t = c/(1 + c)$. -/
theorem gradedReward_threshold {q : Y → ℝ} {c : ℝ} (hc : -1 < c) (y : Y) :
    (0 ≤ gradedReward q c (some y) ↔ c / (1 + c) ≤ q y) ∧
      (gradedReward q c (some y) < 0 ↔ q y < c / (1 + c)) := by
  have h1 : 0 < 1 + c := by linarith
  simp only [gradedReward]
  constructor
  · rw [div_le_iff₀ h1]
    constructor <;> intro h <;> nlinarith
  · rw [lt_div_iff₀ h1]
    constructor <;> intro h <;> nlinarith

/-! ### Comparisons with the reference -/

-- The mean reward of an answer is `1 + c` times its distance to the threshold.
private lemma reward_eq {c : ℝ} (hc : -1 < c) (x : ℝ) :
    x - c * (1 - x) = (1 + c) * (x - c / (1 + c)) := by
  have h1 : (1 + c) ≠ 0 := by linarith
  field_simp
  ring

-- The masses of the reference sum to one.
private lemma sum_ref (π₀ : PMF (Option Y)) :
    (π₀ none).toReal + ∑ y, (π₀ (some y)).toReal = 1 := by
  have h := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one π₀
  rwa [Fintype.sum_option] at h

-- The denominator of the abstention probability is positive.
private lemma denom_pos (π₀ : PMF (Option Y)) (g : Y → ℝ) :
    0 < (π₀ none).toReal + ∑ y, (π₀ (some y)).toReal * exp (g y) := by
  have h := partitionFunction_pos (fun p : Unit × Option Y => Option.elim p.2 0 g)
    (fun _ => π₀) 1 ()
  simpa [partitionFunction, Fintype.sum_option] using h

-- A smaller weighted sum of the answers gives a larger abstention probability.
private lemma div_le_div_of_sum_le (π₀ : PMF (Option Y)) {g g' : Y → ℝ}
    (h : ∑ y, (π₀ (some y)).toReal * exp (g' y) ≤ ∑ y, (π₀ (some y)).toReal * exp (g y)) :
    (π₀ none).toReal / ((π₀ none).toReal + ∑ y, (π₀ (some y)).toReal * exp (g y)) ≤
      (π₀ none).toReal / ((π₀ none).toReal + ∑ y, (π₀ (some y)).toReal * exp (g' y)) :=
  div_le_div_of_nonneg_left ENNReal.toReal_nonneg (denom_pos π₀ g') (by linarith)

omit [Fintype Y] in
-- Off the support of the reference, a term of the weighted sum is zero.
private lemma term_le_term (π₀ : PMF (Option Y)) {a b : ℝ} (y : Y)
    (h : π₀ (some y) ≠ 0 → a ≤ b) :
    (π₀ (some y)).toReal * exp a ≤ (π₀ (some y)).toReal * exp b := by
  by_cases hy : π₀ (some y) = 0
  · simp [hy]
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (h hy)) ENNReal.toReal_nonneg

/-- **With 0/1 grading, a penalty $\beta \ge 0$ on the relative entropy and nonnegative
probabilities of being right, training does not raise the probability of abstaining; for $\beta > 0$
and a reference that may abstain, it lowers it exactly when one of the answers of positive reference
probability has a positive probability of being right.** Let $Y$ be a finite set of answers and
$\pi_0$ a probability mass function on the answers and the abstention $\bot$. For real numbers
$q(y)$, $y \in Y$, and $c$, let $f(y) = q(y) - c (1 - q(y))$ and $f(\bot) = 0$: when $q(y) \in [0,
1]$ is the probability that $y$ is right, this is the mean reward of $y$ with the grades $1$ for a
right answer, $-c$ for a wrong one and $0$ for the abstention. For $\beta \in \mathbb{R}$ let
$\pi_\beta(a) = \pi_0(a) e^{f(a)/\beta} / \sum_{b} \pi_0(b) e^{f(b)/\beta}$, where $f(a)/\beta$ is
read as $0$ when $\beta = 0$; for $\beta > 0$ this is the law that maximizes the mean of $f$ minus
$\beta$ times the relative entropy from $\pi_0$. Take $c = 0$, let $\beta \ge 0$ and assume $q(y)
\ge 0$ for every $y \in Y$ with $\pi_0(y) \neq 0$. Then:

1. $\pi_\beta(\bot) \le \pi_0(\bot)$;
2. if $\beta > 0$ and $\pi_0(\bot) \neq 0$, then $\pi_\beta(\bot) = \pi_0(\bot)$ if and only if
   $q(y) = 0$ for every $y \in Y$ with $\pi_0(y) \neq 0$.

Source: see A. T. Kalai, O. Nachum, S. S. Vempala and E. Zhang, *Why Language Models Hallucinate*,
2025, arXiv:2509.04664v1, Observation 1, p. 13, with its proof in Appendix E, p. 33 (not read;
unverified), for their binary grading setting. Here an answer beats abstention in expected binary
score exactly when its success probability is positive. Derived here: the statement for the
trained policy and the case of equality, with their proofs. -/
theorem zero_one_grading {π₀ : PMF (Option Y)} {q : Y → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hq : ∀ y, π₀ (some y) ≠ 0 → 0 ≤ q y) :
    (trained π₀ q 0 β none).toReal ≤ (π₀ none).toReal ∧
    (0 < β → π₀ none ≠ 0 →
      ((trained π₀ q 0 β none).toReal = (π₀ none).toReal ↔
        ∀ y, π₀ (some y) ≠ 0 → q y = 0)) := by
  have hform := trained_none π₀ q 0 β
  simp only [zero_mul, sub_zero] at hform
  have hone : ∀ y, (π₀ (some y)).toReal = (π₀ (some y)).toReal * exp (0 : ℝ) := fun y => by
    rw [exp_zero, mul_one]
  have hS : ∑ y, (π₀ (some y)).toReal * exp (0 : ℝ) ≤ ∑ y, (π₀ (some y)).toReal * exp (q y / β) :=
    sum_le_sum fun y _ => term_le_term π₀ y fun hy => div_nonneg (hq y hy) hβ
  have hle := div_le_div_of_sum_le π₀ hS
  simp only [exp_zero, mul_one, sum_ref, div_one] at hle
  refine ⟨hform ▸ hle, fun hβ' h0 => ?_⟩
  have hp0 : 0 < (π₀ none).toReal := ENNReal.toReal_pos h0 (π₀.apply_ne_top _)
  rw [hform, div_eq_iff (denom_pos π₀ fun y => q y / β).ne']
  have hsum := sum_ref π₀
  constructor
  · intro heq y hy
    -- The weighted excess over the reference masses vanishes, so each of its terms does.
    have hzero : ∑ y, (π₀ (some y)).toReal * (exp (q y / β) - 1) = 0 := by
      have h1 : (π₀ none).toReal * ((π₀ none).toReal +
          ∑ y, (π₀ (some y)).toReal * exp (q y / β)) = (π₀ none).toReal * 1 := by
        linarith
      have h2 := mul_left_cancel₀ hp0.ne' h1
      simp only [mul_sub, mul_one, sum_sub_distrib]
      linarith
    have hnn : ∀ y ∈ univ, 0 ≤ (π₀ (some y)).toReal * (exp (q y / β) - 1) := by
      intro y _
      by_cases hy' : π₀ (some y) = 0
      · simp [hy']
      · exact mul_nonneg ENNReal.toReal_nonneg
          (sub_nonneg.2 (one_le_exp (div_nonneg (hq y hy') hβ)))
    have hterm := (sum_eq_zero_iff_of_nonneg hnn).1 hzero y (mem_univ y)
    have hw : (π₀ (some y)).toReal ≠ 0 :=
      (ENNReal.toReal_pos hy (π₀.apply_ne_top _)).ne'
    have he : exp (q y / β) = 1 := by
      have := (mul_eq_zero.1 hterm).resolve_left hw
      linarith
    rw [exp_eq_one_iff, div_eq_zero_iff] at he
    exact he.resolve_right hβ'.ne'
  · intro h
    have hS' : ∑ y, (π₀ (some y)).toReal * exp (q y / β) = ∑ y, (π₀ (some y)).toReal := by
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : π₀ (some y) = 0
      · simp [hy]
      · rw [h y hy, zero_div, exp_zero, mul_one]
    rw [hS', hsum, mul_one]

/-- **With a penalty $c > -1$ for wrong answers and $\beta \ge 0$, the probability of abstaining
does not fall when no one of the answers of positive reference probability is above the threshold
$c/(1 + c)$, and does not rise when no one of them is below it.** Let $Y$ be a finite set of answers
and $\pi_0$ a probability mass function on the answers and the abstention $\bot$. For real numbers
$q(y)$, $y \in Y$, and $c$, let $f(y) = q(y) - c (1 - q(y))$ and $f(\bot) = 0$: when $q(y) \in [0,
1]$ is the probability that $y$ is right, this is the mean reward of $y$ with the grades $1$ for a
right answer, $-c$ for a wrong one and $0$ for the abstention. For $\beta \in \mathbb{R}$ let
$\pi_\beta(a) = \pi_0(a) e^{f(a)/\beta} / \sum_{b} \pi_0(b) e^{f(b)/\beta}$, where $f(a)/\beta$ is
read as $0$ when $\beta = 0$; for $\beta > 0$ this is the law that maximizes the mean of $f$ minus
$\beta$ times the relative entropy from $\pi_0$. Let $\beta \ge 0$ and $c > -1$, and let $t = c /
(1 + c)$. Then:

1. if $q(y) \le t$ for every $y \in Y$ with $\pi_0(y) \neq 0$, then
   $\pi_0(\bot) \le \pi_\beta(\bot)$;
2. if $q(y) \ge t$ for every $y \in Y$ with $\pi_0(y) \neq 0$, then
   $\pi_\beta(\bot) \le \pi_0(\bot)$.

Source: derived here. The grading with $1$ for a right answer, a penalty for a wrong one and $0$ for
abstaining, with the threshold of confidence above which answering pays, is proposed by A. T. Kalai,
O. Nachum, S. S. Vempala and E. Zhang, *Why Language Models Hallucinate*, 2025 (not read;
unverified). -/
theorem penalty_grading {π₀ : PMF (Option Y)} {q : Y → ℝ} {c β : ℝ} (hβ : 0 ≤ β)
    (hc : -1 < c) :
    ((∀ y, π₀ (some y) ≠ 0 → q y ≤ c / (1 + c)) →
      (π₀ none).toReal ≤ (trained π₀ q c β none).toReal) ∧
    ((∀ y, π₀ (some y) ≠ 0 → c / (1 + c) ≤ q y) →
      (trained π₀ q c β none).toReal ≤ (π₀ none).toReal) := by
  have h1 : 0 < 1 + c := by linarith
  rw [trained_none]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hS : ∑ y, (π₀ (some y)).toReal * exp ((q y - c * (1 - q y)) / β) ≤
        ∑ y, (π₀ (some y)).toReal * exp (0 : ℝ) :=
      sum_le_sum fun y _ => term_le_term π₀ y fun hy => by
        rw [reward_eq hc]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos h1.le (sub_nonpos.2 (h y hy))) hβ
    have hle := div_le_div_of_sum_le π₀ hS
    simpa only [exp_zero, mul_one, sum_ref, div_one] using hle
  · have hS : ∑ y, (π₀ (some y)).toReal * exp (0 : ℝ) ≤
        ∑ y, (π₀ (some y)).toReal * exp ((q y - c * (1 - q y)) / β) :=
      sum_le_sum fun y _ => term_le_term π₀ y fun hy => by
        rw [reward_eq hc]
        exact div_nonneg (mul_nonneg h1.le (sub_nonneg.2 (h y hy))) hβ
    have hle := div_le_div_of_sum_le π₀ hS
    simpa only [exp_zero, mul_one, sum_ref, div_one] using hle

/-- **For $\beta \ge 0$ and probabilities of being right at most $1$, the probability of abstaining
is a nondecreasing function of the penalty for wrong answers.** Let $Y$ be a finite set of answers
and $\pi_0$ a probability mass function on the answers and the abstention $\bot$. For real numbers
$q(y)$, $y \in Y$, and $c$, let $f(y) = q(y) - c (1 - q(y))$ and $f(\bot) = 0$: when $q(y) \in [0,
1]$ is the probability that $y$ is right, this is the mean reward of $y$ with the grades $1$ for a
right answer, $-c$ for a wrong one and $0$ for the abstention. For $\beta \in \mathbb{R}$ let
$\pi_\beta(a) = \pi_0(a) e^{f(a)/\beta} / \sum_{b} \pi_0(b) e^{f(b)/\beta}$, where $f(a)/\beta$ is
read as $0$ when $\beta = 0$; for $\beta > 0$ this is the law that maximizes the mean of $f$ minus
$\beta$ times the relative entropy from $\pi_0$. Let $\beta \ge 0$ and assume $q(y) \le 1$ for every
$y \in Y$ with $\pi_0(y) \neq 0$. Then the probability $\pi_\beta(\bot)$, as a function of $c \in
\mathbb{R}$ with $q$ and $\beta$ fixed, is nondecreasing.

Source: derived here. The grading with $1$ for a right answer, a penalty for a wrong one and $0$ for
abstaining, with the threshold of confidence above which answering pays, is proposed by A. T. Kalai,
O. Nachum, S. S. Vempala and E. Zhang, *Why Language Models Hallucinate*, 2025 (not read;
unverified). -/
theorem monotone_penalty {π₀ : PMF (Option Y)} {q : Y → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hq : ∀ y, π₀ (some y) ≠ 0 → q y ≤ 1) :
    Monotone fun c => (trained π₀ q c β none).toReal := by
  intro c c' hcc'
  simp only [trained_none]
  refine div_le_div_of_sum_le π₀ (sum_le_sum fun y _ => term_le_term π₀ y fun hy => ?_)
  refine div_le_div_of_nonneg_right ?_ hβ
  nlinarith [hq y hy]

/-! ### A vanishing penalty -/

/-- **For a penalty $c > -1$ for wrong answers, when all answers of positive reference probability
are below the threshold $c/(1 + c)$ and the reference may abstain, the probability of abstaining
tends to one as the penalty on the relative entropy tends to $0$ from above.** Let $Y$ be a finite
set of answers and $\pi_0$ a probability mass function on the answers and the abstention $\bot$. For
real numbers $q(y)$, $y \in Y$, and $c$, let $f(y) = q(y) - c (1 - q(y))$ and $f(\bot) = 0$: when
$q(y) \in [0, 1]$ is the probability that $y$ is right, this is the mean reward of $y$ with the
grades $1$ for a right answer, $-c$ for a wrong one and $0$ for the abstention. For $\beta \in
\mathbb{R}$ let $\pi_\beta(a) = \pi_0(a) e^{f(a)/\beta} / \sum_{b} \pi_0(b) e^{f(b)/\beta}$, where
$f(a)/\beta$ is read as $0$ when $\beta = 0$; for $\beta > 0$ this is the law that maximizes the
mean of $f$ minus $\beta$ times the relative entropy from $\pi_0$. Let $c > -1$ and $t = c / (1 +
c)$, and assume $\pi_0(\bot) \neq 0$ and $q(y) < t$ for every $y \in Y$ with $\pi_0(y) \neq 0$. Then
$\pi_\beta(\bot) \to 1$ as $\beta \to 0$ with $\beta > 0$.

Source: derived here. The grading with $1$ for a right answer, a penalty for a wrong one and $0$ for
abstaining, with the threshold of confidence above which answering pays, is proposed by A. T. Kalai,
O. Nachum, S. S. Vempala and E. Zhang, *Why Language Models Hallucinate*, 2025 (not read;
unverified). -/
theorem abstain_tendsto_one {π₀ : PMF (Option Y)} {q : Y → ℝ} {c : ℝ} (hc : -1 < c)
    (h0 : π₀ none ≠ 0) (hq : ∀ y, π₀ (some y) ≠ 0 → q y < c / (1 + c)) :
    Tendsto (fun β => (trained π₀ q c β none).toReal) (𝓝[>] 0) (𝓝 1) := by
  have h1 : 0 < 1 + c := by linarith
  have hp0 : 0 < (π₀ none).toReal := ENNReal.toReal_pos h0 (π₀.apply_ne_top _)
  simp only [trained_none]
  -- Each term of the weighted sum of the answers tends to `0`.
  have hterm : ∀ y, Tendsto (fun β => (π₀ (some y)).toReal * exp ((q y - c * (1 - q y)) / β))
      (𝓝[>] 0) (𝓝 0) := by
    intro y
    by_cases hy : π₀ (some y) = 0
    · simp [hy]
    · have hneg : q y - c * (1 - q y) < 0 := by
        rw [reward_eq hc]
        exact mul_neg_of_pos_of_neg h1 (sub_neg.2 (hq y hy))
      have h1 : Tendsto (fun β : ℝ => (q y - c * (1 - q y)) / β) (𝓝[>] 0) atBot := by
        simp only [div_eq_mul_inv]
        exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hneg
      have h2 := (tendsto_exp_atBot.comp h1).const_mul (π₀ (some y)).toReal
      simpa using h2
  have hsum := tendsto_finsetSum univ fun y _ => hterm y
  simp only [sum_const_zero] at hsum
  have h := (tendsto_const_nhds (x := (π₀ none).toReal)).div
    ((tendsto_const_nhds (x := (π₀ none).toReal)).add hsum) (by rw [add_zero]; exact hp0.ne')
  rwa [add_zero, div_self hp0.ne'] at h

/-- **For a penalty $c > -1$ for wrong answers, when one of the answers of positive reference
probability is above the threshold $c/(1 + c)$, the probability of abstaining tends to zero as the
penalty on the relative entropy tends to $0$ from above.** Let $Y$ be a finite set of answers and
$\pi_0$ a probability mass function on the answers and the abstention $\bot$. For real numbers
$q(y)$, $y \in Y$, and $c$, let $f(y) = q(y) - c (1 - q(y))$ and $f(\bot) = 0$: when $q(y) \in [0,
1]$ is the probability that $y$ is right, this is the mean reward of $y$ with the grades $1$ for a
right answer, $-c$ for a wrong one and $0$ for the abstention. For $\beta \in \mathbb{R}$ let
$\pi_\beta(a) = \pi_0(a) e^{f(a)/\beta} / \sum_{b} \pi_0(b) e^{f(b)/\beta}$, where $f(a)/\beta$ is
read as $0$ when $\beta = 0$; for $\beta > 0$ this is the law that maximizes the mean of $f$ minus
$\beta$ times the relative entropy from $\pi_0$. Let $c > -1$ and $t = c / (1 + c)$, and let $y_0
\in Y$ satisfy $\pi_0(y_0) \neq 0$ and $q(y_0) > t$. Then $\pi_\beta(\bot) \to 0$ as $\beta \to 0$
with $\beta > 0$.

Source: derived here. The grading with $1$ for a right answer, a penalty for a wrong one and $0$ for
abstaining, with the threshold of confidence above which answering pays, is proposed by A. T. Kalai,
O. Nachum, S. S. Vempala and E. Zhang, *Why Language Models Hallucinate*, 2025 (not read;
unverified). -/
theorem abstain_tendsto_zero {π₀ : PMF (Option Y)} {q : Y → ℝ} {c : ℝ} (hc : -1 < c) {y₀ : Y}
    (hy₀ : π₀ (some y₀) ≠ 0) (hq : c / (1 + c) < q y₀) :
    Tendsto (fun β => (trained π₀ q c β none).toReal) (𝓝[>] 0) (𝓝 0) := by
  have hpos : 0 < q y₀ - c * (1 - q y₀) := by
    rw [reward_eq hc]
    exact mul_pos (by linarith) (sub_pos.2 hq)
  have hw : 0 < (π₀ (some y₀)).toReal := ENNReal.toReal_pos hy₀ (π₀.apply_ne_top _)
  -- The term of `y₀` tends to infinity.
  have h1 : Tendsto (fun β : ℝ => (q y₀ - c * (1 - q y₀)) / β) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop hpos
  have h2 : Tendsto (fun β => (π₀ (some y₀)).toReal * exp ((q y₀ - c * (1 - q y₀)) / β))
      (𝓝[>] 0) atTop := (tendsto_exp_atTop.comp h1).const_mul_atTop hw
  have h3 := (tendsto_const_nhds (x := (π₀ none).toReal)).div_atTop h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun β => ENNReal.toReal_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  rw [trained_none]
  have hterm0 : 0 < (π₀ (some y₀)).toReal * exp ((q y₀ - c * (1 - q y₀)) / β) :=
    mul_pos hw (exp_pos _)
  refine div_le_div_of_nonneg_left ENNReal.toReal_nonneg hterm0 ?_
  have := single_le_sum (f := fun y => (π₀ (some y)).toReal * exp ((q y - c * (1 - q y)) / β))
    (fun y _ => mul_nonneg ENNReal.toReal_nonneg (exp_pos _).le) (mem_univ y₀)
  linarith [ENNReal.toReal_nonneg (a := π₀ none)]

end Cslib.MachineLearning.VerifiableRewards.AbstentionReward
