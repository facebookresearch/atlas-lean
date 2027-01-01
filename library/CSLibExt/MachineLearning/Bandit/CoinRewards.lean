/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.RegretDecomposition
public import CSLibExt.MachineLearning.Bandit.ThompsonSamplingPosterior
import CSLibExt.MachineLearning.Bandit.DeterministicPolicy
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Tossing a coin for each reward

Many bandit policies are made for rewards $0$ and $1$. A reward $x \in [0, 1]$ can be turned into
such a reward by a coin that shows $1$ with probability $x$. What does such a policy then guarantee
on bandits with rewards in $[0, 1]$, and what do the coins lose?

**Setting.** A stochastic bandit with $k$ arms has reward laws $P_1, \dots, P_k$ on $\mathbb{R}$. In
each round a policy $\pi$ chooses an arm with a law that depends on the arms and the rewards seen so
far, and the reward is drawn from the law of that arm, afresh in every round; the canonical model is
the law of the history of $n$ rounds. The policy with coins draws the coins itself: for each
observed reward $x$ it draws a fresh uniform $U$ independent of the observations and prior
randomization, and reports $1$ if and only if $U \le \bar x = \max(0, \min(x, 1))$; it gives these
coins to $\pi$ in place of the rewards and plays the arm that $\pi$ chooses. As a policy it is
written $\tilde\pi$: the law of its arm given only the arms and the rewards seen so far, the coins
being averaged out. It depends on $\pi$ and not on the reward laws. The Bernoulli bandit of the
clipped means, $\nu^\circ$, pays $1$ on arm $i$ with probability $\int \bar x \, dP_i(x)$, the mean
of $P_i$ when $P_i([0, 1]) = 1$.

* `coinProb`: the clipped reward $\bar x = \max(0, \min(x, 1))$.
* `coinWeight`: the probability $\bar x$ or $1 - \bar x$ that the coin of $x$ shows $1$ or $0$.
* `coinHistory`: the history with the coins in place of the rewards.
* `pathWeight`: the probability $w(h, b)$ that the coins of the rewards of $h$ show $b$ and that
  $\pi$, fed with them, chooses the arms of $h$.
* `totalWeight`: $W(h) = \sum_b w(h, b)$.
* `coinArmProb`: the probability $\tilde\pi(a \mid h)$ that $\pi$ chooses $a$, averaged over the
  coins given the arms and the rewards of $h$, for $W(h) > 0$; it is zero otherwise, while `coinLaw`
  falls back to $\pi$.
* `coinLaw`: the law of the arm of the policy with coins after a history.
* `coinPolicy`: the policy with coins $\tilde\pi$.
* `coinBandit`: the Bernoulli bandit $\nu^\circ$ of the clipped means.
* `IsUnitBandit`: the reward laws satisfy $P_i([0, 1]) = 1$.
* `same_arms`: for every bandit, policy and horizon, the arms of $\tilde\pi$ on $\nu$ have the law
  of the arms of $\pi$ on $\nu^\circ$.
* `same_regret`: for $k \ge 1$ arms and rewards in $[0, 1]$, the means of $\nu^\circ$ are those of
  $\nu$, and the expected numbers of plays and the regret of $\tilde\pi$ on $\nu$ are those of $\pi$
  on $\nu^\circ$.
* `binary_rewards`: on a Bernoulli bandit, the arms of $\tilde\pi$ have the law of the arms of
  $\pi$.
* `equal_suprema`: for $k \ge 1$ arms and every horizon $n$, the supremum of the regret of
  $\tilde\pi$ over bandits with rewards in $[0, 1]$ is the supremum of the regret of $\pi$ over
  Bernoulli bandits, and the minimax regrets of the two classes are equal.
* `sureBandit`: two arms that pay $1/2$ and $3/5$ with probability one.
* `tryBothArm`: the rule that plays the first arm, then the second arm, then the arm with the larger
  reward, ties to the first arm.
* `tryBoth`: the policy that follows this rule.
* `what_coins_lose`: for $n \ge 2$, on the two sure arms, the regret is $1/10$ without coins and
  $\frac{1}{10}(1 + (n - 2)\frac{7}{10})$ with coins.

**Reading.** For a guarantee over all bandits with rewards in $[0, 1]$, it is enough to study
rewards $0$ and $1$: with $k \ge 1$ arms and $n$ rounds, the supremum of the regret of the policy
with coins over bandits with rewards in $[0, 1]$ is the supremum of the regret of the policy over
Bernoulli bandits, and the minimax regrets of the two classes are equal. So a bound on the regret of
$\pi$ over $n$ rounds that holds on every Bernoulli bandit with $k \ge 1$ arms holds for $\tilde\pi$
on every bandit with rewards in $[0, 1]$. For one given problem the coins throw information away: on
two arms with the sure rewards $1/2$ and $3/5$ and for every $n \ge 2$, the policy that plays each
arm once and then the arm with the larger reward, ties to the first arm, loses $1/10$, while its
policy with coins loses $\frac{1}{10}(1 + (n - 2)\frac{7}{10})$.

**Not claimed:** statements on other quantities than the law of the arms and the expected numbers of
plays and the regret that it gives, the regret for rewards outside $[0, 1]$, for which the coins see
clipped rewards and the rewards must be rescaled first, and coins for rewards that arrive late.

## References

* S. Agrawal and N. Goyal, *Analysis of Thompson Sampling for the Multi-armed Bandit Problem*,
  Conference on Learning Theory (COLT), 2012 (arXiv:1111.1797v3), Section 1.2 and Algorithm 2, p. 3.
* S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017,
  DOI 10.1145/3088510; corrected author copy
  http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §1.2 (pp. A:3–A:4) and Algorithm 1 (p.
  A:4) (Thompson Sampling using Beta priors for the Bernoulli bandit, and the coin toss for rewards
  in $[0, 1]$, p. A:4) (not read; unverified).
* Anna R. Karlin and Yuval Peres, [*Game Theory,
  Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December
  13, 2016, §18.5.1, Theorem 18.5.1 and Corollary 18.5.3, pp. 323–324 (not read; unverified).
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, Exercise
  36.13, p. 476.
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.CoinRewards

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

variable {k : ℕ}

/-- **The reward clipped to the unit interval.** For a real number $x$,
$\bar x = \max(0, \min(x, 1))$, which is $x$ when $0 \le x \le 1$. It is the probability that the
coin tossed for the reward $x$ shows $1$.

Source: introduced here. -/
noncomputable def coinProb (x : ℝ) : ℝ := max 0 (min x 1)

/-- **Probability that the coin of a reward shows a given bit.** For a real number $x$ and a bit
$b \in \{0, 1\}$, the number $c(x, b)$ equal to $\bar x$ if $b = 1$ and to $1 - \bar x$ if $b = 0$,
where $\bar x = \max(0, \min(x, 1))$: the probability that a coin that shows $1$ with probability
$\bar x$ shows $b$.

Source: introduced here. -/
noncomputable def coinWeight (x : ℝ) (b : Bool) : ℝ := if b then coinProb x else 1 - coinProb x

/-- **The history with coins in place of the rewards.** For a history
$h = ((a_1, x_1), \dots, (a_t, x_t))$ of $t$ rounds of a bandit with $k$ arms and bits
$b = (b_1, \dots, b_t) \in \{0, 1\}^t$, the history $((a_1, b_1), \dots, (a_t, b_t))$, with the same
arms and the reward $b_s$ in round $s$.

Source: introduced here. -/
def coinHistory {t : ℕ} (h : History k t) (b : Fin t → Bool) : History k t :=
  fun s => ((h s).1, if b s then 1 else 0)

/-- **Weight of the arms and the coins of a history.** Let $\pi$ be a policy for $k$ arms, where
$\pi_s(a \mid g)$ is the probability that it chooses the arm $a$ in round $s$ after the history $g$
of the first $s - 1$ rounds. For a history $h = ((a_1, x_1), \dots, (a_t, x_t))$ and bits
$b \in \{0, 1\}^t$,

$$w(h, b) = \prod_{s=1}^{t} \pi_s\big(a_s \mid (a_r, b_r)_{r < s}\big) \, c(x_s, b_s),$$

where $c(x, 1) = \bar x$, $c(x, 0) = 1 - \bar x$ and $\bar x = \max(0, \min(x, 1))$. It is the
probability that independent coins tossed for the rewards $x_1, \dots, x_t$, the coin of $x$ showing
$1$ with probability $\bar x$, show $b$ and that $\pi$, which receives these coins in place of the
rewards, chooses the arms $a_1, \dots, a_t$.

Source: introduced here. -/
noncomputable def pathWeight (π : Policy k) {t : ℕ} (h : History k t) (b : Fin t → Bool) : ℝ :=
  ∏ s : Fin t, (π.kernel s (Fin.take s s.isLt.le (coinHistory h b))).real {(h s).1} *
    coinWeight (h s).2 (b s)

/-- **Total weight of a history.** Let $\pi$ be a policy for $k$ arms and $h$ a history of $t$
rounds with arms $a_1, \dots, a_t$. For bits $b \in \{0, 1\}^t$ let $w(h, b)$ be the probability
that independent coins tossed for the rewards of $h$, the coin of $x$ showing $1$ with probability
$\bar x = \max(0, \min(x, 1))$, show $b$ and that $\pi$, which receives these coins in place of the
rewards, chooses $a_1, \dots, a_t$. The total weight is $W(h) = \sum_{b \in \{0, 1\}^t} w(h, b)$,
the probability that $\pi$, fed with such coins, chooses the arms of $h$.

Source: introduced here. -/
noncomputable def totalWeight (π : Policy k) {t : ℕ} (h : History k t) : ℝ :=
  ∑ b, pathWeight π h b

/-- **Probability that the policy with coins chooses an arm.** Let $\pi$ be a policy for $k$ arms,
where $\pi_s(a \mid g)$ is the probability that it chooses the arm $a$ in round $s$ after the
history $g$ of the first $s - 1$ rounds, and let $h$ be a history of $t$ rounds with arms
$a_1, \dots, a_t$. For bits $b \in \{0, 1\}^t$ let $w(h, b)$ be the probability that independent
coins tossed for the rewards of $h$, the coin of $x$ showing $1$ with probability
$\bar x = \max(0, \min(x, 1))$, show $b$ and that $\pi$, which receives these coins in place of the
rewards, chooses $a_1, \dots, a_t$, and let $W(h) = \sum_b w(h, b)$. For an arm $a$,

$$\tilde\pi(a \mid h) = \frac{1}{W(h)} \sum_{b \in \{0, 1\}^t} w(h, b) \,
\pi_{t+1}\big(a \mid (a_s, b_s)_{s \le t}\big),$$

the probability that $\pi$ chooses $a$ in round $t + 1$, averaged over the coins given the arms and
the rewards of $h$; it is $0$ when $W(h) = 0$.

Source: introduced here. -/
noncomputable def coinArmProb (π : Policy k) {t : ℕ} (h : History k t) (a : Fin k) : ℝ :=
  (∑ b, pathWeight π h b * (π.kernel t (coinHistory h b)).real {a}) / totalWeight π h

-- The clipped reward lies in `[0, 1]`.
private theorem coinProb_mem (x : ℝ) : 0 ≤ coinProb x ∧ coinProb x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

-- Clipping does not change a number of the unit interval.
private theorem coinProb_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : coinProb x = x := by
  rw [coinProb, min_eq_left hx.2, max_eq_right hx.1]

-- The probability of a coin outcome is nonnegative.
private theorem coinWeight_nonneg (x : ℝ) (b : Bool) : 0 ≤ coinWeight x b := by
  cases b <;> simp [coinWeight, (coinProb_mem x).1, (coinProb_mem x).2]

-- The probabilities of the two coin outcomes sum to one.
private theorem sum_coinWeight (x : ℝ) : ∑ b, coinWeight x b = 1 := by
  simp [coinWeight]

-- Clipping is measurable.
private theorem measurable_coinProb : Measurable coinProb :=
  (continuous_const.max (continuous_id.min continuous_const)).measurable

-- The probability of a coin outcome is measurable in the reward.
private theorem measurable_coinWeight (b : Bool) : Measurable fun x => coinWeight x b := by
  cases b
  · exact measurable_const.sub measurable_coinProb
  · exact measurable_coinProb

-- Weights are nonnegative.
private theorem pathWeight_nonneg (π : Policy k) {t : ℕ} (h : History k t) (b : Fin t → Bool) :
    0 ≤ pathWeight π h b :=
  Finset.prod_nonneg fun _ _ => mul_nonneg measureReal_nonneg (coinWeight_nonneg _ _)

-- Total weights are nonnegative.
private theorem totalWeight_nonneg (π : Policy k) {t : ℕ} (h : History k t) :
    0 ≤ totalWeight π h :=
  Finset.sum_nonneg fun b _ => pathWeight_nonneg π h b

-- Putting the coins in place of the rewards is measurable.
private theorem measurable_coinHistory {t : ℕ} (b : Fin t → Bool) :
    Measurable fun h : History k t => coinHistory h b :=
  measurable_pi_iff.2 fun s => ((measurable_pi_apply s).fst).prodMk measurable_const

-- The probability that a kernel gives to the arm read off the history is measurable.
private theorem measurable_kernel_real {t : ℕ} {α : Type*} [MeasurableSpace α]
    (κ : Kernel α (Fin k))
    {g : History k t → α} (hg : Measurable g) {f : History k t → Fin k} (hf : Measurable f) :
    Measurable fun h => (κ (g h)).real {f h} := by
  have : (fun h => (κ (g h)).real {f h}) =
      fun h => ∑ a, if f h = a then (κ (g h)).real {a} else 0 := by
    funext h
    simp
  rw [this]
  refine Finset.measurable_sum _ fun a _ => Measurable.ite (hf (measurableSet_singleton a))
    ((κ.measurable_coe (measurableSet_singleton a)).ennreal_toReal.comp hg) measurable_const

-- The weight is measurable in the history.
private theorem measurable_pathWeight (π : Policy k) {t : ℕ} (b : Fin t → Bool) :
    Measurable fun h : History k t => pathWeight π h b := by
  refine Finset.measurable_prod _ fun s _ => Measurable.mul ?_ ?_
  · exact measurable_kernel_real _ ((History.measurable_take _ _).comp (measurable_coinHistory b))
      (measurable_pi_apply s).fst
  · exact (measurable_coinWeight (b s)).comp (measurable_pi_apply s).snd

-- The total weight is measurable in the history.
private theorem measurable_totalWeight (π : Policy k) {t : ℕ} :
    Measurable fun h : History k t => totalWeight π h :=
  Finset.measurable_sum _ fun b _ => measurable_pathWeight π b

-- The probability of an arm with coins is measurable in the history.
private theorem measurable_coinArmProb (π : Policy k) {t : ℕ} (a : Fin k) :
    Measurable fun h : History k t => coinArmProb π h a :=
  (Finset.measurable_sum _ fun b _ => (measurable_pathWeight π b).mul
    ((((π.kernel t).measurable_coe (measurableSet_singleton a)).ennreal_toReal).comp
      (measurable_coinHistory b))).div (measurable_totalWeight π)

-- The probability of an arm with coins is nonnegative.
private theorem coinArmProb_nonneg (π : Policy k) {t : ℕ} (h : History k t) (a : Fin k) :
    0 ≤ coinArmProb π h a :=
  div_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg (pathWeight_nonneg π h b)
    measureReal_nonneg) (totalWeight_nonneg π h)

-- The probabilities of the arms with coins sum to one when the total weight is positive.
private theorem sum_coinArmProb (π : Policy k) {t : ℕ} (h : History k t)
    (hW : 0 < totalWeight π h) : ∑ a, coinArmProb π h a = 1 := by
  simp only [coinArmProb, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_measureReal_singleton, Finset.coe_univ, probReal_univ,
    mul_one]
  exact div_self hW.ne'

/-- **Law of the arm chosen by the policy with coins.** Let $\pi$ be a policy for $k$ arms and $h$ a
history of $t$ rounds. Let $W(h)$ be the probability that $\pi$ chooses the arms of $h$ when it
receives, in place of each reward $x$ of $h$, an independent coin that shows $1$ with probability
$\bar x = \max(0, \min(x, 1))$, and for an arm $a$ let $\tilde\pi(a \mid h)$ be the probability that
$\pi$ then chooses $a$ in round $t + 1$, averaged over the coins given the arms and the rewards of
$h$. If $W(h) > 0$, the law is the law on the arms that gives the arm $a$ the probability
$\tilde\pi(a \mid h)$; if $W(h) = 0$, it is the law of the arm chosen by $\pi$ after $h$.

Source: introduced here. -/
noncomputable def coinLaw (π : Policy k) {t : ℕ} (h : History k t) : Measure (Fin k) :=
  if 0 < totalWeight π h then ∑ a, ENNReal.ofReal (coinArmProb π h a) • Measure.dirac a
  else π.kernel t h

/-- **The law of the arm chosen by the policy with coins depends measurably on the history.** Let
$\pi$ be a policy for $k$ arms and, for a history $h$ of $t$ rounds, let the law of the arm chosen
by the policy with coins be the law on the arms that gives the arm $a$ the probability that $\pi$
chooses $a$ in round $t + 1$, averaged over independent coins tossed for the rewards of $h$, the
coin of $x$ showing $1$ with probability $\max(0, \min(x, 1))$, given the arms of $h$; when $\pi$
cannot choose the arms of $h$ with such coins, it is the law of the arm chosen by $\pi$ after $h$.
Then for every $t$ this law is a measurable function of the history $h$ of $t$ rounds, for the
measurable structure of the histories and the Giry structure of the laws on the arms.

Source: derived here. -/
theorem measurable_coinLaw (π : Policy k) (t : ℕ) :
    Measurable fun h : History k t => coinLaw π h := by
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_totalWeight π)) ?_
    (π.kernel t).measurable
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  exact Finset.measurable_sum _ fun a _ =>
    (ENNReal.measurable_ofReal.comp (measurable_coinArmProb π a)).mul_const _

/-- **The law of the arm chosen by the policy with coins is a probability law.** Let $\pi$ be a
policy for $k$ arms and, for a history $h$ of $t$ rounds, let the law of the arm chosen by the
policy with coins be the law on the arms that gives the arm $a$ the probability that $\pi$ chooses
$a$ in round $t + 1$, averaged over independent coins tossed for the rewards of $h$, the coin of $x$
showing $1$ with probability $\max(0, \min(x, 1))$, given the arms of $h$; when $\pi$ cannot choose
the arms of $h$ with such coins, it is the law of the arm chosen by $\pi$ after $h$. Then for every
history $h$ this law has total mass $1$.

Source: derived here. -/
theorem isProbabilityMeasure_coinLaw (π : Policy k) {t : ℕ} (h : History k t) :
    IsProbabilityMeasure (coinLaw π h) := by
  unfold coinLaw
  split_ifs with hW
  · refine ⟨?_⟩
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => coinArmProb_nonneg π h a,
      sum_coinArmProb π h hW, ENNReal.ofReal_one]
  · infer_instance

-- The law of the arm with coins gives each arm its probability.
private theorem coinLaw_real (π : Policy k) {t : ℕ} (h : History k t) (hW : 0 < totalWeight π h)
    (a : Fin k) : (coinLaw π h).real {a} = coinArmProb π h a := by
  simp only [coinLaw, hW, ↓reduceIte, measureReal_def, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Measure.dirac_apply', hb.symm])
    (by simp), Measure.dirac_apply_of_mem rfl, mul_one,
    ENNReal.toReal_ofReal (coinArmProb_nonneg π h a)]

/-- **Policy with coins.** For a policy $\pi$ for $k$ arms, the policy $\tilde\pi$ that chooses the
arm of round $t + 1$ after a history $h$ of $t$ rounds with the following law. A player tosses,
itself, for every reward $x$ it receives an independent coin that shows $1$ with probability
$\bar x = \max(0, \min(x, 1))$, gives the coins to $\pi$ in place of the rewards and plays the arm
that $\pi$ chooses; the law of $\tilde\pi$ after $h$ gives the arm $a$ the probability that $\pi$
chooses $a$, averaged over the coins given only the arms and the rewards of $h$. When, with such
coins, $\pi$ cannot choose the arms of $h$, the law is that of the arm chosen by $\pi$ after $h$.
The policy $\tilde\pi$ depends on $\pi$ only, not on the reward laws.

Source: the policy that tosses, for each reward in $[0, 1]$, a coin with bias equal to the reward
and gives the coins in place of the rewards to a policy for the rewards $0$ and $1$ is defined, for
Thompson sampling, in S. Agrawal and N. Goyal, *Analysis of Thompson Sampling for the Multi-armed
Bandit Problem*, Conference on Learning Theory (COLT), 2012 (arXiv:1111.1797v3), Section 1.2 and
Algorithm 2, p. 3, and in S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson
Sampling*, Journal of the ACM 64(5), 2017, DOI 10.1145/3088510, §1.2 and Algorithm 1, p. A:4.
Introduced here: the form for every policy with the coins averaged out given the arms and the
rewards, the clipping of the rewards to $[0, 1]$, and the law of the arm of $\pi$ after a history
that $\pi$ cannot produce with such coins. The same averaging over coins tossed for the past losses,
for binary losses in prediction with expert advice, is in A. R. Karlin and Y. Peres, *Game Theory,
Alive*, American Mathematical Society, 2017, authors' version of December 13, 2016, §18.5.1, Theorem
18.5.1 and Corollary 18.5.3, pp. 323–324. -/
noncomputable def coinPolicy (π : Policy k) : Policy k where
  kernel t := ⟨fun h => coinLaw π h, measurable_coinLaw π t⟩
  isMarkovKernel_kernel _ := ⟨fun h => isProbabilityMeasure_coinLaw π h⟩

/-- **Bernoulli bandit of the clipped means.** For a stochastic bandit $\nu = (P_1, \dots, P_k)$
with reward laws $P_i$ on $\mathbb{R}$, the Bernoulli bandit $\nu^\circ$ whose arm $i$ pays the
reward $1$ with probability $p_i = \int \max(0, \min(x, 1)) \, dP_i(x)$ and the reward $0$ with
probability $1 - p_i$. When $P_i([0, 1]) = 1$, the number $p_i$ is the mean of $P_i$.

Source: for reward laws on $[0, 1]$, the Bernoulli bandit with the same means of S. Agrawal and N.
Goyal, *Analysis of Thompson Sampling for the Multi-armed Bandit Problem*, Conference on Learning
Theory (COLT), 2012 (arXiv:1111.1797v3), Section 1.2 and Algorithm 2, p. 3. Introduced here: the
clipping, for reward laws on $\mathbb R$. -/
noncomputable def coinBandit (ν : StochasticBandit k) : StochasticBandit k :=
  bernoulliEnvironment fun i => ∫ x, coinProb x ∂ν.law i

/-- **Bandit with rewards in the unit interval.** A stochastic bandit with $k$ arms and reward laws
$P_1, \dots, P_k$ on $\mathbb{R}$ such that $P_i([0, 1]) = 1$ for every arm $i$.

Source: introduced here. -/
def IsUnitBandit (ν : StochasticBandit k) : Prop :=
  ∀ i, ∀ᵐ x ∂ν.law i, x ∈ Set.Icc (0 : ℝ) 1

/-! ### The law of the arms -/

-- The arms of a history.
private def arms {t : ℕ} (h : History k t) : Fin t → Fin k := fun s => (h s).1

-- Reading the arms off a history is measurable.
private theorem measurable_arms {t : ℕ} : Measurable (arms : History k t → Fin t → Fin k) :=
  measurable_pi_iff.2 fun s => (measurable_pi_apply s).fst

-- The arms after one more round.
private theorem arms_snoc {t : ℕ} (h : History k t) (y : Fin k × ℝ) :
    arms (Fin.snoc h y : History k (t + 1)) = Fin.snoc (arms h) y.1 := by
  funext s
  induction s using Fin.lastCases with
  | last => simp [arms]
  | cast s => simp [arms]

-- The history whose rewards are the given means.
private def meanHistory {t : ℕ} (p : Fin k → ℝ) (a : Fin t → Fin k) : History k t :=
  fun s => (a s, p (a s))

-- The history with coins after one more round.
private theorem coinHistory_snoc {t : ℕ} (h : History k t) (y : Fin k × ℝ) (b : Fin t → Bool)
    (e : Bool) :
    coinHistory (Fin.snoc h y : History k (t + 1)) (Fin.snoc b e) =
      Fin.snoc (coinHistory h b) (y.1, if e then 1 else 0) := by
  funext s
  induction s using Fin.lastCases with
  | last => simp [coinHistory]
  | cast s => simp [coinHistory]

-- The history with coins depends on the arms of the history only.
private theorem coinHistory_congr {t : ℕ} {h h' : History k t} (hh : arms h = arms h')
    (b : Fin t → Bool) : coinHistory h b = coinHistory h' b := by
  funext s
  simp only [coinHistory]
  rw [show (h s).1 = (h' s).1 from congrFun hh s]

-- The first rounds of a history are not changed by one more round.
private theorem take_castSucc_snoc {t : ℕ} (v : History k t) (z : Fin k × ℝ) (s : Fin t) :
    (Fin.take (s.castSucc : ℕ) s.castSucc.isLt.le (Fin.snoc v z : History k (t + 1)) :
      History k s) = Fin.take s s.isLt.le v := by
  funext i
  simp only [Fin.take_apply]
  exact Fin.snoc_castSucc (α := fun _ => Fin k × ℝ) (p := v) (x := z) (Fin.castLE s.isLt.le i)

-- The first `t` rounds of a history of `t + 1` rounds.
private theorem take_last_snoc {t : ℕ} (v : History k t) (z : Fin k × ℝ) :
    (Fin.take ((Fin.last t : Fin (t + 1)) : ℕ) (Fin.last t).isLt.le
      (Fin.snoc v z : History k (t + 1)) : History k t) = v := by
  funext i
  simp only [Fin.take_apply]
  exact Fin.snoc_castSucc (α := fun _ => Fin k × ℝ) (p := v) (x := z) i

-- The weight of a path after one more round.
private theorem pathWeight_snoc (π : Policy k) {t : ℕ} (h : History k t) (y : Fin k × ℝ)
    (b : Fin t → Bool) (e : Bool) :
    pathWeight π (Fin.snoc h y : History k (t + 1)) (Fin.snoc b e) =
      pathWeight π h b * ((π.kernel t (coinHistory h b)).real {y.1} * coinWeight y.2 e) := by
  simp only [pathWeight, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    coinHistory_snoc]
  congr 1
  · refine Finset.prod_congr rfl fun s _ => ?_
    rw [take_castSucc_snoc]
    rfl
  · rw [take_last_snoc]
    rfl

-- The history with the means after one more round.
private theorem meanHistory_snoc {t : ℕ} (p : Fin k → ℝ) (a : Fin t → Fin k) (c : Fin k) :
    meanHistory p (Fin.snoc a c : Fin (t + 1) → Fin k) =
      Fin.snoc (meanHistory p a) (c, p c) := by
  funext s
  induction s using Fin.lastCases with
  | last => simp [meanHistory]
  | cast s => simp [meanHistory]

-- Sums over the tuples of length `t + 1` split into the first `t` entries and the last one.
private theorem sum_snoc {α : Type*} [Fintype α] {t : ℕ} (f : (Fin (t + 1) → α) → ℝ) :
    ∑ v, f v = ∑ v : Fin t → α, ∑ c, f (Fin.snoc v c) := by
  rw [← (Fin.snocEquiv fun _ => α).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

-- A bounded measurable function is integrable for a finite measure.
private theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

-- One round of the canonical law: the arm of round `t + 1` and its reward.
private theorem integral_canonicalLaw_succ (ν : StochasticBandit k) (ρ : Policy k) (t : ℕ)
    {F : History k (t + 1) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ h, |F h| ≤ C) :
    ∫ h, F h ∂canonicalLaw ν ρ (t + 1) =
      ∫ h, ∑ a, (ρ.kernel t h).real {a} * ∫ x, F (Fin.snoc h (a, x)) ∂ν.law a
        ∂canonicalLaw ν ρ t := by
  have hF' : Measurable fun q : (History k t × Fin k) × ℝ => F (Fin.snoc q.1.1 (q.1.2, q.2)) :=
    hF.comp (History.measurable_snoc t)
  have hG : Measurable fun q : History k t × Fin k =>
      ∫ x, F (Fin.snoc q.1 (q.2, x)) ∂ν.rewardKernel t q :=
    (hF'.stronglyMeasurable.integral_kernel_prod_right').measurable
  rw [canonicalLaw_succ, integral_map (History.measurable_snoc t).aemeasurable
    hF.aestronglyMeasurable, Measure.integral_compProd (integrable_of_abs_le hF' fun q => hC _),
    Measure.integral_compProd (integrable_of_abs_le hG (C := C) fun q => ?_)]
  · refine integral_congr_ae (ae_of_all _ fun h => ?_)
    dsimp only
    rw [integral_fintype Integrable.of_finite]
    simp [smul_eq_mul]
  · rw [← Real.norm_eq_abs]
    have hb : ∀ᵐ x ∂ν.rewardKernel t q, ‖F (Fin.snoc q.1 (q.2, x))‖ ≤ C :=
      ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hC _)
    refine (norm_integral_le_of_norm_le_const hb).trans ?_
    simp

-- The weights of the paths of `t` rounds sum to one.
private theorem sum_pathWeight_meanHistory (π : Policy k) {p : Fin k → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ t, ∑ a : Fin t → Fin k, ∑ b, pathWeight π (meanHistory p a) b = 1
  | 0 => by simp [pathWeight]
  | t + 1 => by
    calc ∑ a : Fin (t + 1) → Fin k, ∑ b, pathWeight π (meanHistory p a) b
        = ∑ a : Fin t → Fin k, ∑ c, ∑ b : Fin t → Bool, ∑ e : Bool,
            pathWeight π (meanHistory p (Fin.snoc a c)) (Fin.snoc b e) := by
          rw [sum_snoc (α := Fin k)]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
            sum_snoc (α := Bool) _
      _ = ∑ a : Fin t → Fin k, ∑ b : Fin t → Bool, pathWeight π (meanHistory p a) b *
            ∑ c, ∑ e : Bool,
              (π.kernel t (coinHistory (meanHistory p a) b)).real {c} * coinWeight (p c) e := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [meanHistory_snoc, pathWeight_snoc, Finset.mul_sum]
      _ = 1 := by
          simp only [← Finset.mul_sum, sum_coinWeight, mul_one, sum_measureReal_singleton,
            Finset.coe_univ, probReal_univ]
          exact sum_pathWeight_meanHistory π hp t

-- An induction along the rounds: integrals of functions that follow the paths.
private theorem integral_eq_pathWeight (ν : StochasticBandit k) (ρ π : Policy k)
    (p : Fin k → ℝ) (G : ∀ t, (Fin t → Fin k) → (Fin t → Bool) → History k t → ℝ)
    (hG0 : ∀ a b h, G 0 a b h = 1) (hmeas : ∀ t a b, Measurable (G t a b))
    (hbd : ∀ t a b h, |G t a b h| ≤ 1)
    (hstep : ∀ t a b (c : Fin k) (e : Bool) (h : History k t),
      ∑ a', (ρ.kernel t h).real {a'} *
          ∫ x, G (t + 1) (Fin.snoc a c) (Fin.snoc b e) (Fin.snoc h (a', x)) ∂ν.law a' =
        G t a b h * ((π.kernel t (coinHistory (meanHistory p a) b)).real {c} *
          coinWeight (p c) e)) :
    ∀ t a b, ∫ h, G t a b h ∂canonicalLaw ν ρ t = pathWeight π (meanHistory p a) b
  | 0, a, b => by simp [hG0, pathWeight]
  | t + 1, a, b => by
    rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b,
      integral_canonicalLaw_succ ν ρ t (hmeas _ _ _) (hbd _ _ _)]
    simp_rw [hstep]
    rw [integral_mul_const, integral_eq_pathWeight ν ρ π p G hG0 hmeas hbd hstep t,
      meanHistory_snoc, pathWeight_snoc]

-- The integral of the indicator of a point.
private theorem integral_ite_eq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [DecidableEq α] (μ : Measure α) (r : α) :
    ∫ x, (if x = r then (1 : ℝ) else 0) ∂μ = μ.real {r} := by
  rw [← integral_indicator_one (measurableSet_singleton r)]
  congr 1
  funext x
  by_cases hx : x = r <;> simp [hx, Set.indicator]

-- From the paths to the law of the arms.
private theorem measureReal_arms_eq {t : ℕ} (μ : Measure (History k t)) [IsProbabilityMeasure μ]
    (G : (Fin t → Fin k) → (Fin t → Bool) → History k t → ℝ) (hmeas : ∀ a b, Measurable (G a b))
    (hnn : ∀ a b h, 0 ≤ G a b h) (hle : ∀ a h, ∑ b, G a b h ≤ if arms h = a then 1 else 0)
    (htot : ∑ a, ∑ b, ∫ h, G a b h ∂μ = 1) (a : Fin t → Fin k) :
    μ.real (arms ⁻¹' {a}) = ∑ b, ∫ h, G a b h ∂μ := by
  classical
  have hle1 : ∀ a b h, G a b h ≤ 1 := fun a b h => by
    have h1 := (Finset.single_le_sum (fun b' _ => hnn a b' h) (Finset.mem_univ b)).trans (hle a h)
    split_ifs at h1 <;> linarith
  have hbd : ∀ a b h, |G a b h| ≤ 1 := fun a b h => by
    rw [abs_of_nonneg (hnn a b h)]; exact hle1 a b h
  have hI : ∀ a, Integrable (fun h : History k t => if arms h = a then (1 : ℝ) else 0) μ :=
    fun a => integrable_of_abs_le (Measurable.ite (measurable_arms (measurableSet_singleton a))
      measurable_const measurable_const) (C := 1) fun h => by split_ifs <;> simp
  have hG : ∀ a b, Integrable (G a b) μ := fun a b => integrable_of_abs_le (hmeas a b) (hbd a b)
  have hreal : ∀ a, μ.real (arms ⁻¹' {a}) =
      ∫ h, (if arms h = a then (1 : ℝ) else 0) ∂μ := fun a => by
    rw [← integral_indicator_one (measurable_arms (measurableSet_singleton a))]
    congr 1
    funext h
    by_cases hh : arms h = a <;> simp [hh, Set.indicator]
  have hD0 : ∀ a, 0 ≤ ∫ h, ((if arms h = a then (1 : ℝ) else 0) - ∑ b, G a b h) ∂μ :=
    fun a => integral_nonneg fun h => sub_nonneg.2 (hle a h)
  have hDa : ∀ a, ∫ h, ((if arms h = a then (1 : ℝ) else 0) - ∑ b, G a b h) ∂μ =
      μ.real (arms ⁻¹' {a}) - ∑ b, ∫ h, G a b h ∂μ := fun a => by
    rw [integral_sub (hI a) (integrable_finsetSum _ fun b _ => hG a b),
      integral_finsetSum _ fun b _ => hG a b, hreal]
  have hsum : ∑ a, μ.real (arms ⁻¹' {a}) = 1 := by
    simp_rw [hreal]
    rw [← integral_finsetSum _ fun a _ => hI a]
    simp
  have hDsum : ∑ a, ∫ h, ((if arms h = a then (1 : ℝ) else 0) - ∑ b, G a b h) ∂μ = 0 := by
    simp_rw [hDa]
    rw [Finset.sum_sub_distrib, hsum, htot, sub_self]
  have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hD0 a).1 hDsum a (Finset.mem_univ a)
  rw [hDa] at this
  linarith

-- The weight of a path is at most the total weight.
private theorem pathWeight_le_totalWeight (π : Policy k) {t : ℕ} (h : History k t)
    (b : Fin t → Bool) : pathWeight π h b ≤ totalWeight π h :=
  Finset.single_le_sum (fun b' _ => pathWeight_nonneg π h b') (Finset.mem_univ b)

-- The total weight after one more round does not depend on its reward.
private theorem totalWeight_snoc (π : Policy k) {t : ℕ} (h : History k t) (c : Fin k) (x : ℝ) :
    totalWeight π (Fin.snoc h (c, x) : History k (t + 1)) =
      ∑ b, pathWeight π h b * (π.kernel t (coinHistory h b)).real {c} := by
  rw [totalWeight, sum_snoc (α := Bool)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [pathWeight_snoc, ← Finset.mul_sum, sum_coinWeight, mul_one]

-- The mean of the coin weight is the coin weight of the mean of the clipped reward.
private theorem integral_coinWeight (μ : Measure ℝ) [IsProbabilityMeasure μ] (e : Bool) :
    ∫ x, coinWeight x e ∂μ = coinWeight (∫ x, coinProb x ∂μ) e := by
  have hint : Integrable coinProb μ := integrable_of_abs_le measurable_coinProb (C := 1)
    fun x => by rw [abs_of_nonneg (coinProb_mem x).1]; exact (coinProb_mem x).2
  have hmem : ∫ x, coinProb x ∂μ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨integral_nonneg fun x => (coinProb_mem x).1, by
      calc ∫ x, coinProb x ∂μ ≤ ∫ _x, (1 : ℝ) ∂μ :=
            integral_mono hint (integrable_const 1) fun x => (coinProb_mem x).2
        _ = 1 := by simp⟩
  cases e
  · simp only [coinWeight, Bool.false_eq_true, ↓reduceIte]
    rw [integral_sub (integrable_const 1) hint, coinProb_of_mem hmem]
    simp
  · simp only [coinWeight, ↓reduceIte]
    rw [coinProb_of_mem hmem]

-- The function that follows the paths for the policy with coins.
private noncomputable def coinG (π : Policy k) (t : ℕ) (a : Fin t → Fin k) (b : Fin t → Bool)
    (h : History k t) : ℝ :=
  if arms h = a then pathWeight π h b / totalWeight π h else 0

-- The function that follows the paths with coins is nonnegative.
private theorem coinG_nonneg (π : Policy k) (t : ℕ) (a : Fin t → Fin k) (b : Fin t → Bool)
    (h : History k t) : 0 ≤ coinG π t a b h := by
  unfold coinG
  split_ifs
  · exact div_nonneg (pathWeight_nonneg π h b) (totalWeight_nonneg π h)
  · exact le_rfl

-- The function that follows the paths with coins is at most one.
private theorem coinG_le_one (π : Policy k) (t : ℕ) (a : Fin t → Fin k) (b : Fin t → Bool)
    (h : History k t) : coinG π t a b h ≤ 1 := by
  unfold coinG
  split_ifs
  · rcases eq_or_lt_of_le (totalWeight_nonneg π h) with hW | hW
    · rw [← hW, div_zero]; exact zero_le_one
    · exact (div_le_one hW).2 (pathWeight_le_totalWeight π h b)
  · exact zero_le_one

-- One round of the policy with coins along a path.
private theorem coinG_step (ν : StochasticBandit k) (π : Policy k) (t : ℕ) (a : Fin t → Fin k)
    (b : Fin t → Bool) (c : Fin k) (e : Bool) (h : History k t) :
    ∑ a', ((coinPolicy π).kernel t h).real {a'} *
        ∫ x, coinG π (t + 1) (Fin.snoc a c) (Fin.snoc b e) (Fin.snoc h (a', x)) ∂ν.law a' =
      coinG π t a b h * ((π.kernel t (coinHistory (meanHistory (fun i => ∫ x, coinProb x ∂ν.law i)
        a) b)).real {c} * coinWeight (∫ x, coinProb x ∂ν.law c) e) := by
  classical
  by_cases ha : arms h = a
  · have hsn : ∀ a' : Fin k, (Fin.snoc (arms h) a' : Fin (t + 1) → Fin k) = Fin.snoc a c ↔
        a' = c := fun a' => by rw [Fin.snoc_inj, ha]; simp
    have hterm : ∀ a', a' ≠ c → ((coinPolicy π).kernel t h).real {a'} *
        ∫ x, coinG π (t + 1) (Fin.snoc a c) (Fin.snoc b e) (Fin.snoc h (a', x)) ∂ν.law a' = 0 := by
      intro a' ha'
      have h0 : ∀ x, coinG π (t + 1) (Fin.snoc a c) (Fin.snoc b e) (Fin.snoc h (a', x)) = 0 :=
        fun x => by
          simp only [coinG, arms_snoc]
          exact ite_eq_right ((hsn a').not.2 ha')
      simp [h0]
    rw [Finset.sum_eq_single c (fun a' _ ha' => hterm a' ha') (by simp)]
    set w := pathWeight π h b with hw
    set P := (π.kernel t (coinHistory h b)).real {c} with hP
    set V := ∑ b', pathWeight π h b' * (π.kernel t (coinHistory h b')).real {c} with hV
    set W := totalWeight π h with hW
    have hc : ∀ x, coinG π (t + 1) (Fin.snoc a c) (Fin.snoc b e) (Fin.snoc h (c, x)) =
        w * (P * coinWeight x e) / V := fun x => by
      simp only [coinG, arms_snoc]
      rw [ite_eq_left ((hsn c).2 rfl), pathWeight_snoc, totalWeight_snoc]
    have hG : coinG π t a b h = w / W := by simp [coinG, ha, hw, hW]
    have hch : coinHistory (meanHistory (fun i => ∫ x, coinProb x ∂ν.law i) a) b =
        coinHistory h b := coinHistory_congr (by rw [ha]; rfl) b
    have hint : ∫ x, w * (P * coinWeight x e) / V ∂ν.law c =
        w * P / V * coinWeight (∫ x, coinProb x ∂ν.law c) e := by
      rw [← integral_coinWeight, ← integral_const_mul]
      congr 1
      funext x
      ring
    simp only [hc]
    rw [hint, hG, hch, ← hP]
    have hwP : 0 ≤ w * P := mul_nonneg (pathWeight_nonneg π h b) measureReal_nonneg
    have hwPV : w * P ≤ V :=
      Finset.single_le_sum (f := fun b' => pathWeight π h b' *
        (π.kernel t (coinHistory h b')).real {c})
        (fun b' _ => mul_nonneg (pathWeight_nonneg π h b') measureReal_nonneg)
        (Finset.mem_univ b)
    by_cases hW0 : 0 < W
    · have hlaw : ((coinPolicy π).kernel t h).real {c} = V / W := by
        change (coinLaw π h).real {c} = _
        rw [coinLaw_real π h hW0 c]
        rfl
      rw [hlaw]
      rcases eq_or_lt_of_le (hwP.trans hwPV) with hV0 | hV0
      · have hz : w * P = 0 := le_antisymm (hV0 ▸ hwPV) hwP
        rw [← hV0, hz]
        have : w / W * (P * coinWeight (∫ x, coinProb x ∂ν.law c) e) =
            w * P / W * coinWeight (∫ x, coinProb x ∂ν.law c) e := by ring
        rw [this, hz]
        simp
      · field_simp
    · have hW0' : W = 0 := le_antisymm (not_lt.1 hW0) (totalWeight_nonneg π h)
      have hw0 : w = 0 := le_antisymm (hW0' ▸ pathWeight_le_totalWeight π h b)
        (pathWeight_nonneg π h b)
      rw [hw0]
      simp
  · have h0 : ∀ a' x, coinG π (t + 1) (Fin.snoc a c) (Fin.snoc b e) (Fin.snoc h (a', x)) = 0 :=
      fun a' x => by
        simp only [coinG, arms_snoc]
        exact ite_eq_right fun hh => ha (Fin.snoc_inj.1 hh).1
    have hG : coinG π t a b h = 0 := by simp [coinG, ha]
    simp [h0, hG]

-- The function that follows the paths of rewards `0` and `1`.
private noncomputable def bitG (p : Fin k → ℝ) (t : ℕ) (a : Fin t → Fin k) (b : Fin t → Bool)
    (h : History k t) : ℝ :=
  if h = coinHistory (meanHistory p a) b then 1 else 0

-- The probabilities of the rewards `1` and `0` of a Bernoulli arm.
private theorem bernoulli_real_bit (q : Fin k → unitInterval) (c : Fin k) (e : Bool) :
    ((bernoulliEnvironment fun i => (q i : ℝ)).law c).real {if e then 1 else 0} =
      coinWeight (q c) e := by
  rw [bernoulliEnvironment_law_eq_map_binomial]
  have hq : coinProb (q c : ℝ) = q c := coinProb_of_mem (q c).2
  cases e
  · simp only [Bool.false_eq_true, ↓reduceIte, coinWeight, hq]
    rw [map_measureReal_apply (measurable_of_countable (Nat.cast : ℕ → ℝ))
      (measurableSet_singleton _)]
    rw [show (Nat.cast : ℕ → ℝ) ⁻¹' {0} = {0} by ext n; simp, binomial_real_zero]
    simp
  · simp only [↓reduceIte, coinWeight, hq]
    rw [map_measureReal_apply (measurable_of_countable (Nat.cast : ℕ → ℝ))
      (measurableSet_singleton _)]
    rw [show (Nat.cast : ℕ → ℝ) ⁻¹' {1} = {1} by ext n; simp, binomial_real_self]
    simp

-- One round of the policy on the Bernoulli bandit along a path.
private theorem bitG_step (q : Fin k → unitInterval) (π : Policy k) (t : ℕ) (a : Fin t → Fin k)
    (b : Fin t → Bool) (c : Fin k) (e : Bool) (h : History k t) :
    ∑ a', (π.kernel t h).real {a'} *
        ∫ x, bitG (fun i => (q i : ℝ)) (t + 1) (Fin.snoc a c) (Fin.snoc b e)
          (Fin.snoc h (a', x)) ∂(bernoulliEnvironment fun i => (q i : ℝ)).law a' =
      bitG (fun i => (q i : ℝ)) t a b h * ((π.kernel t (coinHistory (meanHistory
        (fun i => (q i : ℝ)) a) b)).real {c} * coinWeight (q c) e) := by
  classical
  simp only [bitG, meanHistory_snoc, coinHistory_snoc]
  set H := coinHistory (meanHistory (fun i => (q i : ℝ)) a) b with hH
  by_cases hh : h = H
  · subst hh
    have hsn : ∀ (a' : Fin k) (x : ℝ), ((Fin.snoc H (a', x) : History k (t + 1)) =
        Fin.snoc H (c, if e then 1 else 0)) ↔ a' = c ∧ x = if e then 1 else 0 := fun a' x => by
      rw [Fin.snoc_inj]; simp
    simp only [hsn, ↓reduceIte, one_mul]
    rw [Finset.sum_eq_single c (fun a' _ ha' => by simp [ha']) (by simp)]
    simp only [true_and]
    rw [integral_ite_eq, bernoulli_real_bit]
  · have hsn : ∀ (a' : Fin k) (x : ℝ), ¬ ((Fin.snoc h (a', x) : History k (t + 1)) =
        Fin.snoc H (c, if e then 1 else 0)) := fun a' x hh' => hh (Fin.snoc_inj.1 hh').1
    simp [hsn, hh]

-- The parameters of the Bernoulli bandit with the same means of clipped rewards.
private noncomputable def coinParam (ν : StochasticBandit k) (i : Fin k) : unitInterval :=
  ⟨∫ x, coinProb x ∂ν.law i, integral_nonneg fun x => (coinProb_mem x).1, by
    calc ∫ x, coinProb x ∂ν.law i ≤ ∫ _x, (1 : ℝ) ∂ν.law i :=
          integral_mono (integrable_of_abs_le measurable_coinProb (C := 1) fun x => by
            rw [abs_of_nonneg (coinProb_mem x).1]; exact (coinProb_mem x).2)
            (integrable_const 1) fun x => (coinProb_mem x).2
      _ = 1 := by simp⟩

-- The Bernoulli bandit of the clipped means, with its parameters in the unit interval.
private theorem coinBandit_eq (ν : StochasticBandit k) :
    coinBandit ν = bernoulliEnvironment fun i => (coinParam ν i : ℝ) := rfl

-- The paths of `0`–`1` rewards: at most one for given arms.
private theorem sum_bitG_le (p : Fin k → ℝ) {t : ℕ} (a : Fin t → Fin k) (h : History k t) :
    ∑ b, bitG p t a b h ≤ if arms h = a then 1 else 0 := by
  classical
  have harms : ∀ b, arms (coinHistory (meanHistory p a) b) = a := fun b => rfl
  by_cases ha : arms h = a
  · rw [ite_eq_left ha]
    have : ∑ b, bitG p t a b h =
        (Finset.univ.filter fun b => h = coinHistory (meanHistory p a) b).card := by
      simp [bitG]
    rw [this]
    exact_mod_cast Finset.card_le_one.2 fun b₁ hb₁ b₂ hb₂ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      funext s
      have h1 := congrFun (hb₁.symm.trans hb₂) s
      simp only [coinHistory, meanHistory, Prod.mk.injEq, true_and] at h1
      cases hs₁ : b₁ s <;> cases hs₂ : b₂ s <;> simp_all
  · rw [ite_eq_right ha]
    refine le_of_eq (Finset.sum_eq_zero fun b _ => ?_)
    simp only [bitG]
    exact ite_eq_right fun hh : h = coinHistory (meanHistory p a) b =>
      ha (by rw [hh]; exact harms b)

/-- **For every stochastic bandit, every policy and every horizon, the policy with coins plays its
arms with the law of the arms of the policy on the Bernoulli bandit of the clipped means.** Let
$\nu = (P_1, \dots, P_k)$ be a stochastic bandit with reward laws on $\mathbb{R}$, $\pi$ a policy
for $k$ arms, $n \ge 0$ a horizon and $\tilde\pi$ the policy with coins built from $\pi$: after a
history $h$ it chooses an arm $a$ with the probability that $\pi$ chooses $a$ when it receives, in
place of each reward $x$ of $h$, an independent coin that shows $1$ with probability
$\bar x = \max(0, \min(x, 1))$, averaged over the coins given the arms and the rewards of $h$ (and
it chooses as $\pi$ after $h$ when, with such coins, $\pi$ cannot choose the arms of $h$). Let
$\nu^\circ$ be the Bernoulli bandit whose arm $i$ pays $1$ with probability $\int \bar x \, dP_i(x)$
and $0$ otherwise. Then the arms $(A_1, \dots, A_n)$ have the same law under the canonical model of
$\tilde\pi$ on $\nu$ and under the canonical model of $\pi$ on $\nu^\circ$.

Source: that a policy fed with the coins evolves exactly as on the Bernoulli bandit with the same
means, since the coin of a reward of the arm $i$ shows $1$ with probability equal to its mean, is
argued for Thompson sampling in S. Agrawal and N. Goyal, *Analysis of Thompson Sampling for the
Multi-armed Bandit Problem*, Conference on Learning Theory (COLT), 2012 (arXiv:1111.1797v3), Section
1.2 and Algorithm 2, p. 3; the argument uses nothing particular to Thompson sampling. Derived here:
the identity of the laws of the arms as a statement for every policy and every bandit, with the
clipping of the rewards and the convention for the histories that $\pi$ cannot produce with such
coins, with its proof. -/
theorem same_arms (ν : StochasticBandit k) (π : Policy k) (n : ℕ) :
    (canonicalLaw ν (coinPolicy π) n).map (fun h s => (h s).1) =
      (canonicalLaw (coinBandit ν) π n).map (fun h s => (h s).1) := by
  classical
  set p : Fin k → ℝ := fun i => (coinParam ν i : ℝ) with hp
  have hp1 : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 := fun i => (coinParam ν i).2
  have htot := sum_pathWeight_meanHistory π hp1 n
  -- the policy with coins on `ν`
  have hcoin : ∀ t a b, ∫ h, coinG π t a b h ∂canonicalLaw ν (coinPolicy π) t =
      pathWeight π (meanHistory p a) b :=
    integral_eq_pathWeight ν (coinPolicy π) π p (coinG π)
      (fun a b h => by
        have ha : arms h = a := Subsingleton.elim _ _
        simp [coinG, ha, pathWeight, totalWeight])
      (fun t a b => Measurable.ite (measurable_arms (measurableSet_singleton a))
        ((measurable_pathWeight π b).div (measurable_totalWeight π)) measurable_const)
      (fun t a b h => by
        rw [abs_of_nonneg (coinG_nonneg π t a b h)]; exact coinG_le_one π t a b h)
      (fun t a b c e h => coinG_step ν π t a b c e h)
  -- the policy without coins on the Bernoulli bandit
  have hbit : ∀ t a b, ∫ h, bitG p t a b h ∂canonicalLaw (coinBandit ν) π t =
      pathWeight π (meanHistory p a) b :=
    integral_eq_pathWeight (coinBandit ν) π π p (bitG p)
      (fun a b h => by simp [bitG, Subsingleton.elim h (coinHistory (meanHistory p a) b)])
      (fun t a b => Measurable.ite (measurableSet_singleton _) measurable_const measurable_const)
      (fun t a b h => by simp only [bitG]; split_ifs <;> simp)
      (fun t a b c e h => by
        have := bitG_step (coinParam ν) π t a b c e h
        exact this)
  have h1 : ∀ a, (canonicalLaw ν (coinPolicy π) n).real (arms ⁻¹' {a}) =
      ∑ b, pathWeight π (meanHistory p a) b := fun a => by
    rw [measureReal_arms_eq _ (coinG π n)
      (fun a b => Measurable.ite (measurable_arms (measurableSet_singleton a))
        ((measurable_pathWeight π b).div (measurable_totalWeight π)) measurable_const)
      (coinG_nonneg π n) (fun a h => ?_) (by simp_rw [hcoin]; exact htot) a]
    · simp_rw [hcoin]
    · simp only [coinG]
      by_cases ha : arms h = a
      · simp only [ha, ↓reduceIte, ← Finset.sum_div]
        rcases eq_or_lt_of_le (totalWeight_nonneg π h) with hW | hW
        · rw [← hW, div_zero]; exact zero_le_one
        · rw [show ∑ b, pathWeight π h b = totalWeight π h from rfl, div_self hW.ne']
      · simp [ha]
  have h2 : ∀ a, (canonicalLaw (coinBandit ν) π n).real (arms ⁻¹' {a}) =
      ∑ b, pathWeight π (meanHistory p a) b := fun a => by
    rw [measureReal_arms_eq _ (bitG p n)
      (fun a b => Measurable.ite (measurableSet_singleton _) measurable_const measurable_const)
      (fun a b h => by simp only [bitG]; split_ifs <;> simp) (sum_bitG_le p)
      (by simp_rw [hbit]; exact htot) a]
    simp_rw [hbit]
  change (canonicalLaw ν (coinPolicy π) n).map arms = (canonicalLaw (coinBandit ν) π n).map arms
  refine Measure.ext_of_singleton fun a => ?_
  rw [Measure.map_apply measurable_arms (measurableSet_singleton a),
    Measure.map_apply measurable_arms (measurableSet_singleton a),
    ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [← measureReal_def, h1, h2]

/-! ### Regret -/

-- The rewards of a bandit with rewards in `[0, 1]` are integrable.
private theorem integrable_of_unit {ν : StochasticBandit k} (hν : IsUnitBandit ν) (i : Fin k) :
    Integrable (fun x : ℝ => x) (ν.law i) :=
  Integrable.of_bound measurable_id.aestronglyMeasurable 1 ((hν i).mono fun x hx => by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hx.1], hx.2⟩)

-- The means of a bandit with rewards in `[0, 1]` lie in `[0, 1]`.
private theorem mean_mem {ν : StochasticBandit k} (hν : IsUnitBandit ν) (i : Fin k) :
    ν.mean i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨integral_nonneg_of_ae ((hν i).mono fun x hx => hx.1), by
    calc ν.mean i ≤ ∫ _x, (1 : ℝ) ∂ν.law i :=
          integral_mono_ae (integrable_of_unit hν i) (integrable_const 1)
            ((hν i).mono fun x hx => hx.2)
      _ = 1 := by simp⟩

/-- **For $k \ge 1$ arms and a bandit with rewards in $[0, 1]$, the policy with coins has the
expected numbers of plays and the regret of the policy on the Bernoulli bandit with the same
means.** Let $k \ge 1$, let $\nu = (P_1, \dots, P_k)$ be a stochastic bandit with $P_i([0, 1]) = 1$
for every arm $i$ and means $\mu_i = \int x \, dP_i(x)$, let $\pi$ be a policy, $\tilde\pi$ the
policy with coins built from $\pi$: after a history $h$ it chooses an arm $a$ with the probability
that $\pi$ chooses $a$ when it receives, in place of each reward $x$ of $h$, an independent coin
that shows $1$ with probability $\bar x = \max(0, \min(x, 1))$, averaged over the coins given the
arms and the rewards of $h$ (and it chooses as $\pi$ after $h$ when, with such coins, $\pi$ cannot
choose the arms of $h$), let $\nu^\circ$ be the Bernoulli bandit whose arm $i$ pays $1$ with
probability $\int \bar x \, dP_i(x)$ and $0$ otherwise, and let $n \ge 0$. Then

1. the means of $\nu^\circ$ are $\mu_1, \dots, \mu_k$;
2. for every arm $i$, the expected number $\mathbb{E}[T_i(n)]$ of rounds among the first $n$ in
   which arm $i$ is played is the same for $\tilde\pi$ on $\nu$ and for $\pi$ on $\nu^\circ$;
3. the regrets are equal, $R_n(\nu, \tilde\pi) = R_n(\nu^\circ, \pi)$, where
   $R_n = n \max_i \mu_i - \mathbb{E}\big[\sum_{t=1}^n X_t\big]$ is the regret over $n$ rounds and
   $X_t$ is the reward of round $t$.

Source: item 1 and the identity of the evolution of a policy fed with the coins with its evolution
on the Bernoulli bandit with the same means, from which items 2 and 3 follow, are argued for
Thompson sampling in S. Agrawal and N. Goyal, *Analysis of Thompson Sampling for the Multi-armed
Bandit Problem*, Conference on Learning Theory (COLT), 2012 (arXiv:1111.1797v3), Section 1.2 and
Algorithm 2, p. 3, by an argument that uses nothing particular to Thompson sampling; the transfer of
the regret bounds of Thompson sampling from Bernoulli bandits to rewards in $[0, 1]$ is stated in S.
Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, Journal of the ACM 64(5),
2017, DOI 10.1145/3088510, p. A:4, which cites it. Derived here: the proofs of the three items for
every policy. -/
theorem same_regret [NeZero k] {ν : StochasticBandit k} (hν : IsUnitBandit ν) (π : Policy k)
    (n : ℕ) :
    (∀ i, (coinBandit ν).mean i = ν.mean i) ∧
    (∀ i, ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν (coinPolicy π) n =
      ∫ h, (pullCount i h : ℝ) ∂canonicalLaw (coinBandit ν) π n) ∧
    regret ν (coinPolicy π) n = regret (coinBandit ν) π n := by
  classical
  have hmean : ∀ i, (coinBandit ν).mean i = ν.mean i := fun i => by
    rw [coinBandit_eq, bernoulliEnvironment_mean]
    exact integral_congr_ae ((hν i).mono fun x hx => coinProb_of_mem hx)
  have hcount : ∀ i, ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν (coinPolicy π) n =
      ∫ h, (pullCount i h : ℝ) ∂canonicalLaw (coinBandit ν) π n := fun i => by
    have hg : ∀ μ : Measure (History k n), ∫ h, (pullCount i h : ℝ) ∂μ =
        ∫ a, ((Finset.univ.filter fun s => a s = i).card : ℝ) ∂μ.map arms := fun μ => by
      rw [integral_map measurable_arms.aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
      rfl
    rw [hg, hg]
    exact congrArg (fun μ => ∫ a, ((Finset.univ.filter fun s => a s = i).card : ℝ) ∂μ)
      (same_arms ν π n)
  refine ⟨hmean, hcount, ?_⟩
  have hfin : (coinBandit ν).HasFiniteMeans := by
    rw [coinBandit_eq]; exact bernoulliEnvironment_hasFiniteMeans _
  have hmax : (coinBandit ν).maxMean = ν.maxMean := by
    simp only [StochasticBandit.maxMean]
    congr 1
    funext i
    exact hmean i
  rw [regret_eq_sum_sub_mul_integral_pullCount ν (coinPolicy π) (integrable_of_unit hν) n,
    regret_eq_sum_sub_mul_integral_pullCount (coinBandit ν) π hfin n]
  simp only [hmax, hmean, hcount]

-- The regret on a bandit with rewards in `[0, 1]` lies in `[0, n]`.
private theorem regret_mem [NeZero k] {ν : StochasticBandit k} (hν : IsUnitBandit ν)
    (π : Policy k) (n : ℕ) : 0 ≤ regret ν π n ∧ regret ν π n ≤ n := by
  refine ⟨regret_nonneg ν π (integrable_of_unit hν) n, ?_⟩
  rw [regret_eq_sum_sub_mul_integral_pullCount ν π (integrable_of_unit hν) n]
  have hT : ∑ i, ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π n = n := by
    rw [← integral_finsetSum _ fun i _ => integrable_pullCount _ i]
    simp_rw [← Nat.cast_sum, sum_pullCount]
    simp
  calc ∑ i, (ν.maxMean - ν.mean i) * ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π n
      ≤ ∑ i, 1 * ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π n := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_
          (integral_nonneg fun h => Nat.cast_nonneg _)
        obtain ⟨j, hj⟩ := ν.exists_mean_eq_maxMean
        linarith [(mean_mem hν j).2, (mean_mem hν i).1]
    _ = n := by simp [hT]

-- The Bernoulli bandits have rewards in `[0, 1]`.
private theorem isUnitBandit_bernoulli (q : Fin k → unitInterval) :
    IsUnitBandit (bernoulliEnvironment fun i => (q i : ℝ)) := fun i => by
  rw [bernoulliEnvironment_law_eq_map_binomial,
    ae_map_iff (p := fun x : ℝ => x ∈ Set.Icc (0 : ℝ) 1)
      (measurable_of_countable _).aemeasurable measurableSet_Icc]
  filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial 1 (q i)))] with m hm
  exact ⟨Nat.cast_nonneg m, by exact_mod_cast hm⟩

-- Tossing coins for the rewards of a Bernoulli bandit changes nothing.
private theorem coinBandit_bernoulli (q : Fin k → unitInterval) :
    coinBandit (bernoulliEnvironment fun i => (q i : ℝ)) =
      bernoulliEnvironment fun i => (q i : ℝ) := by
  rw [coinBandit_eq]
  congr 1
  funext i
  change ∫ x, coinProb x ∂(bernoulliEnvironment fun i => (q i : ℝ)).law i = q i
  rw [← bernoulliEnvironment_mean q i]
  exact integral_congr_ae ((isUnitBandit_bernoulli q i).mono fun x hx => coinProb_of_mem hx)

/-- **For every Bernoulli bandit, every policy and every horizon, the policy with coins plays its
arms with the law of the arms of the policy.** Let $p \in [0, 1]^k$, let $\nu$ be the Bernoulli
bandit whose arm $i$ pays $1$ with probability $p_i$ and $0$ otherwise, $\pi$ a policy for $k$ arms,
$n \ge 0$ a horizon and $\tilde\pi$ the policy with coins built from $\pi$: after a history $h$ it
chooses an arm $a$ with the probability that $\pi$ chooses $a$ when it receives, in place of each
reward $x$ of $h$, an independent coin that shows $1$ with probability
$\bar x = \max(0, \min(x, 1))$, averaged over the coins given the arms and the rewards of $h$ (and
it chooses as $\pi$ after $h$ when, with such coins, $\pi$ cannot choose the arms of $h$). Then the
arms $(A_1, \dots, A_n)$ have the same law under the canonical model of $\tilde\pi$ on $\nu$ and
under the canonical model of $\pi$ on $\nu$.

Source: the case of the rewards $0$ and $1$ of the argument of S. Agrawal and N. Goyal, *Analysis of
Thompson Sampling for the Multi-armed Bandit Problem*, Conference on Learning Theory (COLT), 2012
(arXiv:1111.1797v3), Section 1.2 and Algorithm 2, p. 3, that a policy fed with the coins evolves as
on the Bernoulli bandit with the same means; the argument is made there for Thompson sampling and
uses nothing particular to it. Derived here: the statement for every policy, with its proof. -/
theorem binary_rewards (q : Fin k → unitInterval) (π : Policy k) (n : ℕ) :
    (canonicalLaw (bernoulliEnvironment fun i => (q i : ℝ)) (coinPolicy π) n).map
        (fun h s => (h s).1) =
      (canonicalLaw (bernoulliEnvironment fun i => (q i : ℝ)) π n).map (fun h s => (h s).1) := by
  rw [same_arms, coinBandit_bernoulli]

/-- **For $k \ge 1$ arms and every horizon, the supremum of the regret of the policy with coins over
bandits with rewards in $[0, 1]$ is the supremum of the regret of the policy over Bernoulli bandits,
and the minimax regrets of the two classes are equal.** Let $k \ge 1$ and $n \ge 0$, let
$\mathcal U$ be the set of stochastic bandits with $k$ arms whose reward laws satisfy
$P_i([0, 1]) = 1$, and for $p \in [0, 1]^k$ let $\mathrm{B}(p)$ be the Bernoulli bandit whose arm
$i$ pays $1$ with probability $p_i$ and $0$ otherwise. Let $R_n(\nu, \pi)$ be the regret over $n$
rounds of a policy $\pi$ on a bandit $\nu$, and for a policy $\pi$ let $\tilde\pi$ be the policy
with coins built from $\pi$: after a history $h$ it chooses an arm $a$ with the probability that
$\pi$ chooses $a$ when it receives, in place of each reward $x$ of $h$, an independent coin that
shows $1$ with probability $\bar x = \max(0, \min(x, 1))$, averaged over the coins given the arms
and the rewards of $h$ (and it chooses as $\pi$ after $h$ when, with such coins, $\pi$ cannot choose
the arms of $h$). Then

1. for every policy $\pi$,
   $\sup_{\nu \in \mathcal U} R_n(\nu, \tilde\pi) = \sup_{p \in [0, 1]^k} R_n(\mathrm{B}(p), \pi)$;
2. the minimax regrets are equal: $\inf_\pi \sup_{\nu \in \mathcal U} R_n(\nu, \pi)$ equals
   $\inf_\pi \sup_{p \in [0, 1]^k} R_n(\mathrm{B}(p), \pi)$, the infima over all policies for $k$
   arms.

The suprema are over nonempty sets of numbers in $[0, n]$, so they are suprema in the usual sense;
for $n = 0$ both sides are $0$.

Source: derived here. Its analogue for adversarial bandits is Exercise 36.13 of T. Lattimore and Cs.
Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, p. 476. The equality of the
minimax regrets of the binary and of the $[0, 1]$ game, for prediction with expert advice and not
for bandits, is in A. R. Karlin and Y. Peres, *Game Theory, Alive*, American Mathematical Society,
2017, authors' version of December 13, 2016, §18.5.1, Theorem 18.5.1 and Corollary 18.5.3, pp.
323–324. -/
theorem equal_suprema [NeZero k] (n : ℕ) :
    (∀ π : Policy k,
      (⨆ ν : {ν : StochasticBandit k // IsUnitBandit ν}, regret ν.1 (coinPolicy π) n) =
        ⨆ p : Fin k → unitInterval, regret (bernoulliEnvironment fun i => (p i : ℝ)) π n) ∧
    (⨅ π : Policy k, ⨆ ν : {ν : StochasticBandit k // IsUnitBandit ν}, regret ν.1 π n) =
      ⨅ π : Policy k, ⨆ p : Fin k → unitInterval,
        regret (bernoulliEnvironment fun i => (p i : ℝ)) π n := by
  have hbdd : ∀ ρ : Policy k, BddAbove
      (Set.range fun ν : {ν : StochasticBandit k // IsUnitBandit ν} => regret ν.1 ρ n) :=
    fun ρ => ⟨n, by rintro _ ⟨ν, rfl⟩; exact (regret_mem ν.2 ρ n).2⟩
  have hbddB : ∀ ρ : Policy k, BddAbove
      (Set.range fun q : Fin k → unitInterval =>
        regret (bernoulliEnvironment fun i => (q i : ℝ)) ρ n) :=
    fun ρ => ⟨n, by rintro _ ⟨q, rfl⟩; exact (regret_mem (isUnitBandit_bernoulli q) ρ n).2⟩
  have : Nonempty {ν : StochasticBandit k // IsUnitBandit ν} :=
    ⟨⟨bernoulliEnvironment fun _ => ((0 : unitInterval) : ℝ), isUnitBandit_bernoulli _⟩⟩
  have hfirst : ∀ π : Policy k,
      (⨆ ν : {ν : StochasticBandit k // IsUnitBandit ν}, regret ν.1 (coinPolicy π) n) =
        ⨆ q : Fin k → unitInterval, regret (bernoulliEnvironment fun i => (q i : ℝ)) π n :=
    fun π => by
      apply le_antisymm
      · refine ciSup_le fun ν => ?_
        rw [(same_regret ν.2 π n).2.2, coinBandit_eq]
        exact le_ciSup (hbddB π) (coinParam ν.1)
      · refine ciSup_le fun q => ?_
        have hq : regret (bernoulliEnvironment fun i => (q i : ℝ)) π n =
            regret (bernoulliEnvironment fun i => (q i : ℝ)) (coinPolicy π) n := by
          rw [(same_regret (isUnitBandit_bernoulli q) π n).2.2, coinBandit_bernoulli]
        rw [hq]
        exact le_ciSup (hbdd (coinPolicy π)) ⟨_, isUnitBandit_bernoulli q⟩
  refine ⟨hfirst, ?_⟩
  have : Nonempty (Policy k) :=
    ⟨⟨fun _ => Kernel.const _ (Measure.dirac 0), fun _ => inferInstance⟩⟩
  have hBS : ∀ ρ : Policy k,
      (⨆ q : Fin k → unitInterval, regret (bernoulliEnvironment fun i => (q i : ℝ)) ρ n) ≤
        ⨆ ν : {ν : StochasticBandit k // IsUnitBandit ν}, regret ν.1 ρ n :=
    fun ρ => ciSup_le fun q => le_ciSup (hbdd ρ) ⟨_, isUnitBandit_bernoulli q⟩
  have hB0 : ∀ ρ : Policy k,
      0 ≤ ⨆ q : Fin k → unitInterval, regret (bernoulliEnvironment fun i => (q i : ℝ)) ρ n :=
    fun ρ => (regret_mem (isUnitBandit_bernoulli fun _ => 0) ρ n).1.trans
      (le_ciSup (hbddB ρ) fun _ => 0)
  apply le_antisymm
  · refine le_ciInf fun π => ?_
    rw [← hfirst π]
    exact ciInf_le ⟨0, by rintro _ ⟨ρ, rfl⟩; exact (hB0 ρ).trans (hBS ρ)⟩ (coinPolicy π)
  · exact le_ciInf fun π =>
      (ciInf_le ⟨0, by rintro _ ⟨ρ, rfl⟩; exact hB0 ρ⟩ π).trans (hBS π)

/-- **Two arms with sure rewards.** The stochastic bandit with two arms whose first arm pays $1/2$
and whose second arm pays $3/5$, each with probability one.

Source: introduced here. -/
noncomputable def sureBandit : StochasticBandit 2 where
  law i := Measure.dirac (![1 / 2, 3 / 5] i)
  isProbabilityMeasure_law _ := inferInstance

/-- **Rule that tries both arms.** For two arms and a history $h$ of $t$ rounds, the arm of round
$t + 1$: the first arm when $t = 0$, the second arm when $t = 1$, and for $t \ge 2$ the second arm
if the reward of round 2 in $h$ is larger than the reward of round 1 in $h$, the first arm
otherwise.

Source: introduced here. -/
noncomputable def tryBothArm (t : ℕ) (h : History 2 t) : Fin 2 :=
  if ht : 2 ≤ t then (if (h ⟨0, by omega⟩).2 < (h ⟨1, by omega⟩).2 then 1 else 0)
  else if t = 0 then 0 else 1

/-- **The rule that tries both arms is measurable in the history.** For two arms and every $t$, the
rule that chooses the first arm when $t = 0$, the second arm when $t = 1$, and for $t \ge 2$ the
second arm if the reward of round 2 is larger than that of round 1 and the first arm otherwise, is a
measurable function of the history of $t$ rounds.

Source: derived here. -/
theorem measurable_tryBothArm (t : ℕ) : Measurable (tryBothArm t) := by
  unfold tryBothArm
  by_cases ht : 2 ≤ t
  · simp only [ht, ↓reduceDIte]
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply _).snd
      (measurable_pi_apply _).snd) measurable_const measurable_const
  · simp only [ht, ↓reduceDIte]
    exact measurable_const

/-- **Policy that tries both arms.** The policy for two arms that plays, in every round and with
probability one, the first arm in round 1, the second arm in round 2, and from round 3 on the second
arm if the reward of round 2 is larger than the reward of round 1, the first arm otherwise (ties go
to the first arm).

Source: introduced here. -/
noncomputable def tryBoth : Policy 2 where
  kernel t := Kernel.deterministic (tryBothArm t) (measurable_tryBothArm t)
  isMarkovKernel_kernel _ := inferInstance

-- The first two rounds of a run of the rule: the first arm, then the second one.
private theorem detRun_first_two (x : ℕ → Fin 2 → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    detRun tryBothArm x n ⟨0, by omega⟩ = (0, x 0 0) ∧
      detRun tryBothArm x n ⟨1, by omega⟩ = (1, x 0 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [detRun_succ, tryBothArm, pullCount, Fin.snoc]
  | succ n hn ih =>
    rw [detRun_succ]
    exact ⟨(Fin.snoc_castSucc (α := fun _ => Fin 2 × ℝ) _ _ ⟨0, by omega⟩).trans ih.1,
      (Fin.snoc_castSucc (α := fun _ => Fin 2 × ℝ) _ _ ⟨1, by omega⟩).trans ih.2⟩

-- After round 2 the rule plays the first arm when the first reward is not smaller.
private theorem pullCount_detRun (x : ℕ → Fin 2 → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    pullCount 0 (detRun tryBothArm x n) = 1 + (n - 2) * (if x 0 0 < x 0 1 then 0 else 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [detRun_succ, pullCount_snoc, detRun_succ, pullCount_snoc]
    simp [tryBothArm, pullCount]
  | succ n hn ih =>
    have harm : tryBothArm n (detRun tryBothArm x n) = if x 0 0 < x 0 1 then 1 else 0 := by
      simp only [tryBothArm, hn, ↓reduceDIte, (detRun_first_two x n hn).1,
        (detRun_first_two x n hn).2]
    rw [detRun_succ, pullCount_snoc, ih, harm]
    split_ifs <;> simp <;> omega

-- The regret of the rule on a bandit with the means `1/2` and `3/5`.
private theorem regret_tryBoth (ν : StochasticBandit 2) (hν : ν.HasFiniteMeans)
    (h0 : ν.mean 0 = 1 / 2) (h1 : ν.mean 1 = 3 / 5) {n : ℕ} (hn : 2 ≤ n) :
    regret ν tryBoth n = 1 / 10 * (1 + (n - 2) *
      ∫ y, (if y 0 < y 1 then (0 : ℝ) else 1) ∂Measure.pi ν.law) := by
  set g : (Fin 2 → ℝ) → ℝ := fun y => if y 0 < y 1 then (0 : ℝ) else 1 with hg
  have hgm : Measurable g := Measurable.ite (measurableSet_lt (measurable_pi_apply _)
    (measurable_pi_apply _)) measurable_const measurable_const
  have hmax : ν.maxMean = 3 / 5 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) (h1 ▸ ν.mean_le_maxMean 1)
    fin_cases i
    · simp only [Fin.zero_eta, h0]; norm_num
    · simp only [Fin.mk_one, h1]; exact le_rfl
  rw [regret_eq_sum_sub_mul_integral_pullCount ν tryBoth hν n, Fin.sum_univ_two, hmax, h0, h1,
    integral_canonicalLaw_eq_integral_detRun ν tryBoth measurable_tryBothArm (fun _ => rfl) n
      (g := fun h => (pullCount 0 h : ℝ))
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_pullCount 0))]
  have hpt : ∀ x : ℕ → Fin 2 → ℝ, (pullCount 0 (detRun tryBothArm x n) : ℝ) =
      1 + ((n : ℝ) - 2) * g (x 0) := fun x => by
    rw [pullCount_detRun x n hn, hg]
    push_cast [Nat.cast_sub hn]
    split_ifs <;> simp
  simp_rw [hpt]
  have hint : Integrable (fun x : ℕ → Fin 2 → ℝ => g (x 0))
      (Measure.infinitePi fun _ : ℕ => Measure.pi ν.law) :=
    integrable_of_abs_le (hgm.comp (measurable_pi_apply 0)) (C := 1)
      fun x => by simp only [hg]; split_ifs <;> simp
  rw [integral_add (integrable_const _) (hint.const_mul _), integral_const_mul,
    ← integral_map (measurable_pi_apply 0).aemeasurable hgm.aestronglyMeasurable,
    Measure.infinitePi_map_eval, integral_const, probReal_univ, smul_eq_mul, mul_one]
  ring

-- The rewards of a Bernoulli arm are `0` or `1`.
private theorem bernoulli_ae_bit (q : Fin k → unitInterval) (i : Fin k) :
    ∀ᵐ x ∂(bernoulliEnvironment fun i => (q i : ℝ)).law i, x = 0 ∨ x = 1 := by
  rw [bernoulliEnvironment_law_eq_map_binomial,
    ae_map_iff (p := fun x : ℝ => x = 0 ∨ x = 1) (measurable_of_countable _).aemeasurable
      ((measurableSet_singleton 0).union (measurableSet_singleton 1))]
  filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial 1 (q i)))] with m hm
  have hm' : m ≤ 1 := hm
  interval_cases m <;> simp

/-- **For every horizon $n \ge 2$, on two arms with the sure rewards $1/2$ and $3/5$, the policy
that tries both arms has regret $1/10$ and its policy with coins has regret
$\frac{1}{10}(1 + (n - 2)\frac{7}{10})$.** Let $\nu$ be the bandit with two arms whose first arm
pays $1/2$ and whose second arm pays $3/5$, each with probability one. Let $\pi$ be the policy that
plays the first arm in round 1, the second arm in round 2 and, from round 3 on, the second arm if
the reward of round 2 was larger than the reward of round 1 and the first arm otherwise, and let
$\tilde\pi$ be the policy with coins built from $\pi$: after a history $h$ it chooses an arm $a$
with the probability that $\pi$ chooses $a$ when it receives, in place of each reward $x$ of $h$, an
independent coin that shows $1$ with probability $\bar x = \max(0, \min(x, 1))$, averaged over the
coins given the arms and the rewards of $h$ (and it chooses as $\pi$ after $h$ when, with such
coins, $\pi$ cannot choose the arms of $h$). For every $n \ge 2$ the regrets over $n$ rounds are
$R_n(\nu, \pi) = 1/10$ and $R_n(\nu, \tilde\pi) = \frac{1}{10}\big(1 + (n - 2)\,\frac{7}{10}\big)$.

Source: derived here. -/
theorem what_coins_lose {n : ℕ} (hn : 2 ≤ n) :
    regret sureBandit tryBoth n = 1 / 10 ∧
    regret sureBandit (coinPolicy tryBoth) n = 1 / 10 * (1 + (n - 2) * (7 / 10)) := by
  have hunit : IsUnitBandit sureBandit := fun i => by
    change ∀ᵐ x ∂Measure.dirac (![1 / 2, 3 / 5] i), x ∈ Set.Icc (0 : ℝ) 1
    rw [ae_dirac_iff (p := fun x : ℝ => x ∈ Set.Icc (0 : ℝ) 1) measurableSet_Icc]
    fin_cases i <;> norm_num
  have hm0 : sureBandit.mean 0 = 1 / 2 := by
    change ∫ x, x ∂Measure.dirac (![1 / 2, 3 / 5] 0) = _; simp
  have hm1 : sureBandit.mean 1 = 3 / 5 := by
    change ∫ x, x ∂Measure.dirac (![1 / 2, 3 / 5] 1) = _; simp
  constructor
  · rw [regret_tryBoth sureBandit (integrable_of_unit hunit) hm0 hm1 hn]
    have hae : ∀ᵐ y ∂Measure.pi sureBandit.law, (if y 0 < y 1 then (0 : ℝ) else 1) = 0 := by
      have d0 : ∀ᵐ x ∂sureBandit.law 0, x = 1 / 2 := by
        change ∀ᵐ x ∂Measure.dirac (![1 / 2, 3 / 5] 0), x = 1 / 2
        rw [ae_dirac_iff (p := fun x : ℝ => x = 1 / 2) (measurableSet_singleton _)]; simp
      have d1 : ∀ᵐ x ∂sureBandit.law 1, x = 3 / 5 := by
        change ∀ᵐ x ∂Measure.dirac (![1 / 2, 3 / 5] 1), x = 3 / 5
        rw [ae_dirac_iff (p := fun x : ℝ => x = 3 / 5) (measurableSet_singleton _)]; simp
      have e0 : ∀ᵐ y ∂Measure.pi sureBandit.law, y 0 = 1 / 2 :=
        (Measure.tendsto_eval_ae_ae (μ := sureBandit.law) (i := 0)).eventually d0
      have e1 : ∀ᵐ y ∂Measure.pi sureBandit.law, y 1 = 3 / 5 :=
        (Measure.tendsto_eval_ae_ae (μ := sureBandit.law) (i := 1)).eventually d1
      filter_upwards [e0, e1] with y hy0 hy1
      rw [hy0, hy1]; norm_num
    rw [integral_congr_ae hae]
    simp
  · obtain ⟨hmean, -, hreg⟩ := same_regret hunit tryBoth n
    rw [hreg, regret_tryBoth (coinBandit sureBandit) (by
        rw [coinBandit_eq]; exact bernoulliEnvironment_hasFiniteMeans _)
      ((hmean 0).trans hm0) ((hmean 1).trans hm1) hn]
    set B := coinBandit sureBandit with hB
    have hbit : ∀ i, ∀ᵐ x ∂B.law i, x = 0 ∨ x = 1 := fun i => by
      rw [hB, coinBandit_eq]; exact bernoulli_ae_bit _ i
    have hBunit : IsUnitBandit B := by
      rw [hB, coinBandit_eq]; exact isUnitBandit_bernoulli _
    have hcp : ∀ i, ∫ x, coinProb x ∂B.law i = B.mean i := fun i =>
      integral_congr_ae ((hBunit i).mono fun x hx => coinProb_of_mem hx)
    set f : Fin 2 → ℝ → ℝ := ![fun x => 1 - coinProb x, coinProb] with hf
    have hae : ∀ᵐ y ∂Measure.pi B.law,
        (if y 0 < y 1 then (0 : ℝ) else 1) = 1 - ∏ i, f i (y i) := by
      filter_upwards [(Measure.tendsto_eval_ae_ae (μ := B.law) (i := 0)).eventually (hbit 0),
        (Measure.tendsto_eval_ae_ae (μ := B.law) (i := 1)).eventually (hbit 1)] with y hy0 hy1
      simp only [Fin.prod_univ_two, hf, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hy0 with hy0 | hy0 <;> rcases hy1 with hy1 | hy1 <;>
        simp [hy0, hy1, coinProb]
    have hprod : Integrable (fun y : Fin 2 → ℝ => ∏ i, f i (y i)) (Measure.pi B.law) := by
      refine integrable_of_abs_le (Finset.measurable_prod _ fun i _ => ?_) (C := 1) fun y => ?_
      · fin_cases i
        · exact (measurable_const.sub measurable_coinProb).comp (measurable_pi_apply _)
        · exact measurable_coinProb.comp (measurable_pi_apply _)
      · simp only [Fin.prod_univ_two, hf, Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul]
        have a0 := coinProb_mem (y 0)
        have a1 := coinProb_mem (y 1)
        rw [abs_of_nonneg (by linarith), abs_of_nonneg a1.1]
        nlinarith
    have hint0 : Integrable coinProb (B.law 0) :=
      integrable_of_abs_le measurable_coinProb (C := 1) fun x => by
        rw [abs_of_nonneg (coinProb_mem x).1]; exact (coinProb_mem x).2
    rw [integral_congr_ae hae, integral_sub (integrable_const 1) hprod,
      integral_fintype_prod_eq_prod]
    simp only [Fin.prod_univ_two, hf, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [integral_sub (integrable_const 1) hint0, hcp 0, hcp 1, (hmean 0).trans hm0,
      (hmean 1).trans hm1]
    simp
    norm_num

end Cslib.MachineLearning.Bandit.CoinRewards
