/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PreferenceGames.UnregularizedGame
import MathlibExt.Probability.FiniteProbability

/-!
# Two bandit learners that play each other

People and judges often say only which of two answers is better, while bandit algorithms want a
reward for the answer they play. What happens if two ordinary bandit learners play against each
other, and each one gets the reward $1$ when its answer wins?

The answers form a set $Y$, and $P(a, b)$ is a real number for each pair of answers, with
$P(a, b) + P(b, a) = 1$ for all $a, b$, so that $P(a, a) = 1/2$. In the comparison model,
$P(a, b) \in [0, 1]$ is the probability that $a$ beats $b$. The statements also hold for arbitrary
real scores with $P(a, b) + P(b, a) = 1$; then, for finite $Y$ and laws $\pi$ and $\rho$ on $Y$,
$P(\pi \succ \rho) = \sum_{a, b} \pi(a) \rho(b) P(a, b)$ is a weighted preference score, not
necessarily a probability.

In round $t < T$ the first learner plays $x_t$ and the second $y_t$. Against a fixed answer $z$ the
regrets are $R_1(z) = \sum_{t < T} (P(z, y_t) - P(x_t, y_t))$ and
$R_2(z) = \sum_{t < T} (P(z, x_t) - P(y_t, x_t))$: in the comparison model, the mean number of wins
of $z$ against the same opponent minus the learner's own. The share of an answer $a$ among the $2T$
answers played by both learners is
$\bar\pi_T(a) = (\#\{t < T : x_t = a\} + \#\{t < T : y_t = a\})/(2T)$.

* `firstRegret`, `secondRegret`: the regrets $R_1(z)$ and $R_2(z)$.
* `playShare`: the share $\bar\pi_T(a)$, which is $0$ for $T = 0$.
* `regrets_add`: for $P(a, b) + P(b, a) = 1$ and every answer $z$,
  $R_1(z) + R_2(z) = \sum_{t < T} ((P(z, x_t) - 1/2) + (P(z, y_t) - 1/2))$.
* `average_play`: for $P(a, b) + P(b, a) = 1$ on a finite set of answers, $T \ge 1$ rounds and a
  real $R$ with $R_1(z) + R_2(z) \le R$ for every $z$, the shares form a probability law $\bar\pi_T$
  with $\sum_a \bar\pi_T(a) P(z, a) \le 1/2 + R/(2T)$ for every $z$ and
  $P(\bar\pi_T \succ \rho) \ge 1/2 - R/(2T)$ for every law $\rho$, and $\bar\pi_T$ is a von Neumann
  winner when $R \le 0$.
* `average_play_limit`: for $P(a, b) + P(b, a) = 1$ on a finite set of answers and bounds $R_T$ of
  the sums of the regrets after $T$ rounds, if the shares along horizons $T_k$ converge to a
  probability law and $R_{T_k}/T_k \to 0$, the limit is a von Neumann winner; the horizons need not
  tend to infinity.
* `clear_winner`: for $P(a, b) + P(b, a) = 1$, if $P(z, a) \ge 1/2 + \Delta$ for every $a \ne z$,
  with $\Delta > 0$, the answers other than $z$ are played, by both learners together, at most
  $(R_1(z) + R_2(z))/\Delta$ times.
* `only_wins_seen`: for $P(a, b) + P(b, a) = 1$ on a finite set of answers, random plays and
  integrable outcomes $W_t$ with $\mathbb E[W_t 1_{A_{ab}}] = P(a, b) \Pr(A_{ab})$ on every event
  $A_{ab} = \{x_t = a, y_t = b\}$, $\mathbb E \sum_t W_t = \mathbb E \sum_t P(x_t, y_t)$; the
  regrets computed with the payments $W_t$ of the first learner and $1 - W_t$ of the second have the
  means $\mathbb E R_1(z)$ and $\mathbb E R_2(z)$, whose sum is the mean of the right side of the
  identity.

**Reading.** Two ordinary bandit learners can be run on comparisons alone: each is paid its own
wins, which is all it sees, and the total of $P(z, a) - 1/2$ over the $2T$ answers $a$ played is
exactly the sum of their two regrets against $z$; no linear structure and no best answer are needed.
With a clear winner the other answers are played at most $(R_1 + R_2)/\Delta$ times in all. Without
one, for finitely many answers and $T \ge 1$, when $R_1(z) + R_2(z) \le R$ for every $z$, the law
$\bar\pi_T$ of all the answers played has $P(\bar\pi_T \succ \rho) \ge 1/2 - R/(2T)$ for every law
$\rho$. Small regrets control the law of all the answers played, not the last plays.

Only the sum of the regrets matters. In rock–paper–scissors, with the first learner playing rock,
paper, scissors, rock, … and the second always the answer that beats it, after $T = 3$ rounds the
first learner has the regret $3/2$ against every answer and the second the regret $-3/2$; the sum is
$0$, and the law of the answers played is uniform, a von Neumann winner.

The learners observe only their own payments $W_t$ and $1 - W_t$. The quantities with $P(z, y_t)$
and $P(z, x_t)$ serve the analysis; it is not claimed that the learners can compute their regrets
from the payments. The condition on the outcomes says that $\mathbb E[W_t \mid A_{ab}] = P(a, b)$ on
an event $A_{ab}$ of positive probability, and nothing on an event of probability $0$; it is implied
by the usual condition that, given the past and the plays of the round, $W_t$ has the mean
$P(x_t, y_t)$ (not formalized). To obtain a rate, each learner needs a regret guarantee for the
rewards that the plays of the other learner induce; a guarantee for rewards with a fixed law, or for
a table of rewards fixed in advance, does not apply as it stands (not formalized).

The bound on the law of the answers played needs the bound on the sum of the regrets on that very
sequence of plays. Bounds on the expected regrets against each fixed answer do not give it for every
sequence: if both learners play in every round the same answer of rock–paper–scissors, drawn once
and uniformly, each has the expected regret $0$ against every answer, while every realized law of
play is a point mass, which another answer beats for certain (not formalized).

A rate for a given algorithm, the quality of the last plays, that this is the best way to learn from
comparisons, contexts and more than two learners are not claimed.

## References

* N. Ailon, Z. Karnin and T. Joachims, *Reducing dueling bandits to cardinal bandits*, Proceedings
  of the 31st International Conference on Machine Learning (2014) (not read; unverified).
* A. Blum and Y. Mansour, *Learning, regret minimization, and equilibria*, in N. Nisan et al.
  (eds.), *Algorithmic Game Theory*, Cambridge University Press (2007), Chapter 4, §4.4, the minimax
  argument after Theorem 4.9 ($v_{\max} - v_{\min} \le 2R/T$) (not read; unverified).
* Y. Freund and R. E. Schapire, *Adaptive game playing using multiplicative weights*, Games and
  Economic Behavior 29 (1999), 79–103 (not read; unverified).
* R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024 (not read; unverified), for the
  preference game and von Neumann winners.
-/

@[expose] public section

namespace Cslib.MachineLearning.DuelsBetweenTwoLearners

open Finset Filter Topology MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.PreferenceGame.Unregularized

variable {Y : Type*}

/-- **The regret of the first learner.** For a set $Y$ of answers, a real function $P$ on
$Y \times Y$, plays $x_0, x_1, \dots$ of the first learner and $y_0, y_1, \dots$ of the second, a
number $T \ge 0$ of rounds and an answer $z$, the regret of the first learner against $z$ is
$$R_1(z) = \sum_{t < T} \bigl(P(z, y_t) - P(x_t, y_t)\bigr).$$
When $P(a, b)$ is the probability that $a$ beats $b$, it is the mean number of wins of $z$ against
the same opponent minus the mean number of wins of the first learner.

Source: introduced here. -/
def firstRegret (P : Y → Y → ℝ) (x y : ℕ → Y) (T : ℕ) (z : Y) : ℝ :=
  ∑ t ∈ range T, (P z (y t) - P (x t) (y t))

/-- **The regret of the second learner.** For a set $Y$ of answers, a real function $P$ on
$Y \times Y$, plays $x_0, x_1, \dots$ of the first learner and $y_0, y_1, \dots$ of the second, a
number $T \ge 0$ of rounds and an answer $z$, the regret of the second learner against $z$ is
$$R_2(z) = \sum_{t < T} \bigl(P(z, x_t) - P(y_t, x_t)\bigr).$$

Source: introduced here. -/
def secondRegret (P : Y → Y → ℝ) (x y : ℕ → Y) (T : ℕ) (z : Y) : ℝ :=
  ∑ t ∈ range T, (P z (x t) - P (y t) (x t))

/-- **The share of an answer among the answers played.** For plays $x_0, x_1, \dots$ and
$y_0, y_1, \dots$ in a set $Y$, a number $T \ge 0$ of rounds and an answer $a$, the share of $a$
is $\bar\pi_T(a) = (\#\{t < T : x_t = a\} + \#\{t < T : y_t = a\})/(2T)$, the fraction of the $2T$
answers played by both learners that are $a$; it is $0$ for $T = 0$ (division by $0$ gives $0$).

Source: introduced here. -/
noncomputable def playShare [DecidableEq Y] (x y : ℕ → Y) (T : ℕ) (a : Y) : ℝ :=
  ((#{t ∈ range T | x t = a} + #{t ∈ range T | y t = a} : ℕ) : ℝ) / (2 * T)

/-- **For a preference with $P(a, b) + P(b, a) = 1$, the regrets of the two learners against
any answer $z$ add up to the preference for $z$ over the answers played, minus $1/2$ per answer
played.** Let $Y$ be a set and $P : Y \times Y \to \mathbb R$ with $P(a, b) + P(b, a) = 1$ for
all $a, b$. For plays $x_t, y_t \in Y$, a number $T \ge 0$ of rounds and an answer $z$, the
regrets $R_1(z) = \sum_{t < T} (P(z, y_t) - P(x_t, y_t))$ and
$R_2(z) = \sum_{t < T} (P(z, x_t) - P(y_t, x_t))$ satisfy
$$R_1(z) + R_2(z) = \sum_{t < T} \Bigl(\bigl(P(z, x_t) - \tfrac12\bigr) +
\bigl(P(z, y_t) - \tfrac12\bigr)\Bigr).$$

Source: derived here, except that for $T \ge 1$ and finitely many answers it is a case of the
identity between the two regrets and the average strategies in a matrix game: A. Blum and Y.
Mansour, *Learning, regret minimization, and equilibria*, in N. Nisan et al. (eds.), *Algorithmic
Game Theory*, Cambridge University Press (2007), Chapter 4, §4.4, the minimax argument after Theorem
4.9 ($v_{\max} - v_{\min} \le 2R/T$) (not read; unverified); Y. Freund and R. E. Schapire, *Adaptive
game playing using multiplicative weights*, Games and Economic Behavior 29 (1999), 79–103 (not read;
unverified). Background: N. Ailon, Z. Karnin and T. Joachims, *Reducing dueling bandits to cardinal
bandits*, Proceedings of the 31st International Conference on Machine Learning (2014) (not read;
unverified). -/
theorem regrets_add {P : Y → Y → ℝ} (hP : ∀ a b, P a b + P b a = 1) (x y : ℕ → Y) (T : ℕ)
    (z : Y) :
    firstRegret P x y T z + secondRegret P x y T z =
      ∑ t ∈ range T, ((P z (x t) - 1 / 2) + (P z (y t) - 1 / 2)) := by
  rw [firstRegret, secondRegret, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  linarith [hP (x t) (y t)]

-- A sum over the rounds of a function of the play is a sum over the answers, weighted by the
-- number of rounds in which each answer is played.
private theorem sum_rounds [Fintype Y] [DecidableEq Y] (x : ℕ → Y) (T : ℕ) (f : Y → ℝ) :
    ∑ t ∈ range T, f (x t) = ∑ a, (#{t ∈ range T | x t = a} : ℝ) * f a := by
  have e : ∀ t, f (x t) = ∑ a, if x t = a then f a else 0 := fun t => by
    rw [Fintype.sum_ite_eq]
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [natCast_card_filter, sum_mul]
  exact sum_congr rfl fun t _ => by split_ifs <;> simp

-- The mean preference for `z` over the plays, through the shares of the answers.
private theorem sum_share_mul [Fintype Y] [DecidableEq Y] (x y : ℕ → Y) (T : ℕ) (g : Y → ℝ) :
    ∑ a, playShare x y T a * g a = (∑ t ∈ range T, (g (x t) + g (y t))) / (2 * T) := by
  rw [sum_add_distrib, sum_rounds x T g, sum_rounds y T g, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [playShare]
  push_cast
  ring

-- The shares are nonnegative, and they sum to one when there is a round.
private theorem share_facts [Fintype Y] [DecidableEq Y] (x y : ℕ → Y) {T : ℕ} (hT : 1 ≤ T) :
    (∀ a, 0 ≤ playShare x y T a) ∧ ∑ a, playShare x y T a = 1 := by
  refine ⟨fun a => div_nonneg (Nat.cast_nonneg _) (by positivity), ?_⟩
  have h := sum_share_mul x y T (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
  simp only [sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

-- The mean preference for `z` over the plays is at most `1/2 + R/(2T)`, for every `T`.
private theorem share_pref_le [Fintype Y] [DecidableEq Y] {P : Y → Y → ℝ}
    (hP : ∀ a b, P a b + P b a = 1) (x y : ℕ → Y) (T : ℕ) {R : ℝ}
    (hR : ∀ z, firstRegret P x y T z + secondRegret P x y T z ≤ R) (z : Y) :
    ∑ a, playShare x y T a * P z a ≤ 1 / 2 + R / (2 * T) := by
  rw [sum_share_mul]
  rcases Nat.eq_zero_or_pos T with h0 | hpos
  · subst h0
    simp
  · have hT : (0 : ℝ) < 2 * T := by positivity
    have hid := regrets_add hP x y T z
    have hs : ∑ t ∈ range T, (P z (x t) + P z (y t)) =
        firstRegret P x y T z + secondRegret P x y T z + T := by
      rw [hid, show (T : ℝ) = ∑ _t ∈ range T, (1 : ℝ) by simp, ← sum_add_distrib]
      exact sum_congr rfl fun t _ => by ring
    rw [hs, div_le_iff₀ hT]
    have := hR z
    have e : (1 / 2 + R / (2 * T)) * (2 * T) = T + R := by field_simp
    rw [e]
    linarith

-- The preference of a policy with the shares as weights over the point mass at `z`.
private theorem pref_of_share [Fintype Y] [DecidableEq Y] {P : Y → Y → ℝ}
    (hP : ∀ a b, P a b + P b a = 1) {x y : ℕ → Y} {T : ℕ} (hT : 1 ≤ T) (π : PMF Y)
    (hπ : ∀ a, (π a).toReal = playShare x y T a) (z : Y) :
    ∑ a, (π a).toReal * P a z = 1 - ∑ a, playShare x y T a * P z a := by
  have h1 := (share_facts x y hT).2
  rw [← h1, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [hπ a]
  linarith [hP a z, show playShare x y T a * P a z + playShare x y T a * P z a =
    playShare x y T a by rw [← mul_add, hP, mul_one]]

/-- **For $T \ge 1$ rounds, finitely many answers and real scores with $P(a, b) + P(b, a) = 1$, a
bound $R$ on the sum of the two regrets against every answer gives a law $\bar\pi$ of the $2T$
answers played with $P(\bar\pi \succ \rho) \ge 1/2 - R/(2T)$ for every probability law $\rho$.** Let
$Y$ be a finite set and $P : Y \times Y \to \mathbb R$ with $P(a, b) + P(b, a) = 1$ for all $a, b$.
Let $T \ge 1$, let $x_t, y_t \in Y$ be plays and let $R$ be a real number with
$\sum_{t < T} (P(z, y_t) - P(x_t, y_t)) + \sum_{t < T} (P(z, x_t) - P(y_t, x_t)) \le R$ for every
$z \in Y$, and let $\bar\pi(a) = (\#\{t < T : x_t = a\} + \#\{t < T : y_t = a\})/(2T)$. For
probability laws $\pi, \rho$ on $Y$ write $P(\pi \succ \rho) = \sum_{a, b} \pi(a) \rho(b) P(a, b)$;
when $P(a, b)$ is the probability that $a$ beats $b$, it is the probability that an answer drawn
from $\pi$ beats an independent answer drawn from $\rho$.

1. $\sum_a \bar\pi(a) P(z, a) \le 1/2 + R/(2T)$ for every $z \in Y$.
2. There is a probability law on $Y$ with the weights $\bar\pi(a)$; call it $\bar\pi$.
3. $P(\bar\pi \succ \rho) \ge 1/2 - R/(2T)$ for every probability law $\rho$ on $Y$.
4. If $R \le 0$, then $\bar\pi$ is a von Neumann winner: $P(\bar\pi \succ \rho) \ge 1/2$ for every
   probability law $\rho$ on $Y$.

Source: derived here, except that items 1, 3 and 4 are cases of the approximate saddle point of the
averages in a matrix game, applied to the symmetrized plays $(\delta_{x_t} + \delta_{y_t})/2$ of
both players: A. Blum and Y. Mansour, *Learning, regret minimization, and equilibria*, in N. Nisan
et al. (eds.), *Algorithmic Game Theory*, Cambridge University Press (2007), Chapter 4, §4.4, the
minimax argument after Theorem 4.9 ($v_{\max} - v_{\min} \le 2R/T$) (not read; unverified); Y.
Freund and R. E. Schapire, *Adaptive game playing using multiplicative weights*, Games and Economic
Behavior 29 (1999), 79–103 (not read; unverified). Background: N. Ailon, Z. Karnin and T. Joachims,
*Reducing dueling bandits to cardinal bandits*, Proceedings of the 31st International Conference on
Machine Learning (2014) (not read; unverified); R. Munos et al., *Nash Learning from Human
Feedback*, ICML 2024 (not read; unverified), for the preference game and von Neumann winners. -/
theorem average_play [Fintype Y] [DecidableEq Y] {P : Y → Y → ℝ}
    (hP : ∀ a b, P a b + P b a = 1) (x y : ℕ → Y) {T : ℕ} (hT : 1 ≤ T) {R : ℝ}
    (hR : ∀ z, firstRegret P x y T z + secondRegret P x y T z ≤ R) :
    (∀ z, ∑ a, playShare x y T a * P z a ≤ 1 / 2 + R / (2 * T)) ∧
    (∃ π : PMF Y, ∀ a, (π a).toReal = playShare x y T a) ∧
    (∀ π : PMF Y, (∀ a, (π a).toReal = playShare x y T a) →
      ∀ ρ : PMF Y, 1 / 2 - R / (2 * T) ≤ preference P π ρ) ∧
    (R ≤ 0 → ∀ π : PMF Y, (∀ a, (π a).toReal = playShare x y T a) →
      IsVonNeumannWinner P π) := by
  obtain ⟨hnn, hsum⟩ := share_facts x y hT
  have hle := share_pref_le hP x y T hR
  -- the policy with the shares as weights is at least `1/2 - R/(2T)` against every answer
  have hpure : ∀ π : PMF Y, (∀ a, (π a).toReal = playShare x y T a) →
      ∀ z, 1 / 2 - R / (2 * T) ≤ ∑ a, (π a).toReal * P a z := fun π hπ z => by
    rw [pref_of_share hP hT π hπ z]
    linarith [hle z]
  refine ⟨hle, ?_, fun π hπ ρ => ?_, fun hR0 π hπ => ?_⟩
  · have hs : ∑ a, ENNReal.ofReal (playShare x y T a) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hnn a, hsum, ENNReal.ofReal_one]
    exact ⟨PMF.ofFintype _ hs, fun a => by
      simp [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hnn a)]⟩
  · have hρ := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one ρ
    have e : preference P π ρ = ∑ z, (ρ z).toReal * ∑ a, (π a).toReal * P a z := by
      rw [preference]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun z _ => by ring
    rw [e]
    calc 1 / 2 - R / (2 * T) = ∑ z, (ρ z).toReal * (1 / 2 - R / (2 * T)) := by
          rw [← sum_mul, hρ, one_mul]
      _ ≤ ∑ z, (ρ z).toReal * ∑ a, (π a).toReal * P a z :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpure π hπ z) ENNReal.toReal_nonneg
  · rw [isVonNeumannWinner_iff_forall_pure]
    intro z
    have hT' : (0 : ℝ) < 2 * T := by
      have : (1 : ℝ) ≤ T := by exact_mod_cast hT
      linarith
    have : R / (2 * T) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hR0 hT'.le
    linarith [hpure π hπ z]

/-- **For answers in a finite set and a preference with $P(a, b) + P(b, a) = 1$, every limit of the
laws of the answers played along horizons $T_k$ whose bounds on the sums of the regrets satisfy
$R_{T_k}/T_k \to 0$ is a von Neumann winner.** Let $Y$ be a finite set and
$P : Y \times Y \to \mathbb R$ with $P(a, b) + P(b, a) = 1$ for all $a, b$. Let $x_t, y_t \in Y$ be
plays for $t = 0, 1, \dots$, and let $R_T$ be real numbers with
$\sum_{t < T} (P(z, y_t) - P(x_t, y_t)) + \sum_{t < T} (P(z, x_t) - P(y_t, x_t)) \le R_T$ for every
$T \ge 0$ and every $z \in Y$. Let $T_0, T_1, \dots$ be horizons with $R_{T_k}/T_k \to 0$ (division
by $0$ gives $0$); they need not tend to infinity, slowly or fast. Let $\pi$ be a probability law on
$Y$ with $\bar\pi_{T_k}(a) \to \pi(a)$ for every $a$, where
$\bar\pi_T(a) = (\#\{t < T : x_t = a\} + \#\{t < T : y_t = a\})/(2T)$. Then
$\sum_{a, b} \pi(a) \rho(b) P(a, b) \ge 1/2$ for every probability law $\rho$ on $Y$: $\pi$ is a von
Neumann winner.

Source: derived here. Background: R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024
(not read; unverified), for the preference game and von Neumann winners. -/
theorem average_play_limit [Fintype Y] [DecidableEq Y] {P : Y → Y → ℝ}
    (hP : ∀ a b, P a b + P b a = 1) (x y : ℕ → Y) {R : ℕ → ℝ}
    (hR : ∀ T z, firstRegret P x y T z + secondRegret P x y T z ≤ R T) {φ : ℕ → ℕ}
    (hRφ : Tendsto (fun k => R (φ k) / φ k) atTop (𝓝 0)) {π : PMF Y}
    (hπ : ∀ a, Tendsto (fun k => playShare x y (φ k) a) atTop (𝓝 (π a).toReal)) :
    IsVonNeumannWinner P π := by
  rw [isVonNeumannWinner_iff_forall_pure]
  intro z
  have hlim : Tendsto (fun k => ∑ a, playShare x y (φ k) a * P z a) atTop
      (𝓝 (∑ a, (π a).toReal * P z a)) :=
    tendsto_finsetSum _ fun a _ => (hπ a).mul_const _
  have hlim2 : Tendsto (fun k => 1 / 2 + R (φ k) / (2 * φ k)) atTop (𝓝 (1 / 2 + 0 / 2)) := by
    refine tendsto_const_nhds.add ?_
    refine (hRφ.div_const 2).congr fun k => ?_
    ring
  have hle : ∑ a, (π a).toReal * P z a ≤ 1 / 2 + 0 / 2 :=
    le_of_tendsto_of_tendsto' hlim hlim2 fun k => share_pref_le hP x y (φ k) (hR (φ k)) z
  have hπ1 := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one π
  have e : ∑ a, (π a).toReal * P a z = 1 - ∑ a, (π a).toReal * P z a := by
    rw [← hπ1, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    linarith [hP a z, show (π a).toReal * P a z + (π a).toReal * P z a = (π a).toReal by
      rw [← mul_add, hP, mul_one]]
  rw [e]
  linarith

/-- **For real scores with $P(a, b) + P(b, a) = 1$, if $P(z, a) \ge 1/2 + \Delta$ for every
$a \ne z$, with $\Delta > 0$, the number of plays of the two learners that are not $z$ is at most
$(R_1(z) + R_2(z))/\Delta$.** Let $Y$ be a set, $P : Y \times Y \to \mathbb R$ with
$P(a, b) + P(b, a) = 1$ for all $a, b$, and let $z \in Y$ and $\Delta > 0$ satisfy
$P(z, a) \ge 1/2 + \Delta$ for every $a \ne z$. For plays $x_t, y_t \in Y$ and every number
$T \ge 0$ of rounds, the count of the plays of both learners that are not $z$ satisfies
$$\#\{t < T : x_t \ne z\} + \#\{t < T : y_t \ne z\} \le \frac{R_1(z) + R_2(z)}{\Delta},$$
where $R_1(z) = \sum_{t < T} (P(z, y_t) - P(x_t, y_t))$ and
$R_2(z) = \sum_{t < T} (P(z, x_t) - P(y_t, x_t))$. When $P(a, b)$ is the probability that $a$ beats
$b$, the hypothesis says that $z$ beats every other answer with probability at least $1/2 + \Delta$.

Source: derived here. -/
theorem clear_winner [DecidableEq Y] {P : Y → Y → ℝ} (hP : ∀ a b, P a b + P b a = 1)
    {z : Y} {Δ : ℝ} (hΔ : 0 < Δ) (hz : ∀ a, a ≠ z → 1 / 2 + Δ ≤ P z a) (x y : ℕ → Y)
    (T : ℕ) :
    (((#{t ∈ range T | x t ≠ z} + #{t ∈ range T | y t ≠ z} : ℕ) : ℝ) ≤
      (firstRegret P x y T z + secondRegret P x y T z) / Δ) := by
  have hzz : P z z = 1 / 2 := by linarith [hP z z]
  have hterm : ∀ a, Δ * (if a ≠ z then (1 : ℝ) else 0) ≤ P z a - 1 / 2 := by
    intro a
    by_cases h : a = z
    · subst h; simp [hzz]
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte, mul_one]
      linarith [hz a h]
  rw [le_div_iff₀ hΔ, regrets_add hP]
  push_cast
  rw [natCast_card_filter, natCast_card_filter, add_mul, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  linarith [hterm (x t), hterm (y t)]

-- A function of the two plays of a round is integrable.
private theorem integrable_plays [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {x y : Ω → Y}
    (hx : Measurable x) (hy : Measurable y) (g : Y → Y → ℝ) :
    Integrable (fun ω => g (x ω) (y ω)) μ := by
  have := Fintype.ofFinite Y
  have hm : Measurable (fun ω => g (x ω) (y ω)) :=
    (measurable_of_countable (fun p : Y × Y => g p.1 p.2)).comp (hx.prodMk hy)
  refine Integrable.of_bound hm.aestronglyMeasurable (∑ p : Y × Y, |g p.1 p.2|)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact single_le_sum (f := fun p : Y × Y => |g p.1 p.2|) (fun _ _ => abs_nonneg _)
    (mem_univ (x ω, y ω))

/-- **For real scores with $P(a, b) + P(b, a) = 1$ on finitely many answers, random plays and
integrable outcomes $W_t$ with $\mathbb E[W_t 1_{A_{ab}}] = P(a, b) \Pr(A_{ab})$ on every event
$A_{ab} = \{x_t = a, y_t = b\}$, the regrets computed with the payments $W_t$ and $1 - W_t$ have the
means of the regrets, and these means add up as in the identity.** Let $Y$ be a finite set in which
every subset is measurable, and $P : Y \times Y \to \mathbb R$ with $P(a, b) + P(b, a) = 1$ for all
$a, b$. On a probability space let, for every $t \ge 0$, $x_t$ and $y_t$ be random answers and $W_t$
an integrable real random variable with
$\mathbb E[W_t\, 1\{x_t = a, y_t = b\}] = P(a, b)\, \Pr(x_t = a, y_t = b)$ for all $a, b \in Y$;
$W_t$ need not be $0$ or $1$. The first learner is paid $W_t$ in round $t$ and the second $1 - W_t$.
For every $T \ge 0$ and every $z \in Y$, with the regrets
$R_1(z) = \sum_{t < T} (P(z, y_t) - P(x_t, y_t))$ and
$R_2(z) = \sum_{t < T} (P(z, x_t) - P(y_t, x_t))$ of the random plays:

1. $\mathbb E \sum_{t < T} W_t = \mathbb E \sum_{t < T} P(x_t, y_t)$;
2. $\mathbb E \sum_{t < T} (P(z, y_t) - W_t) = \mathbb E R_1(z)$;
3. $\mathbb E \sum_{t < T} (P(z, x_t) - (1 - W_t)) = \mathbb E R_2(z)$;
4. the sum of the two means of items 2 and 3 is
   $\mathbb E \sum_{t < T} ((P(z, x_t) - 1/2) + (P(z, y_t) - 1/2))$.

Source: derived here. -/
theorem only_wins_seen [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Y → Y → ℝ} (hP : ∀ a b, P a b + P b a = 1) {x y : ℕ → Ω → Y}
    (hx : ∀ t, Measurable (x t)) (hy : ∀ t, Measurable (y t)) {W : ℕ → Ω → ℝ}
    (hW : ∀ t, Integrable (W t) μ)
    (hmean : ∀ t a b, ∫ ω, {ω | x t ω = a ∧ y t ω = b}.indicator (W t) ω ∂μ =
      P a b * μ.real {ω | x t ω = a ∧ y t ω = b}) (T : ℕ) (z : Y) :
    ∫ ω, ∑ t ∈ range T, W t ω ∂μ = ∫ ω, ∑ t ∈ range T, P (x t ω) (y t ω) ∂μ ∧
    ∫ ω, ∑ t ∈ range T, (P z (y t ω) - W t ω) ∂μ =
      ∫ ω, firstRegret P (fun t => x t ω) (fun t => y t ω) T z ∂μ ∧
    ∫ ω, ∑ t ∈ range T, (P z (x t ω) - (1 - W t ω)) ∂μ =
      ∫ ω, secondRegret P (fun t => x t ω) (fun t => y t ω) T z ∂μ ∧
    ∫ ω, ∑ t ∈ range T, (P z (y t ω) - W t ω) ∂μ +
        ∫ ω, ∑ t ∈ range T, (P z (x t ω) - (1 - W t ω)) ∂μ =
      ∫ ω, ∑ t ∈ range T, ((P z (x t ω) - 1 / 2) + (P z (y t ω) - 1 / 2)) ∂μ := by
  have := Fintype.ofFinite Y
  classical
  -- the cells of the plays of round `t`
  have hS : ∀ t a b, MeasurableSet {ω | x t ω = a ∧ y t ω = b} := fun t a b =>
    ((hx t) (measurableSet_singleton a)).inter ((hy t) (measurableSet_singleton b))
  have hcell : ∀ (t : ℕ) (f : Ω → ℝ) ω,
      f ω = ∑ a, ∑ b, {ω | x t ω = a ∧ y t ω = b}.indicator f ω := by
    intro t f ω
    rw [Fintype.sum_eq_single (x t ω) fun a ha => sum_eq_zero fun b _ =>
      Set.indicator_of_notMem (show ω ∉ {ω' | x t ω' = a ∧ y t ω' = b} from
        fun h => ha h.1.symm) _]
    rw [Fintype.sum_eq_single (y t ω) fun b hb =>
      Set.indicator_of_notMem (show ω ∉ {ω' | x t ω' = x t ω ∧ y t ω' = b} from
        fun h => hb h.2.symm) _]
    exact (Set.indicator_of_mem (show ω ∈ {ω' | x t ω' = x t ω ∧ y t ω' = y t ω} from
      ⟨rfl, rfl⟩) _).symm
  -- the mean of a win and the mean of its probability
  have hWt : ∀ t, ∫ ω, W t ω ∂μ = ∫ ω, P (x t ω) (y t ω) ∂μ := by
    intro t
    have h1 : ∫ ω, W t ω ∂μ = ∑ a, ∑ b, P a b * μ.real {ω | x t ω = a ∧ y t ω = b} := by
      rw [integral_congr_ae (ae_of_all _ (hcell t (W t))), integral_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun b _ => (hW t).indicator (hS t a b)]
      refine sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => (hW t).indicator (hS t a b)]
      exact sum_congr rfl fun b _ => hmean t a b
    have h2 : ∫ ω, P (x t ω) (y t ω) ∂μ =
        ∑ a, ∑ b, P a b * μ.real {ω | x t ω = a ∧ y t ω = b} := by
      have e : ∀ ω, P (x t ω) (y t ω) =
          ∑ a, ∑ b, {ω | x t ω = a ∧ y t ω = b}.indicator (fun _ => P a b) ω := by
        intro ω
        rw [hcell t (fun ω => P (x t ω) (y t ω)) ω]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        by_cases h : x t ω = a ∧ y t ω = b
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, h.1, h.2]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
      have hi : ∀ a b, Integrable ({ω | x t ω = a ∧ y t ω = b}.indicator
          (fun _ => P a b)) μ := fun a b => (integrable_const _).indicator (hS t a b)
      rw [integral_congr_ae (ae_of_all _ e), integral_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun b _ => hi a b]
      refine sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => hi a b]
      refine sum_congr rfl fun b _ => ?_
      rw [integral_indicator_const _ (hS t a b), smul_eq_mul, mul_comm]
    rw [h1, h2]
  have hiP : ∀ t (g : Y → Y → ℝ), Integrable (fun ω => g (x t ω) (y t ω)) μ :=
    fun t g => integrable_plays (hx t) (hy t) g
  have h1 : ∫ ω, ∑ t ∈ range T, W t ω ∂μ = ∫ ω, ∑ t ∈ range T, P (x t ω) (y t ω) ∂μ := by
    rw [integral_finsetSum _ fun t _ => hW t, integral_finsetSum _ fun t _ => hiP t P]
    exact sum_congr rfl fun t _ => hWt t
  have h2 : ∫ ω, ∑ t ∈ range T, (P z (y t ω) - W t ω) ∂μ =
      ∫ ω, firstRegret P (fun t => x t ω) (fun t => y t ω) T z ∂μ := by
    simp only [firstRegret]
    have hi1 : ∀ t, Integrable (fun ω => P z (y t ω) - W t ω) μ := fun t =>
      (hiP t fun _ b => P z b).sub (hW t)
    have hi2 : ∀ t, Integrable (fun ω => P z (y t ω) - P (x t ω) (y t ω)) μ := fun t =>
      (hiP t fun _ b => P z b).sub (hiP t P)
    rw [integral_finsetSum _ fun t _ => hi1 t, integral_finsetSum _ fun t _ => hi2 t]
    refine sum_congr rfl fun t _ => ?_
    rw [integral_sub (hiP t fun _ b => P z b) (hW t),
      integral_sub (hiP t fun _ b => P z b) (hiP t P), hWt t]
  have h3 : ∫ ω, ∑ t ∈ range T, (P z (x t ω) - (1 - W t ω)) ∂μ =
      ∫ ω, secondRegret P (fun t => x t ω) (fun t => y t ω) T z ∂μ := by
    simp only [secondRegret]
    have hi1 : ∀ t, Integrable (fun ω => P z (x t ω) - (1 - W t ω)) μ := fun t =>
      (hiP t fun a _ => P z a).sub ((integrable_const 1).sub (hW t))
    have hi2 : ∀ t, Integrable (fun ω => P z (x t ω) - P (y t ω) (x t ω)) μ := fun t =>
      (hiP t fun a _ => P z a).sub (hiP t fun a b => P b a)
    rw [integral_finsetSum _ fun t _ => hi1 t, integral_finsetSum _ fun t _ => hi2 t]
    refine sum_congr rfl fun t _ => ?_
    have e : ∀ ω, P (y t ω) (x t ω) = 1 - P (x t ω) (y t ω) := fun ω => by
      linarith [hP (x t ω) (y t ω)]
    simp only [e]
    have j1 : Integrable (fun ω => 1 - W t ω) μ := (integrable_const 1).sub (hW t)
    have j2 : Integrable (fun ω => 1 - P (x t ω) (y t ω)) μ :=
      (integrable_const 1).sub (hiP t P)
    rw [integral_sub (hiP t fun a _ => P z a) j1, integral_sub (hiP t fun a _ => P z a) j2,
      integral_sub (integrable_const 1) (hW t), integral_sub (integrable_const 1) (hiP t P),
      hWt t]
  refine ⟨h1, h2, h3, ?_⟩
  rw [h2, h3, ← integral_add]
  · exact integral_congr_ae (ae_of_all _ fun ω => regrets_add hP _ _ T z)
  · exact integrable_finsetSum _ fun t _ => (hiP t fun _ b => P z b).sub (hiP t P)
  · exact integrable_finsetSum _ fun t _ =>
      (hiP t fun a _ => P z a).sub (hiP t fun a b => P b a)

end Cslib.MachineLearning.DuelsBetweenTwoLearners
