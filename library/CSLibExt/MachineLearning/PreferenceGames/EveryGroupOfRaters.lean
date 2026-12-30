/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PreferenceGames.UnregularizedGame
import MathlibExt.Probability.FiniteProbability
import MathlibExt.Probability.ProbabilityMassFunction.MapBind
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# What a mixture guarantees to every group of raters

Raters come in groups with different preferences. A policy trained on the pooled preference serves
the average rater: what does it give to each group, and what can one policy promise to every group
at once?

There are finitely many answers $y \in Y$ and finitely many groups $i$, the group $i$ with the
weight $w_i$ (the weights sum to $1$) and the preference $P_i(y, y')$, the probability that one of
its raters prefers $y$ to $y'$. The pooled preference is $P = \sum_i w_i P_i$. For a policy $\pi$, a
probability law on $Y$, the win rate for the group $i$ against an answer $y$ is
$P_i(\pi, y) = \sum_x \pi(x) P_i(x, y)$. A von Neumann winner of a preference is a policy that is
preferred to every policy with probability at least $1/2$. Some statements need only an upper or
only a lower bound on the numbers $P_i(y, y')$; then the win rate is a weighted mean of real
numbers, and it is a probability when they lie in $[0, 1]$.

* `pooledPreference`: the pooled preference $\sum_i w_i P_i$.
* `pooled_winner_guarantee`: when all preferences are at most $1$, a von Neumann winner of the
  pooled preference gives the group $i$ of weight $w_i > 0$ the win rate at least
  $1 - 1/(2 w_i)$ against every answer.
* `pooled_winner_guarantee_sharp`: on two answers, for every group of positive weight, some
  preferences make $\max(0, 1 - 1/(2 w_i))$ the win rate of this group under a von Neumann winner of
  the pooled preference.
* `larger_group_takes_all`: when a group of weight above $1/2$ surely prefers the first of two
  answers and every other group surely prefers the second, the only von Neumann winner of the pooled
  preference is the point mass at the first answer, and every other group loses all its
  comparisons against the second answer.
* `mixture_of_group_winners`: when all preferences are nonnegative, drawing a group with the weights
  $w_i$ and then a von Neumann winner of its own preference gives every group $i$ the win rate at
  least $w_i/2$ against every answer.
* `different_favorites`: when $P_i(y, y') + P_i(y', y) = 1$ and every group surely prefers its own
  favorite answer to every other answer and is indifferent between the others, the smallest win rate
  of a policy $\pi$ for the group $i$ is $\pi(f_i)/2$, attained against its favorite $f_i$; with
  different favorites, guarantees $c_i$ to all the groups have $\sum_i 2 c_i \le 1$, and for drawing
  the group first the smallest win rate of the group $i$ is exactly $w_i/2$.
* `mixture_can_lose_pooled`: with three answers and two groups of weights $1 - v$ and $v$, drawing
  the group first wins only $1/2 - v/2 + v^2$ of the pooled comparisons against one answer, below
  $1/2$ for $0 < v < 1/2$ and $23/50$ for $v = 2/5$.

**Reading.** Training on the pooled preference can ignore a minority entirely: no positive win rate
against every answer is guaranteed to a group of weight at most $1/2$. Drawing the group first and
then its own von Neumann winner gives every group a win rate of at least half its weight against
every answer, whatever the other groups want; and when the groups have different sure favorites and
are otherwise indifferent, no policy can raise one of these guarantees without lowering another. The
price is paid on the pooled preference, on which this policy can lose.

Nothing is claimed for groups that are not known, for prompts, for regularized policies or for
raters who report strategically.

## References

* R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024 (not read; unverified): the game
  between two policies whose payoff is the preference.
-/

@[expose] public section

namespace Cslib.MachineLearning.PreferenceGame.EveryGroupOfRaters

open Unregularized Finset
open MathlibExt.Probability.FiniteProbability (sum_toReal_eq_one)

variable {ι Y : Type*} [Fintype ι] [Fintype Y]

/-- **Pooled preference of groups of raters.** Let $Y$ be a finite set of answers and $I$ a finite
set of groups of raters, the group $i$ with the weight $w_i$, where $w$ is a probability mass
function on $I$, and the preference $P_i : Y \times Y \to \mathbb{R}$, $P_i(y, y')$ being read, when
it lies in $[0, 1]$, as the probability that a rater of the group prefers $y$ to $y'$. The pooled
preference is

$$P(y, y') = \sum_{i \in I} w_i\, P_i(y, y'),$$

which for preferences in $[0, 1]$ is the preference of a rater whose group is drawn, the group $i$
with probability $w_i$.

Source: introduced here. -/
noncomputable def pooledPreference (w : PMF ι) (P : ι → Y → Y → ℝ) (y y' : Y) : ℝ :=
  ∑ k, (w k).toReal * P k y y'

/-! ### Pooled preferences and mixtures -/

-- The preference for the pooled preference is the weighted mean of the preferences of the groups.
private theorem preference_pooled (w : PMF ι) (P : ι → Y → Y → ℝ) (π π' : PMF Y) :
    preference (pooledPreference w P) π π' = ∑ k, (w k).toReal * preference (P k) π π' := by
  unfold preference pooledPreference
  calc ∑ y, (π y).toReal * ∑ y', (π' y').toReal * ∑ k, (w k).toReal * P k y y'
    _ = ∑ y, ∑ k, (w k).toReal * ((π y).toReal * ∑ y', (π' y').toReal * P k y y') :=
        Finset.sum_congr rfl fun y _ => by
          have h : ∑ y', (π' y').toReal * ∑ k, (w k).toReal * P k y y' =
              ∑ k, (w k).toReal * ∑ y', (π' y').toReal * P k y y' := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y' _ => by ring
          rw [h, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k, ∑ y, (w k).toReal * ((π y).toReal * ∑ y', (π' y').toReal * P k y y') :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]

omit [Fintype Y] in
-- With preferences whose two orders sum to `1`, so does the pooled preference.
private theorem pooled_add_swap (w : PMF ι) {P : ι → Y → Y → ℝ}
    (hsum : ∀ k y y', P k y y' + P k y' y = 1) (y y' : Y) :
    pooledPreference w P y y' + pooledPreference w P y' y = 1 := by
  unfold pooledPreference
  rw [← Finset.sum_add_distrib]
  calc ∑ k, ((w k).toReal * P k y y' + (w k).toReal * P k y' y) = ∑ k, (w k).toReal :=
        Finset.sum_congr rfl fun k _ => by rw [← mul_add, hsum, mul_one]
    _ = 1 := sum_toReal_eq_one w

-- The preference of a mixture is the weighted mean of the preferences of its parts.
private theorem preference_bind (P : Y → Y → ℝ) (w : PMF ι) (π : ι → PMF Y) (π' : PMF Y) :
    preference P (w.bind π) π' = ∑ k, (w k).toReal * preference P (π k) π' := by
  unfold preference
  simp only [PMF.toReal_bind_apply_of_fintype]
  calc ∑ y, (∑ k, (w k).toReal * (π k y).toReal) * ∑ y', (π' y').toReal * P y y'
    _ = ∑ y, ∑ k, (w k).toReal * ((π k y).toReal * ∑ y', (π' y').toReal * P y y') :=
        Finset.sum_congr rfl fun y _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k, ∑ y, (w k).toReal * ((π k y).toReal * ∑ y', (π' y').toReal * P y y') :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]

-- The preference of a point mass over a point mass.
private theorem preference_pure_pure (P : Y → Y → ℝ) (y y' : Y) :
    preference P (PMF.pure y) (PMF.pure y') = P y y' := by
  classical
  rw [preference_pure_right, Finset.sum_eq_single y (fun b _ hb => by simp [PMF.pure_apply, hb])
    (by simp)]
  simp [PMF.pure_apply]

-- A win rate against an answer is at most `1` when the preferences are at most `1`.
private theorem preference_pure_le_one {P : Y → Y → ℝ} (hle : ∀ y y', P y y' ≤ 1) (π : PMF Y)
    (y : Y) : preference P π (PMF.pure y) ≤ 1 := by
  rw [preference_pure_right]
  calc ∑ x, (π x).toReal * P x y ≤ ∑ x, (π x).toReal * 1 :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hle x y) ENNReal.toReal_nonneg
    _ = 1 := by rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul]

-- A win rate against an answer is nonnegative when the preferences are nonnegative.
private theorem preference_pure_nonneg {P : Y → Y → ℝ} (hnonneg : ∀ y y', 0 ≤ P y y')
    (π : PMF Y) (y : Y) : 0 ≤ preference P π (PMF.pure y) := by
  rw [preference_pure_right]
  exact Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hnonneg x y)

/-! ### The von Neumann winner of the pooled preference -/

/-- **When all preferences are at most $1$, a von Neumann winner $\pi$ of the pooled preference has
$w_i P_i(\pi, y) \ge w_i - 1/2$ for every group $i$ and every answer $y$, so the group $i$ of weight
$w_i > 0$ gets the win rate at least $1 - 1/(2 w_i)$ against every answer.** Let $Y$ be a finite set
of answers and $I$ a finite set of groups of raters, the group $i$ with the weight $w_i$, where $w$
is a probability mass function on $I$, and with the preference $P_i : Y \times Y \to \mathbb{R}$,
$P_i(y, y')$ being read, when it lies in $[0, 1]$, as the probability that a rater of the group
prefers $y$ to $y'$. The pooled preference is $P = \sum_i w_i P_i$. For a probability mass function
$\pi$ on $Y$ (a policy), a preference $Q$ and an answer $y$, let
$Q(\pi, y) = \sum_x \pi(x)\, Q(x, y)$ be the win rate of $\pi$ against $y$ under $Q$, a weighted
mean of the numbers $Q(x, y)$, which is a probability when they lie in $[0, 1]$; $\pi$ is a von
Neumann winner of $Q$ if $\sum_{x, x'} \pi(x)\, \pi'(x')\, Q(x, x') \ge 1/2$ for every policy
$\pi'$. Assume $P_k(y, y') \le 1$ for all groups $k$ and answers $y, y'$, and let $\pi$ be a von
Neumann winner of $P$. Then for every group $i$ and every answer $y$:

1. $w_i P_i(\pi, y) \ge w_i - 1/2$;
2. if $w_i > 0$, then $P_i(\pi, y) \ge 1 - 1/(2 w_i)$.

Source: derived here. The game between two policies whose payoff is the preference, with its Nash
equilibria, the von Neumann winners, is the subject of R. Munos et al., *Nash Learning from Human
Feedback*, ICML 2024 (not read; unverified). -/
theorem pooled_winner_guarantee (w : PMF ι) {P : ι → Y → Y → ℝ}
    (hle : ∀ k y y', P k y y' ≤ 1) {π : PMF Y}
    (hπ : IsVonNeumannWinner (pooledPreference w P) π) (j : ι) (y : Y) :
    (w j).toReal - 1 / 2 ≤ (w j).toReal * preference (P j) π (PMF.pure y) ∧
      (0 < (w j).toReal → 1 - 1 / (2 * (w j).toReal) ≤ preference (P j) π (PMF.pure y)) := by
  classical
  have hwin := hπ (PMF.pure y)
  rw [preference_pooled] at hwin
  have hrest : ∑ k ∈ univ.erase j, (w k).toReal * preference (P k) π (PMF.pure y) ≤
      ∑ k ∈ univ.erase j, (w k).toReal := Finset.sum_le_sum fun k _ =>
    mul_le_of_le_one_right ENNReal.toReal_nonneg (preference_pure_le_one (hle k) π y)
  have hw : ∑ k ∈ univ.erase j, (w k).toReal = 1 - (w j).toReal := by
    rw [← sum_toReal_eq_one w, ← Finset.add_sum_erase _ _ (mem_univ j)]
    ring
  rw [← Finset.add_sum_erase _ _ (mem_univ j)] at hwin
  have h1 : (w j).toReal - 1 / 2 ≤ (w j).toReal * preference (P j) π (PMF.pure y) := by
    linarith
  refine ⟨h1, fun hpos => ?_⟩
  have h2 : 1 - 1 / (2 * (w j).toReal) = ((w j).toReal - 1 / 2) / (w j).toReal := by
    field_simp
  rw [h2, div_le_iff₀ hpos]
  linarith

/-- **Preferences of groups of raters on two answers.** For a set $I$ of groups and real numbers
$q_k$, $k \in I$, the group $k$ has on the two answers $0$ and $1$ the preference $P_k(0, 1) = q_k$,
$P_k(1, 0) = 1 - q_k$ and $P_k(0, 0) = P_k(1, 1) = 1/2$.

Source: introduced here. -/
noncomputable def twoAnswerPreference (q : ι → ℝ) (k : ι) (y y' : Fin 2) : ℝ :=
  if y = y' then 1 / 2 else if y = 0 then q k else 1 - q k

omit [Fintype ι] [Fintype Y] in
-- The values of the two-answer preferences.
private theorem twoAnswerPreference_valid {q : ι → ℝ} (hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1) (k : ι)
    (y y' : Fin 2) : 0 ≤ twoAnswerPreference q k y y' ∧
      twoAnswerPreference q k y y' + twoAnswerPreference q k y' y = 1 := by
  have := hq k
  fin_cases y <;> fin_cases y' <;> simp [twoAnswerPreference] <;> norm_num <;> linarith

-- The pooled two-answer preference of `0` over `1` is the weighted mean of the `q k`.
private theorem pooled_twoAnswer (w : PMF ι) (q : ι → ℝ) :
    pooledPreference w (twoAnswerPreference q) 0 1 = ∑ k, (w k).toReal * q k := by
  simp [pooledPreference, twoAnswerPreference]

/-- **For every group $i$ of weight $w_i > 0$ there are preferences on two answers, with values in
$[0, 1]$ and with $P_k(y, y') + P_k(y', y) = 1$, for which the point mass at the first answer is a
von Neumann winner of the pooled preference and gives the group $i$ the win rate
$\max(0, 1 - 1/(2 w_i))$ against the second answer.** Take two answers $0$ and $1$ and a finite set
$I$ of groups of raters, with weights given by a probability mass function $w$ on $I$. For numbers
$q_k$, $k \in I$, let the group $k$ have the preference $P_k$ with $P_k(0, 1) = q_k$,
$P_k(1, 0) = 1 - q_k$ and $P_k(0, 0) = P_k(1, 1) = 1/2$, and let $P = \sum_k w_k P_k$ be the pooled
preference. For a policy $\pi$ (a probability mass function on the answers), a preference $Q$ and an
answer $y$, let $Q(\pi, y) = \sum_x \pi(x)\, Q(x, y)$ be the win rate of $\pi$ against $y$ under
$Q$; $\pi$ is a von Neumann winner of $Q$ if $\sum_{x, x'} \pi(x)\, \pi'(x')\, Q(x, x') \ge 1/2$ for
every policy $\pi'$, and $\delta_y$ is the point mass at $y$. Let $i$ be a group with $w_i > 0$.
Then there are numbers $q_k$ such that:

1. $0 \le P_k(y, y')$ and $P_k(y, y') + P_k(y', y) = 1$ for all groups $k$ and answers $y, y'$;
2. $\delta_0$ is a von Neumann winner of $P$;
3. $P_i(\delta_0, 1) = \max(0, 1 - 1/(2 w_i))$.

Source: derived here. The game between two policies whose payoff is the preference, with its Nash
equilibria, the von Neumann winners, is the subject of R. Munos et al., *Nash Learning from Human
Feedback*, ICML 2024 (not read; unverified). -/
theorem pooled_winner_guarantee_sharp (w : PMF ι) (j : ι)
    (hj : 0 < (w j).toReal) :
    ∃ q : ι → ℝ, (∀ k y y', 0 ≤ twoAnswerPreference q k y y' ∧
        twoAnswerPreference q k y y' + twoAnswerPreference q k y' y = 1) ∧
      IsVonNeumannWinner (pooledPreference w (twoAnswerPreference q)) (PMF.pure 0) ∧
      preference (twoAnswerPreference q j) (PMF.pure 0) (PMF.pure 1) =
        max 0 (1 - 1 / (2 * (w j).toReal)) := by
  classical
  set a := max 0 (1 - 1 / (2 * (w j).toReal)) with ha
  have ha0 : 0 ≤ a := le_max_left _ _
  have ha1 : a ≤ 1 := max_le zero_le_one (by
    have : 0 ≤ 1 / (2 * (w j).toReal) := by positivity
    linarith)
  have haw : (w j).toReal - 1 / 2 ≤ (w j).toReal * a := by
    have h1 : 1 - 1 / (2 * (w j).toReal) ≤ a := le_max_right _ _
    have h2 : (w j).toReal * (1 - 1 / (2 * (w j).toReal)) = (w j).toReal - 1 / 2 := by
      field_simp
    nlinarith
  let q : ι → ℝ := fun k => if k = j then a else 1
  have hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1 := fun k => by
    by_cases hk : k = j <;> simp [q, hk, ha0, ha1]
  refine ⟨q, twoAnswerPreference_valid hq, ?_, ?_⟩
  · refine (isVonNeumannWinner_pure_iff (pooled_add_swap w fun k y y' =>
      (twoAnswerPreference_valid hq k y y').2) 0).2 fun y' hy' => ?_
    have hy1 : y' = 1 := by
      fin_cases y'
      · exact absurd rfl hy'
      · rfl
    subst hy1
    rw [pooled_twoAnswer]
    have hsplit : ∑ k, (w k).toReal * q k = ∑ k, ((w k).toReal +
        (w k).toReal * (if k = j then a - 1 else 0)) := Finset.sum_congr rfl fun k _ => by
      by_cases hk : k = j
      · simp [q, hk]
        ring
      · simp [q, hk]
    rw [hsplit, Finset.sum_add_distrib, sum_toReal_eq_one]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    linarith
  · rw [preference_pure_pure]
    simp [twoAnswerPreference, q]

/-- **When a group of weight $w_i > 1/2$ surely prefers the first of two answers and every other
group surely prefers the second, the point mass at the first answer is the only von Neumann winner
of the pooled preference, and it gives every other group the win rate $0$ against the second
answer.** Take two answers $0$ and $1$ and a finite set $I$ of groups of raters, with weights given
by a probability mass function $w$ on $I$. For numbers $q_k$, $k \in I$, let the group $k$ have the
preference $P_k$ with $P_k(0, 1) = q_k$, $P_k(1, 0) = 1 - q_k$ and $P_k(0, 0) = P_k(1, 1) = 1/2$,
and let $P = \sum_k w_k P_k$ be the pooled preference. For a policy $\pi$ (a probability mass
function on the answers), a preference $Q$ and an answer $y$, let
$Q(\pi, y) = \sum_x \pi(x)\, Q(x, y)$ be the win rate of $\pi$ against $y$ under $Q$; $\pi$ is a von
Neumann winner of $Q$ if $\sum_{x, x'} \pi(x)\, \pi'(x')\, Q(x, x') \ge 1/2$ for every policy
$\pi'$, and $\delta_y$ is the point mass at $y$. Let $i$ be a group with $w_i > 1/2$, and let
$q_i = 1$ and $q_k = 0$ for every group $k \ne i$. Then:

1. a policy is a von Neumann winner of $P$ if and only if it is $\delta_0$;
2. $P_k(\delta_0, 1) = 0$ for every group $k \ne i$.

Source: derived here. The game between two policies whose payoff is the preference, with its Nash
equilibria, the von Neumann winners, is the subject of R. Munos et al., *Nash Learning from Human
Feedback*, ICML 2024 (not read; unverified). -/
theorem larger_group_takes_all [DecidableEq ι] (w : PMF ι) (j : ι) (hj : 1 / 2 < (w j).toReal) :
    (∀ π : PMF (Fin 2), IsVonNeumannWinner
        (pooledPreference w (twoAnswerPreference fun k => if k = j then 1 else 0)) π ↔
        π = PMF.pure 0) ∧
      ∀ k, k ≠ j → preference (twoAnswerPreference (fun k => if k = j then (1 : ℝ) else 0) k)
        (PMF.pure 0) (PMF.pure 1) = 0 := by
  set q : ι → ℝ := fun k => if k = j then 1 else 0 with hqdef
  have hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1 := fun k => by by_cases hk : k = j <;> simp [q, hk]
  refine ⟨fun π => isVonNeumannWinner_iff_eq_pure (pooled_add_swap w fun k y y' =>
      (twoAnswerPreference_valid hq k y y').2) fun y' hy' => ?_, fun k hk => ?_⟩
  · have hy1 : y' = 1 := by
      fin_cases y'
      · exact absurd rfl hy'
      · rfl
    subst hy1
    rw [pooled_twoAnswer]
    simp only [q, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    exact hj
  · rw [preference_pure_pure]
    simp [twoAnswerPreference, q, hk]

/-! ### Drawing the group first -/

omit [Fintype ι] in
/-- **When all preferences are nonnegative, drawing a group $k$ with probability $w_k$ and then a
von Neumann winner of its own preference gives every group $i$ the win rate at least $w_i/2$ against
every answer; such a policy exists when there is an answer and $P_k(y, y') + P_k(y', y) = 1$ for all
$k, y, y'$.** Let $Y$ be a finite set of answers and $I$ a finite set of groups of raters, the group
$i$ with the weight $w_i$, where $w$ is a probability mass function on $I$, and with the preference
$P_i : Y \times Y \to \mathbb{R}$, $P_i(y, y')$ being read, when it lies in $[0, 1]$, as the
probability that a rater of the group prefers $y$ to $y'$. The pooled preference is
$P = \sum_i w_i P_i$. For a probability mass function $\pi$ on $Y$ (a policy), a preference $Q$ and
an answer $y$, let $Q(\pi, y) = \sum_x \pi(x)\, Q(x, y)$ be the win rate of $\pi$ against $y$ under
$Q$, a weighted mean of the numbers $Q(x, y)$, which is a probability when they lie in $[0, 1]$;
$\pi$ is a von Neumann winner of $Q$ if $\sum_{x, x'} \pi(x)\, \pi'(x')\, Q(x, x') \ge 1/2$ for
every policy $\pi'$. Assume $P_k(y, y') \ge 0$ for all groups $k$ and answers $y, y'$. Then:

1. if $\pi_k$ is a von Neumann winner of $P_k$ for every group $k$, the policy
   $\rho = \sum_k w_k \pi_k$ has $P_i(\rho, y) \ge w_i/2$ for every group $i$ and every answer $y$;
2. if $Y$ is not empty and $P_k(y, y') + P_k(y', y) = 1$ for all groups $k$ and answers $y, y'$,
   then some policy $\rho$ has $P_i(\rho, y) \ge w_i/2$ for every group $i$ and every answer $y$.

Source: derived here. The game between two policies whose payoff is the preference, with its Nash
equilibria, the von Neumann winners, is the subject of R. Munos et al., *Nash Learning from Human
Feedback*, ICML 2024 (not read; unverified). -/
theorem mixture_of_group_winners [Finite ι] (w : PMF ι) {P : ι → Y → Y → ℝ}
    (hnonneg : ∀ k y y', 0 ≤ P k y y') :
    (∀ π : ι → PMF Y, (∀ k, IsVonNeumannWinner (P k) (π k)) →
      ∀ j y, (w j).toReal / 2 ≤ preference (P j) (w.bind π) (PMF.pure y)) ∧
    (Nonempty Y → (∀ k y y', P k y y' + P k y' y = 1) →
      ∃ ρ : PMF Y, ∀ j y, (w j).toReal / 2 ≤ preference (P j) ρ (PMF.pure y)) := by
  have := Fintype.ofFinite ι
  have key : ∀ π : ι → PMF Y, (∀ k, IsVonNeumannWinner (P k) (π k)) →
      ∀ j y, (w j).toReal / 2 ≤ preference (P j) (w.bind π) (PMF.pure y) := by
    intro π hπ j y
    rw [preference_bind]
    have hj : (w j).toReal * preference (P j) (π j) (PMF.pure y) ≤
        ∑ k, (w k).toReal * preference (P j) (π k) (PMF.pure y) :=
      Finset.single_le_sum (f := fun k => (w k).toReal * preference (P j) (π k) (PMF.pure y))
        (fun k _ => mul_nonneg ENNReal.toReal_nonneg (preference_pure_nonneg (hnonneg j) _ y))
        (mem_univ j)
    have h2 : (w j).toReal * (1 / 2) ≤ (w j).toReal * preference (P j) (π j) (PMF.pure y) :=
      mul_le_mul_of_nonneg_left (hπ j (PMF.pure y)) ENNReal.toReal_nonneg
    linarith
  refine ⟨key, fun hY hsum => ?_⟩
  choose π hπ using fun k => exists_isVonNeumannWinner (hsum k)
  exact ⟨w.bind π, key π hπ⟩

/-! ### Groups with different favorite answers -/

/-- **When $P_k(y, y') + P_k(y', y) = 1$ and every group $k$ surely prefers its favorite answer
$f_k$ to every other answer and is indifferent between the other answers, the smallest win rate of a
policy $\pi$ for the group $k$ is $\pi(f_k)/2$; if the favorites are different, guarantees $c_k$ to
all the groups satisfy $\sum_k 2 c_k \le 1$, and drawing the group with the weights $w$ and then its
favorite gives the group $k$ exactly the win rate $w_k/2$ against its favorite.** Let $Y$ be a
finite set of answers and $I$ a finite set of groups of raters, the group $k$ with the preference
$P_k : Y \times Y \to \mathbb{R}$ and the favorite answer $f_k$. Assume, for all groups $k$ and
answers $y, y'$, that $P_k(y, y') + P_k(y', y) = 1$, that $P_k(f_k, y) = 1$ when $y \ne f_k$, and
that $P_k(y, y') = 1/2$ when $y$, $y'$ and $f_k$ are three different answers. For a policy $\pi$ (a
probability mass function on $Y$), a preference $Q$ and an answer $y$, let $Q(\pi, y) = \sum_x
\pi(x)\, Q(x, y)$ be the win rate of $\pi$ against $y$ under $Q$; $\pi$ is a von Neumann winner of
$Q$ if $\sum_{x, x'} \pi(x)\, \pi'(x')\, Q(x, x') \ge 1/2$ for every policy $\pi'$, and $\delta_y$
is the point mass at $y$. Then:

1. $\delta_{f_k}$ is a von Neumann winner of $P_k$ for every group $k$;
2. $P_k(\pi, f_k) = \pi(f_k)/2$ for every policy $\pi$ and every group $k$;
3. $P_k(\pi, y) \ge \pi(f_k)/2$ for every policy $\pi$, every group $k$ and every answer $y$;
4. if the favorites $f_k$ are different, every policy $\pi$ and numbers $c_k$ with
   $c_k \le P_k(\pi, y)$ for all $k$ and $y$ satisfy $\sum_k 2 c_k \le 1$;
5. if the favorites $f_k$ are different and there are $K$ groups, every policy $\pi$ and number $c$
   with $c \le P_k(\pi, y)$ for all $k$ and $y$ satisfy $2 K c \le 1$;
6. if the favorites $f_k$ are different, then for every probability mass function $w$ on the groups,
   the policy $\rho = \sum_l w_l \delta_{f_l}$ has $P_k(\rho, f_k) = w_k/2$ for every group $k$.

Source: derived here. The game between two policies whose payoff is the preference, with its Nash
equilibria, the von Neumann winners, is the subject of R. Munos et al., *Nash Learning from Human
Feedback*, ICML 2024 (not read; unverified). -/
theorem different_favorites {P : ι → Y → Y → ℝ} (f : ι → Y)
    (hsum : ∀ k y y', P k y y' + P k y' y = 1)
    (hfav : ∀ k y, y ≠ f k → P k (f k) y = 1)
    (hind : ∀ k y y', y ≠ f k → y' ≠ f k → y ≠ y' → P k y y' = 1 / 2) :
    (∀ k, IsVonNeumannWinner (P k) (PMF.pure (f k))) ∧
    (∀ (π : PMF Y) k, preference (P k) π (PMF.pure (f k)) = (π (f k)).toReal / 2) ∧
    (∀ (π : PMF Y) k y, (π (f k)).toReal / 2 ≤ preference (P k) π (PMF.pure y)) ∧
    (Function.Injective f → ∀ (π : PMF Y) (c : ι → ℝ),
      (∀ k y, c k ≤ preference (P k) π (PMF.pure y)) → ∑ k, 2 * c k ≤ 1) ∧
    (Function.Injective f → ∀ (π : PMF Y) (c : ℝ),
      (∀ k y, c ≤ preference (P k) π (PMF.pure y)) → 2 * Fintype.card ι * c ≤ 1) ∧
    (Function.Injective f → ∀ (w : PMF ι) k,
      preference (P k) (w.bind fun l => PMF.pure (f l)) (PMF.pure (f k)) =
        (w k).toReal / 2) := by
  classical
  have hself : ∀ k y, P k y y = 1 / 2 := fun k y => by linarith [hsum k y y]
  -- the preferences against the favorite
  have hto : ∀ k x, P k x (f k) = if x = f k then 1 / 2 else 0 := fun k x => by
    split_ifs with hx
    · rw [hx, hself]
    · linarith [hsum k (f k) x, hfav k x hx]
  -- a lower bound for all the preferences
  have hlow : ∀ k x y, (if x = f k then (1 : ℝ) / 2 else 0) ≤ P k x y := fun k x y => by
    split_ifs with hx
    · subst hx
      by_cases hy : y = f k
      · rw [hy, hself]
      · rw [hfav k y hy]
        norm_num
    · by_cases hy : y = f k
      · rw [hy, hto k x]
        simp [hx]
      · by_cases hxy : x = y
        · rw [hxy, hself]
          norm_num
        · rw [hind k x y hx hy hxy]
          norm_num
  have h2 : ∀ (π : PMF Y) k, preference (P k) π (PMF.pure (f k)) = (π (f k)).toReal / 2 := by
    intro π k
    rw [preference_pure_right]
    simp only [hto, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    ring
  have h3 : ∀ (π : PMF Y) k y, (π (f k)).toReal / 2 ≤ preference (P k) π (PMF.pure y) := by
    intro π k y
    rw [preference_pure_right]
    calc (π (f k)).toReal / 2 = ∑ x, (π x).toReal * (if x = f k then (1 : ℝ) / 2 else 0) := by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
          ring
      _ ≤ _ := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hlow k x y) ENNReal.toReal_nonneg
  have h4 : Function.Injective f → ∀ (π : PMF Y) (c : ι → ℝ),
      (∀ k y, c k ≤ preference (P k) π (PMF.pure y)) → ∑ k, 2 * c k ≤ 1 := by
    intro hf π c hc
    calc ∑ k, 2 * c k ≤ ∑ k, (π (f k)).toReal := Finset.sum_le_sum fun k _ => by
          have := hc k (f k)
          rw [h2] at this
          linarith
      _ = ∑ y ∈ univ.image f, (π y).toReal :=
          (Finset.sum_image (f := fun y => (π y).toReal) (s := univ) fun a _ b _ h => hf h).symm
      _ ≤ ∑ y, (π y).toReal := Finset.sum_le_univ_sum_of_nonneg fun y => ENNReal.toReal_nonneg
      _ = 1 := sum_toReal_eq_one π
  refine ⟨fun k => (isVonNeumannWinner_pure_iff (hsum k) (f k)).2 fun y hy => ?_, h2, h3, h4,
    ?_, ?_⟩
  · rw [hfav k y hy]
    norm_num
  · intro hf π c hc
    have := h4 hf π (fun _ => c) hc
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  · intro hf w k
    rw [h2, PMF.toReal_bind_apply_of_fintype]
    congr 1
    rw [Finset.sum_eq_single k (fun l _ hl => by simp [PMF.pure_apply,
      (hf.ne hl).symm]) (by simp)]
    simp [PMF.pure_apply]

/-! ### The price on the pooled preference -/

/-- **Preferences of two groups of raters on three answers.** On the answers $0, 1, 2$, the groups
$0$ and $1$ have the preferences $P_k(y, y) = 1/2$ and, for $y \ne y'$: $P_0(0, y) = 1$ and
$P_0(y, 0) = 0$ for $y \ne 0$, $P_0(1, 2) = P_0(2, 1) = 1/2$; $P_1(1, y) = 1$ and $P_1(y, 1) = 0$
for $y \ne 1$, $P_1(2, 0) = 1$ and $P_1(0, 2) = 0$.

Source: introduced here. -/
noncomputable def examplePreference (k : Fin 2) (y y' : Fin 3) : ℝ :=
  if y = y' then 1 / 2
  else if k = 0 then (if y = 0 then 1 else if y' = 0 then 0 else 1 / 2)
  else if y = 1 then 1 else if y' = 1 then 0 else if y = 2 then 1 else 0

/-- **With two groups of weights $1 - v$ and $v$ on three answers, where the first group surely
prefers the answer $0$ to the answers $1$ and $2$ and is indifferent between these, and the second
surely prefers $1$ to $0$ and to $2$, and $2$ to $0$, drawing the group and then its favorite gives
the policy $(1 - v, v, 0)$, whose pooled win rate against the answer $0$ is $1/2 - v/2 + v^2$: below
$1/2$ exactly when $0 < v < 1/2$, and $23/50$ for $v = 2/5$; for $v < 1/2$ the point mass at $0$ is
the only von Neumann winner of the pooled preference, and it gives the second group the win rate $0$
against the answer $1$.** Take the answers $0, 1, 2$ and two groups $0$ and $1$ with the weights
$w_0 = 1 - v$ and $w_1 = v$, given by a probability mass function $w$. The preferences are
$P_k(y, y) = 1/2$ and, for $y \ne y'$: $P_0(0, y) = 1$ and $P_0(y, 0) = 0$ for $y \ne 0$,
$P_0(1, 2) = P_0(2, 1) = 1/2$; $P_1(1, y) = 1$ and $P_1(y, 1) = 0$ for $y \ne 1$, $P_1(2, 0) = 1$
and $P_1(0, 2) = 0$. Let $P = w_0 P_0 + w_1 P_1$ be the pooled preference. For a policy $\pi$ (a
probability mass function on the answers), a preference $Q$ and an answer $y$, let
$Q(\pi, y) = \sum_x \pi(x)\, Q(x, y)$ be the win rate of $\pi$ against $y$ under $Q$; $\pi$ is a von
Neumann winner of $Q$ if $\sum_{x, x'} \pi(x)\, \pi'(x')\, Q(x, x') \ge 1/2$ for every policy
$\pi'$, and $\delta_y$ is the point mass at $y$. Let $\rho = w_0 \delta_0 + w_1 \delta_1$. Then:

1. $0 \le P_k(y, y')$ and $P_k(y, y') + P_k(y', y) = 1$ for all $k$, $y$ and $y'$;
2. $\delta_0$ is a von Neumann winner of $P_0$;
3. $\delta_1$ is a von Neumann winner of $P_1$;
4. $\rho(0) = 1 - v$;
5. $\rho(1) = v$;
6. $\rho(2) = 0$;
7. $P(\rho, 0) = 1/2 - v/2 + v^2$;
8. $P(\rho, 0) < 1/2$ if and only if $0 < v < 1/2$;
9. if $v = 2/5$, then $P(\rho, 0) = 23/50$;
10. if $v < 1/2$, a policy is a von Neumann winner of $P$ if and only if it is $\delta_0$, and
   $P_1(\delta_0, 1) = 0$.

Source: derived here. The game between two policies whose payoff is the preference, with its Nash
equilibria, the von Neumann winners, is the subject of R. Munos et al., *Nash Learning from Human
Feedback*, ICML 2024 (not read; unverified). -/
theorem mixture_can_lose_pooled (w : PMF (Fin 2)) :
    (∀ k y y', 0 ≤ examplePreference k y y' ∧
      examplePreference k y y' + examplePreference k y' y = 1) ∧
    IsVonNeumannWinner (examplePreference 0) (PMF.pure 0) ∧
    IsVonNeumannWinner (examplePreference 1) (PMF.pure 1) ∧
    ((w.bind fun k => PMF.pure k.castSucc) 0).toReal = 1 - (w 1).toReal ∧
    ((w.bind fun k => PMF.pure k.castSucc) 1).toReal = (w 1).toReal ∧
    ((w.bind fun k => PMF.pure k.castSucc) 2).toReal = 0 ∧
    preference (pooledPreference w examplePreference) (w.bind fun k => PMF.pure k.castSucc)
      (PMF.pure 0) = 1 / 2 - (w 1).toReal / 2 + (w 1).toReal ^ 2 ∧
    (preference (pooledPreference w examplePreference) (w.bind fun k => PMF.pure k.castSucc)
      (PMF.pure 0) < 1 / 2 ↔ 0 < (w 1).toReal ∧ (w 1).toReal < 1 / 2) ∧
    ((w 1).toReal = 2 / 5 → preference (pooledPreference w examplePreference)
      (w.bind fun k => PMF.pure k.castSucc) (PMF.pure 0) = 23 / 50) ∧
    ((w 1).toReal < 1 / 2 →
      (∀ π, IsVonNeumannWinner (pooledPreference w examplePreference) π ↔ π = PMF.pure 0) ∧
      preference (examplePreference 1) (PMF.pure 0) (PMF.pure 1) = 0) := by
  classical
  have hw : (w 0).toReal = 1 - (w 1).toReal := by
    have := sum_toReal_eq_one w
    rw [Fin.sum_univ_two] at this
    linarith
  have hv0 : 0 ≤ (w 1).toReal := ENNReal.toReal_nonneg
  have hvalid : ∀ k y y', 0 ≤ examplePreference k y y' ∧
      examplePreference k y y' + examplePreference k y' y = 1 := by
    intro k y y'
    fin_cases k <;> fin_cases y <;> fin_cases y' <;> norm_num [examplePreference]
  have hρ0 : ((w.bind fun k => PMF.pure k.castSucc) 0).toReal = 1 - (w 1).toReal := by
    rw [PMF.toReal_bind_apply_of_fintype, Fin.sum_univ_two, ← hw]
    simp [PMF.pure_apply]
  have hρ1 : ((w.bind fun k => PMF.pure k.castSucc) 1).toReal = (w 1).toReal := by
    rw [PMF.toReal_bind_apply_of_fintype, Fin.sum_univ_two]
    simp [PMF.pure_apply]
  have hρ2 : ((w.bind fun k => PMF.pure k.castSucc) 2).toReal = 0 := by
    rw [PMF.toReal_bind_apply_of_fintype, Fin.sum_univ_two]
    simp [PMF.pure_apply]
  have hpool : ∀ y y', pooledPreference w examplePreference y y' =
      (1 - (w 1).toReal) * examplePreference 0 y y' + (w 1).toReal * examplePreference 1 y y' :=
    fun y y' => by rw [pooledPreference, Fin.sum_univ_two, hw]
  have hval : preference (pooledPreference w examplePreference)
      (w.bind fun k => PMF.pure k.castSucc) (PMF.pure 0) =
        1 / 2 - (w 1).toReal / 2 + (w 1).toReal ^ 2 := by
    rw [preference_pure_right, Fin.sum_univ_three, hρ0, hρ1, hρ2, hpool, hpool, hpool]
    norm_num [examplePreference]
    ring
  refine ⟨hvalid, ?_, ?_, hρ0, hρ1, hρ2, hval, ?_, fun h => by rw [hval, h]; norm_num, fun h => ?_⟩
  · refine (isVonNeumannWinner_pure_iff (fun y y' => (hvalid 0 y y').2) 0).2 fun y hy => ?_
    fin_cases y <;> simp_all [examplePreference] <;> norm_num
  · refine (isVonNeumannWinner_pure_iff (fun y y' => (hvalid 1 y y').2) 1).2 fun y hy => ?_
    fin_cases y <;> simp_all [examplePreference] <;> norm_num
  · rw [hval]
    constructor
    · intro h
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      nlinarith
  · refine ⟨fun π => isVonNeumannWinner_iff_eq_pure
      (pooled_add_swap w fun k y y' => (hvalid k y y').2) fun y hy => ?_, ?_⟩
    · rw [hpool]
      fin_cases y <;> simp_all [examplePreference] <;> linarith
    · rw [preference_pure_pure]
      norm_num [examplePreference]

end Cslib.MachineLearning.PreferenceGame.EveryGroupOfRaters
