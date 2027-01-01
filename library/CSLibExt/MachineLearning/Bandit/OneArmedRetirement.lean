/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Retiring once is retiring for good in the one-armed bandit

A known arm pays $\lambda$ in every round, and an unknown arm is judged by a belief updated after
each of its outcomes. With a fixed number of rounds, can an optimal rule play the known arm and
later return to the unknown one? For a Bernoulli unknown arm with a uniform prior, $\lambda = 3/10$
and three rounds, the optimal value is $91/60$, while trying the unknown arm until its first failure
is worth $43/30$: after a first failure, with two rounds left, trying the unknown arm again is worth
$7/10$, more than $2 \lambda = 6/10$ for retiring. Trying the unknown arm again after a failure thus
attains the optimal value there; yet an optimal rule never needs to leave the known arm once it
plays it. The beliefs form any set; the unknown arm has a mean reward $\rho(\beta)$, weights
$q(\beta, y)$ on a finite set of outcomes $y$ and updated beliefs $u(\beta, y)$.

* `UnknownArm`, `Rule`, `Rule.retire`, `Rule.NeverReturns`, `value`, `optimalValue`: the unknown arm
  on beliefs; the rules for $k$ rounds as decision trees; the rule that plays the known arm in every
  round; the rules that play the known arm in every later round once they play it; the value
  $W_r(\beta)$ of a rule $r$; and the backward recursion $V_0 = 0$,
  $V_{k+1}(\beta) = \max(\lambda + V_k(\beta), Q_{k+1}(\beta))$ with
  $Q_{k+1}(\beta) = \rho(\beta) + \sum_y q(\beta, y) V_k(u(\beta, y))$.
* `isGreatest_value`: when the weights are nonnegative, $V_k(\beta)$ is the largest value of a rule
  for $k$ rounds at the belief $\beta$, attained by a rule.
* `optimalValue_eq_max`: when the weights are nonnegative and sum to $1$, for every $k \ge 0$: the
  known arm in each of $k + 1$ rounds is worth $(k + 1) \lambda$;
  $V_{k+1}(\beta) = \max((k + 1) \lambda, Q_{k+1}(\beta))$; if the known arm is strictly better now,
  $Q_{k+1}(\beta) < \lambda + V_k(\beta)$, then $V_{k+1}(\beta) = (k + 1) \lambda$ and
  $V_k(\beta) = k \lambda$; and a rule for $k + 1$ rounds that never returns to the unknown arm
  attains $V_{k+1}(\beta)$.
* `uniform_prior_example`: for a Bernoulli unknown arm with a uniform prior and $\lambda = 3/10$,
  the optimal value over three rounds is $91/60$, the rule that tries the unknown arm until its
  first failure is worth $43/30$, and after a first failure, with two rounds left,
  $Q_2 = V_2 = 7/10$.

**Reading.** When the weights are nonnegative and sum to $1$, one more round is worth at least
$\lambda$, so $Q_{j+1}(\beta) \ge \lambda + Q_j(\beta)$: having retired with $j$ rounds left, the
belief does not move, and one round less makes the unknown arm less attractive. So, with $j$ rounds
left, the optimal value is the larger of $j \lambda$, the value of the known arm in every round, and
$Q_j(\beta)$, the value of trying the unknown arm now. Nothing is stated about discounted rewards or
an unbounded number of rounds.

## References

* R. N. Bradt, S. M. Johnson and S. Karlin, *On sequential designs for maximizing the sum of $n$
  observations*, Annals of Mathematical Statistics 27 (1956).
* R. Bellman, *Dynamic Programming*, Princeton University Press (1957).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.OneArmed

open Finset

/-- **Unknown arm on beliefs.** Let $B$ be a set of beliefs and $Y$ a set of outcomes. An unknown
arm on beliefs is given by a real number $\rho(\beta)$ for each belief $\beta$, a real weight
$q(\beta, y)$ and a belief $u(\beta, y)$ for each belief $\beta$ and outcome $y$. When the weights
$q(\beta, \cdot)$ are nonnegative and sum to $1$, $\rho(\beta)$ stands for the mean reward of the
arm under the belief $\beta$, $q(\beta, y)$ for the predictive probability that its next outcome is
$y$, and $u(\beta, y)$ for the belief after that outcome.

Source: the unknown arm judged by a prior of R. N. Bradt, S. M. Johnson and S. Karlin, *On
sequential designs for maximizing the sum of $n$ observations*, Annals of Mathematical Statistics 27
(1956), in substance; written here on beliefs. -/
structure UnknownArm (B Y : Type*) where
  /-- The real number $\rho(\beta)$ of a belief $\beta$, the mean reward under that belief. -/
  mean : B → ℝ
  /-- The weight $q(\beta, y)$ of the outcome $y$ under the belief $\beta$. -/
  prob : B → Y → ℝ
  /-- The belief $u(\beta, y)$ after the outcome $y$ from the belief $\beta$. -/
  update : B → Y → B

/-- **Rule for $k$ rounds, as a decision tree.** For a set $Y$ of outcomes, a rule for $0$ rounds
stops, and a rule for $k + 1$ rounds either plays the known arm and continues with a rule for $k$
rounds, or plays the unknown arm and continues, for each outcome $y$ of that play, with a rule for
$k$ rounds.

Source: introduced here as notation. -/
inductive Rule (Y : Type*) : ℕ → Type _
  | stop : Rule Y 0
  | known {k : ℕ} : Rule Y k → Rule Y (k + 1)
  | unknown {k : ℕ} : (Y → Rule Y k) → Rule Y (k + 1)

namespace Rule

variable {Y : Type*}

/-- **The rule that plays the known arm in every round.** For $k$ rounds, the rule that plays the
known arm in each of the $k$ rounds; for $k = 0$ it stops.

Source: introduced here as notation. -/
def retire : (k : ℕ) → Rule Y k
  | 0 => .stop
  | k + 1 => .known (retire k)

/-- **Rules that never return to the unknown arm.** A rule for $k$ rounds never returns when,
wherever it plays the known arm, it plays the known arm in every later round. The rule for $0$
rounds never returns, and a rule that plays the unknown arm never returns when each of its
continuations never returns.

Source: introduced here as notation. -/
def NeverReturns : {k : ℕ} → Rule Y k → Prop
  | _, .stop => True
  | k + 1, .known r => r = retire k
  | _, .unknown f => ∀ y, NeverReturns (f y)

end Rule

variable {B Y : Type*} [Fintype Y]

/-- **Value of a rule.** Let $B$ be a set of beliefs, $Y$ a finite set of outcomes, let an unknown
arm have a real number $\rho(\beta)$, real weights $q(\beta, y)$ and a belief $u(\beta, y)$ for each
belief $\beta$ and outcome $y$, and let the known arm pay a real number $\lambda$. The value
$W_r(\beta)$ of a rule $r$ at a belief $\beta$ is defined on the tree: $0$ for the rule that stops;
$\lambda + W_{r'}(\beta)$ for a rule that plays the known arm and continues with $r'$, the belief
being unchanged; and $\rho(\beta) + \sum_y q(\beta, y) W_{r_y}(u(\beta, y))$ for a rule that plays
the unknown arm and continues with $r_y$ after the outcome $y$. When the weights are nonnegative and
sum to $1$, it stands for the expected total reward of the rule.

Source: the expected total reward of a sequential design of R. N. Bradt, S. M. Johnson and S.
Karlin, *On sequential designs for maximizing the sum of $n$ observations*, Annals of Mathematical
Statistics 27 (1956), in substance; written here for rules as decision trees on beliefs. -/
noncomputable def value (M : UnknownArm B Y) (c : ℝ) : {k : ℕ} → Rule Y k → B → ℝ
  | _, .stop, _ => 0
  | _, .known r, β => c + value M c r β
  | _, .unknown f, β => M.mean β + ∑ y, M.prob β y * value M c (f y) (M.update β y)

/-- **Backward recursion of the one-armed bandit.** Let $B$ be a set of beliefs, $Y$ a finite set of
outcomes, let an unknown arm have a real number $\rho(\beta)$, real weights $q(\beta, y)$ and a
belief $u(\beta, y)$ for each belief $\beta$ and outcome $y$, and let the known arm pay a real
number $\lambda$. Then $V_0(\beta) = 0$ and
$V_{k+1}(\beta) = \max(\lambda + V_k(\beta), Q_{k+1}(\beta))$, where
$Q_{k+1}(\beta) = \rho(\beta) + \sum_y q(\beta, y) V_k(u(\beta, y))$.

Source: the backward recursion of dynamic programming of R. Bellman, *Dynamic Programming*,
Princeton University Press (1957), in substance; written here for the one-armed bandit on beliefs.
-/
noncomputable def optimalValue (M : UnknownArm B Y) (c : ℝ) : ℕ → B → ℝ
  | 0, _ => 0
  | k + 1, β => max (c + optimalValue M c k β)
      (M.mean β + ∑ y, M.prob β y * optimalValue M c k (M.update β y))

section Proofs

variable (M : UnknownArm B Y) (c : ℝ)

-- the rule that plays the known arm in every round is worth `k c`
private lemma value_retire (k : ℕ) (β : B) :
    value M c (Rule.retire k : Rule Y k) β = k * c := by
  induction k with
  | zero => simp [Rule.retire, value]
  | succ k ih =>
    simp only [Rule.retire, value, ih, Nat.cast_succ]
    ring

-- one more round is worth at least `c`
private lemma le_optimalValue_succ (k : ℕ) (β : B) :
    c + optimalValue M c k β ≤ optimalValue M c (k + 1) β :=
  le_max_left _ _

variable {M}

-- with one round more, trying the unknown arm now gains at least `c`
private lemma tryValue_succ_ge (hq : ∀ β y, 0 ≤ M.prob β y) (hq1 : ∀ β, ∑ y, M.prob β y = 1)
    (k : ℕ) (β : B) :
    c + (M.mean β + ∑ y, M.prob β y * optimalValue M c k (M.update β y)) ≤
      M.mean β + ∑ y, M.prob β y * optimalValue M c (k + 1) (M.update β y) := by
  have h : ∑ y, M.prob β y * (c + optimalValue M c k (M.update β y)) ≤
      ∑ y, M.prob β y * optimalValue M c (k + 1) (M.update β y) :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le_optimalValue_succ M c k _) (hq β y)
  simp only [mul_add, sum_add_distrib, ← sum_mul, hq1, one_mul] at h
  linarith

-- the optimal value is the larger of retiring for good and trying the unknown arm now
private lemma optimalValue_succ_eq (hq : ∀ β y, 0 ≤ M.prob β y)
    (hq1 : ∀ β, ∑ y, M.prob β y = 1) (k : ℕ) (β : B) :
    optimalValue M c (k + 1) β =
      max ((k + 1) * c) (M.mean β + ∑ y, M.prob β y * optimalValue M c k (M.update β y)) := by
  induction k with
  | zero => simp [optimalValue]
  | succ k ih =>
    have h := tryValue_succ_ge c hq hq1 k β
    rw [optimalValue, ih]
    push_cast
    rw [← max_add_add_left, add_comm c ((k + 1) * c)]
    rw [show (k + 1) * c + c = (k + 1 + 1) * c by ring, max_assoc,
      max_eq_right (le_trans (by linarith) h)]

end Proofs

/-- **When the weights are nonnegative, the backward recursion gives the largest value of a rule for
$k$ rounds, and a rule attains it.** The first play of a rule is either the known arm, which leaves
the belief unchanged, or the unknown arm, after which the rule continues separately after each
outcome; the best first play followed by the best continuations is therefore best. Let $B$ be a set
of beliefs, $Y$ a finite set of outcomes, and let an unknown arm have a real number $\rho(\beta)$,
real weights $q(\beta, y)$ and a belief $u(\beta, y)$ for each belief $\beta$ and outcome $y$; let
the known arm pay a real number $\lambda$ in each round. Let $W_r(\beta)$ be the value of a rule $r$
at the belief $\beta$, let $V_0 = 0$ and
$V_{k+1}(\beta) = \max(\lambda + V_k(\beta), Q_{k+1}(\beta))$ with
$Q_{k+1}(\beta) = \rho(\beta) + \sum_y q(\beta, y) V_k(u(\beta, y))$. Assume $q(\beta, y) \ge 0$ for
every belief $\beta$ and outcome $y$. Then, for every $k$ and every belief $\beta$, $V_k(\beta)$ is
the largest of the values $W_r(\beta)$ over the rules $r$ for $k$ rounds.

Source: in substance, the backward recursion for finite-horizon sequential decisions is in R.
Bellman, *Dynamic Programming*, Princeton University Press (1957); written here for rules as
decision trees on beliefs, and the proof is derived here. -/
theorem isGreatest_value (M : UnknownArm B Y) (hq : ∀ β y, 0 ≤ M.prob β y) (c : ℝ) (k : ℕ)
    (β : B) :
    IsGreatest (Set.range fun r : Rule Y k => value M c r β) (optimalValue M c k β) := by
  induction k generalizing β with
  | zero =>
    refine ⟨⟨Rule.stop, rfl⟩, ?_⟩
    rintro _ ⟨r, rfl⟩
    cases r
    exact le_rfl
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · choose r hr using fun β' => (ih β').1
      by_cases h : M.mean β + ∑ y, M.prob β y * optimalValue M c k (M.update β y) ≤
          c + optimalValue M c k β
      · refine ⟨.known (r β), ?_⟩
        simp only [value, hr, optimalValue, max_eq_left h]
      · refine ⟨.unknown fun y => r (M.update β y), ?_⟩
        simp only [value, hr, optimalValue, max_eq_right (not_le.1 h).le]
    · rintro _ ⟨r, rfl⟩
      cases r with
      | known r' =>
        have h1 := (ih β).2 ⟨r', rfl⟩
        have h2 := le_max_left (c + optimalValue M c k β)
          (M.mean β + ∑ y, M.prob β y * optimalValue M c k (M.update β y))
        simp only [value, optimalValue] at h1 h2 ⊢
        linarith
      | unknown f =>
        have h1 : ∑ y, M.prob β y * value M c (f y) (M.update β y) ≤
            ∑ y, M.prob β y * optimalValue M c k (M.update β y) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ((ih _).2 ⟨f y, rfl⟩) (hq β y)
        have h2 := le_max_right (c + optimalValue M c k β)
          (M.mean β + ∑ y, M.prob β y * optimalValue M c k (M.update β y))
        simp only [value, optimalValue] at h2 ⊢
        linarith


/-- **When the weights are nonnegative and sum to $1$, retiring once is retiring for good: for every
$k \ge 0$, $V_{k+1}(\beta) = \max((k + 1) \lambda, Q_{k+1}(\beta))$; if the known arm is strictly
better now, the known arm in every round is optimal; and a rule for $k + 1$ rounds that never
returns to the unknown arm attains $V_{k+1}(\beta)$.** One more round is worth at least $\lambda$,
$V_{j+1} \ge \lambda + V_j$, so $Q_{j+1}(\beta) \ge \lambda + Q_j(\beta)$: having retired with $j$
rounds left, the belief does not move, and one round less makes the unknown arm less attractive. Let
$B$ be a set of beliefs, $Y$ a finite set of outcomes, and let an unknown arm have a real number
$\rho(\beta)$, real weights $q(\beta, y)$ and a belief $u(\beta, y)$ for each belief $\beta$ and
outcome $y$; let the known arm pay a real number $\lambda$ in each round. Let $W_r(\beta)$ be the
value of a rule $r$ at the belief $\beta$, let $V_0 = 0$ and
$V_{k+1}(\beta) = \max(\lambda + V_k(\beta), Q_{k+1}(\beta))$ with
$Q_{k+1}(\beta) = \rho(\beta) + \sum_y q(\beta, y) V_k(u(\beta, y))$. Assume $q(\beta, y) \ge 0$ for
every belief $\beta$ and outcome $y$, and $\sum_y q(\beta, y) = 1$ for every belief $\beta$. Then,
for every $k \ge 0$ and every belief $\beta$:

1. the rule that plays the known arm in each of the $k + 1$ rounds has value $(k + 1) \lambda$;
2. $V_{k+1}(\beta) = \max((k + 1) \lambda, Q_{k+1}(\beta))$;
3. if $Q_{k+1}(\beta) < \lambda + V_k(\beta)$, then $V_{k+1}(\beta) = (k + 1) \lambda$ and
   $V_k(\beta) = k \lambda$;
4. some rule $r$ for $k + 1$ rounds that never returns to the unknown arm has
   $W_r(\beta) = V_{k+1}(\beta)$.

Source: in substance, that in the one-armed bandit an optimal rule never returns to the unknown arm
once it plays the known one is in R. N. Bradt, S. M. Johnson and S. Karlin, *On sequential designs
for maximizing the sum of $n$ observations*, Annals of Mathematical Statistics 27 (1956); written
here on beliefs, and the proof is derived here. -/
theorem optimalValue_eq_max (M : UnknownArm B Y) (hq : ∀ β y, 0 ≤ M.prob β y)
    (hq1 : ∀ β, ∑ y, M.prob β y = 1) (c : ℝ) (k : ℕ) (β : B) :
    value M c (Rule.retire (k + 1) : Rule Y (k + 1)) β = (k + 1) * c ∧
    optimalValue M c (k + 1) β =
      max ((k + 1) * c) (M.mean β + ∑ y, M.prob β y * optimalValue M c k (M.update β y)) ∧
    (M.mean β + ∑ y, M.prob β y * optimalValue M c k (M.update β y) <
        c + optimalValue M c k β →
      optimalValue M c (k + 1) β = (k + 1) * c ∧ optimalValue M c k β = k * c) ∧
    ∃ r : Rule Y (k + 1), r.NeverReturns ∧ value M c r β = optimalValue M c (k + 1) β := by
  have h1 := optimalValue_succ_eq c hq hq1 k β
  refine ⟨by rw [value_retire]; push_cast; ring, h1, fun h => ?_, ?_⟩
  · -- before the last round the known arm was optimal for good
    have hk : optimalValue M c k β = k * c := by
      cases k with
      | zero => simp [optimalValue]
      | succ j =>
        rw [optimalValue_succ_eq c hq hq1 j β] at h ⊢
        have hs := tryValue_succ_ge c hq hq1 j β
        rcases le_total (M.mean β + ∑ y, M.prob β y * optimalValue M c j (M.update β y))
          ((j + 1) * c) with hle | hle
        · rw [max_eq_left hle]
          push_cast
          ring
        · rw [max_eq_right hle] at h
          linarith
    refine ⟨?_, hk⟩
    rw [h1, max_eq_left]
    rw [hk] at h
    linarith
  · -- a rule that never returns attains the optimal value
    have key : ∀ (j : ℕ) (β' : B), ∃ r : Rule Y j, r.NeverReturns ∧
        value M c r β' = optimalValue M c j β' := by
      intro j
      induction j with
      | zero => exact fun β' => ⟨.stop, trivial, rfl⟩
      | succ j ih =>
        intro β'
        choose r hr using ih
        rw [optimalValue_succ_eq c hq hq1 j β']
        by_cases hle : M.mean β' + ∑ y, M.prob β' y * optimalValue M c j (M.update β' y) ≤
            (j + 1) * c
        · refine ⟨Rule.retire (j + 1), rfl, ?_⟩
          rw [value_retire, max_eq_left hle]
          push_cast
          ring
        · refine ⟨.unknown fun y => r (M.update β' y), fun y => (hr _).1, ?_⟩
          simp only [value, (hr _).2]
          rw [max_eq_right (not_le.1 hle).le]
    exact key (k + 1) β


/-- **For a Bernoulli unknown arm with a uniform prior and a known arm that pays $3/10$, the optimal
value over three rounds is $91/60$, the rule that tries the unknown arm until its first failure is
worth $43/30$, and after a first failure, with two rounds left, trying the unknown arm again is
worth $7/10$, the optimal value there.** After one failure the uniform prior predicts a success with
probability $1/3$, and a success would raise it to $1/2$: a second trial is worth more than retiring
for the last two rounds, $2 \cdot 3/10$. Let the beliefs be the pairs $(s, f)$ of numbers of
successes and failures, the outcomes success and failure, $\rho(s, f)$ and the weight of a success
both $(s + 1)/(s + f + 2)$, the weight of a failure $(f + 1)/(s + f + 2)$, and the updated beliefs
$(s + 1, f)$ after a success and $(s, f + 1)$ after a failure: the predictive law of a Bernoulli arm
under a uniform prior on its success probability. Let $\lambda = 3/10$. Then:

1. $V_3(0, 0) = 91/60$;
2. the rule that plays the unknown arm until its first failure, and the known arm in the later
   rounds, has value $43/30$ at $(0, 0)$;
3. $Q_2(0, 1) = 7/10$;
4. $V_2(0, 1) = 7/10$.

Source: derived here. -/
theorem uniform_prior_example :
    let M : UnknownArm (ℕ × ℕ) Bool :=
      ⟨fun β => (β.1 + 1) / (β.1 + β.2 + 2),
        fun β y => if y then (β.1 + 1) / (β.1 + β.2 + 2) else (β.2 + 1) / (β.1 + β.2 + 2),
        fun β y => if y then (β.1 + 1, β.2) else (β.1, β.2 + 1)⟩
    let tryUntilFailure : Rule Bool 3 :=
      .unknown fun y => if y then .unknown (fun y' => if y' then .unknown (fun _ => .stop)
        else .known .stop) else .known (.known .stop)
    optimalValue M (3 / 10) 3 (0, 0) = 91 / 60 ∧
    value M (3 / 10) tryUntilFailure (0, 0) = 43 / 30 ∧
    M.mean (0, 1) + ∑ y, M.prob (0, 1) y * optimalValue M (3 / 10) 1 (M.update (0, 1) y) =
      7 / 10 ∧
    optimalValue M (3 / 10) 2 (0, 1) = 7 / 10 := by
  intro M tryUntilFailure
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [optimalValue, M, Fintype.sum_bool, max_def]
  · norm_num [value, tryUntilFailure, M, Fintype.sum_bool]
  · norm_num [optimalValue, M, Fintype.sum_bool, max_def]
  · norm_num [optimalValue, M, Fintype.sum_bool, max_def]


end Cslib.MachineLearning.Bandit.OneArmed
