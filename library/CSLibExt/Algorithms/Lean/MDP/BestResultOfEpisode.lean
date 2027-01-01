/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary
import MathlibExt.Probability.FiniteProbability

/-!
# When only the best result of an episode counts

A program that searches for a proof, a molecule or a good configuration is judged by the best
result of its episode, not by the sum of its rewards. This module gives the dynamic program for
that criterion and compares it with the sum. The process is a finite Markov decision process with
transition probabilities `P(s, a, s')`, at least one action and real rewards `r(s, a, s')`; the
policies may depend on the whole history and be randomized. An episode has `n` steps, `m` is a
result already in hand before it, and the value of a policy is the expected largest of `m` and of
the `n` rewards (`expectedBest`).

* `expectedBest_le_bestValue`: the largest value is `V_n(s, m)` (`bestValue`), where
  `V_0(s, m) = m` and `V_{n+1}(s, m) = max_a ∑ s', P(s, a, s') V_n(s', max m (r s a s'))`, and a
  policy that looks only at the steps left, the state and the best result so far attains it
  (`ofRule`). The best result so far is part of the state of the dynamic program.
* `bestValue_mono`: with a better result in hand the value is at least as large, the gain over
  the result in hand at most as large, the value is never below the result in hand, and one more
  step never lowers it.
* `expectedBest_le_expectedSum`: for nonnegative rewards and nothing in hand (`m = 0`), the
  expected sum of the rewards lies between the expected best result and `n` times it, so that a
  policy of largest expected sum earns at least `V_n(s, 0) / n` when `n ≥ 1`.
* `expectedBest_trapProblem`: the factor `n` cannot be improved. For `n ≥ 2` and `0 < ε < 1`, in
  a process where the first action chooses between `1` at every step and `n - ε` once, every
  policy of largest expected sum has the expected best result `1`, against `V_n = n - ε`.
* `bestValue_riskProblem`: the best last action depends on the best result so far. With a sure
  reward `1/2` and a reward `1` of probability `1/4`, it is the sure one with nothing in hand and
  the risky one with `1/2` in hand. Over two steps the largest value is `5/8`; it is attained by
  the sure reward and then the risky one, and also by the risky reward and then the sure one, so
  the best plan is not unique, while each action played twice gives `1/2` and `7/16`.
* `bestValue_hiddenProblem`: a rule may need the best result so far. In an episode of three
  steps that starts with a reward `1/2` or `0`, of probability `1/2` each, and ends in the same
  state with the choice between a sure `1/2` and a reward `1` of probability `1/4`, the largest
  value is `9/16`, while every rule that reads only the time and the state, deterministic or
  randomized, earns at most `1/2`.

Not treated: discounting, unknown models and learning.

## Proof outline

* For `t ≤ n`, let `W_t` be the value `V_{n - t}` at the state and the best result so far after
  `t` steps. One more step of any policy averages the action values `Q`, so the mean of `W_t`
  can only go down with `t`, and it stays the same for a policy that takes a maximizing action.
  Its mean at `t = 0` is `V_n(s, m)` and at `t = n` the expected best result.
* The properties of `V_n` follow by induction on `n` from those of `max`.
* With nothing in hand and nonnegative rewards, the best result lies between `0` and the sum,
  which is at most `n` times the best result, on every history. A greedy policy for the best
  result has a sum at most that of a policy of largest sum.
* In the trap, every history of positive mass either gives the sum `n` and the best result `1`
  or the sum `n - ε` and the best result `n - ε`, so the expected best result is fixed by the
  expected sum.

## References

* K. H. Quah and C. Quek, *Maximum Reward Reinforcement Learning: A Non-cumulative Reward
  Criterion*, Expert Systems with Applications 31, 2006 (not read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.BestResult

open HistoryPolicy
open MathlibExt.Probability.FiniteProbability (sum_toReal_eq_one)

universe u

variable {S A : Type u}

-- The best result after a history: the larger of `m` and of the rewards `r s a s'` of its
-- transitions.
@[nolint docBlame]
def bestSoFar (r : S → A → S → ℝ) (m : ℝ) : (t : ℕ) → History S A t → ℝ
  | 0, _ => m
  | t + 1, h => max (bestSoFar r m t h.1) (r (History.last t h.1) h.2.1 h.2.2)

-- The sum of the rewards `r s a s'` of the transitions of a history.
@[nolint docBlame]
def rewardSum (r : S → A → S → ℝ) : (t : ℕ) → History S A t → ℝ
  | 0, _ => 0
  | t + 1, h => rewardSum r t h.1 + r (History.last t h.1) h.2.1 h.2.2

-- The policy that plays `σ k s m'` with `k` steps left in the state `s` after the best result
-- `m'`, for an episode of `n` steps started with the best result `m`.
@[nolint docBlame]
noncomputable def ofRule (r : S → A → S → ℝ) (σ : ℕ → S → ℝ → A) (n : ℕ) (m : ℝ) :
    HistoryPolicy (fun _ : S => (Set.univ : Set A)) where
  actionLaw t h := PMF.pure (σ (n - t) (History.last t h) (bestSoFar r m t h))
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

variable [Fintype S] [Fintype A]

-- The dynamic program: `V_0(s, m) = m` and
-- `V_{n+1}(s, m) = max_a ∑ s', P(s, a, s') V_n(s', max m (r s a s'))`.
@[nolint docBlame]
noncomputable def bestValue [Nonempty A] (M : MDP S A ℝ) (r : S → A → S → ℝ) :
    ℕ → S → ℝ → ℝ
  | 0 => fun _ m => m
  | n + 1 => fun s m => Finset.univ.sup' Finset.univ_nonempty fun a =>
      ∑ s', M.prob s a s' * bestValue M r n s' (max m (r s a s'))

-- The value of the action `a` in the state `s` after the best result `m`, with `n + 1` steps
-- left.
@[nolint docBlame]
noncomputable def bestQ [Nonempty A] (M : MDP S A ℝ) (r : S → A → S → ℝ) (n : ℕ) (s : S)
    (m : ℝ) (a : A) : ℝ :=
  ∑ s', M.prob s a s' * bestValue M r n s' (max m (r s a s'))

variable [DecidableEq S] {available : S → Set A} (M : MDP S A ℝ) (hM : M.Stochastic)
  (r : S → A → S → ℝ)

-- The expected best result of a policy over an episode of `n` steps from `s₀`, started with
-- the best result `m`.
@[nolint docBlame]
noncomputable def expectedBest (π : HistoryPolicy available) (s₀ : S) (n : ℕ) (m : ℝ) : ℝ :=
  ∑ h : History S A n, (law M hM π s₀ n h).toReal * bestSoFar r m n h

-- The expected sum of the rewards of a policy over an episode of `n` steps from `s₀`.
@[nolint docBlame]
noncomputable def expectedSum (π : HistoryPolicy available) (s₀ : S) (n : ℕ) : ℝ :=
  ∑ h : History S A n, (law M hM π s₀ n h).toReal * rewardSum r n h

/-! ### The dynamic program -/

-- A sum against a point mass.
omit [Fintype S] [DecidableEq S] in
private theorem sum_pure_mul (b : A) (G : A → ℝ) :
    ∑ a, ((PMF.pure b) a).toReal * G a = G b := by
  classical
  rw [Finset.sum_eq_single b (fun a _ hab => by rw [PMF.pure_apply_of_ne _ _ hab,
    ENNReal.toReal_zero, zero_mul]) (fun h => (h (Finset.mem_univ b)).elim),
    PMF.pure_apply_self, ENNReal.toReal_one, one_mul]

-- At time `0` the law is the point mass at the initial state.
private theorem law_zero_toReal (π : HistoryPolicy available) (s₀ : S) (h : History S A 0) :
    (law M hM π s₀ 0 h).toReal = if h = s₀ then 1 else 0 := by
  rw [law_toReal_apply]
  simp only [weight, factors, History.origin, List.prod_nil, mul_one]
  split_ifs <;> simp_all

-- At time `0` the mean of `f` is its value at the initial state.
private theorem sum_law_zero (π : HistoryPolicy available) (s₀ : S) (f : History S A 0 → ℝ) :
    ∑ h : History S A 0, (law M hM π s₀ 0 h).toReal * f h = f s₀ := by
  have h0 := law_zero_toReal M hM π s₀
  simp only [h0]
  change ∑ h : S, (if h = s₀ then (1 : ℝ) else 0) * f h = f s₀
  simp

-- One more step of a history, for any policy.
private theorem sum_law_succ (π : HistoryPolicy available) (s₀ : S) (t : ℕ)
    (F : History S A (t + 1) → ℝ) :
    ∑ h : History S A (t + 1), (law M hM π s₀ (t + 1) h).toReal * F h =
      ∑ x : History S A t, (law M hM π s₀ t x).toReal *
        ∑ a, (π.actionLaw t x a).toReal * ∑ s, M.prob (History.last t x) a s * F (x, a, s) :=
  sum_law_succ_mul M hM π s₀ t (fun x a s => F (x, a, s))

-- The mean, after `t` steps, of the value with `j` steps left at the last state and the best
-- result so far.
private noncomputable def stageMean [Nonempty A] (π : HistoryPolicy available) (s₀ : S)
    (m : ℝ) (t j : ℕ) : ℝ :=
  ∑ h : History S A t, (law M hM π s₀ t h).toReal *
    bestValue M r j (History.last t h) (bestSoFar r m t h)

omit [DecidableEq S] in
-- The right side of the dynamic program is the largest action value.
private theorem bestValue_succ [Nonempty A] (n : ℕ) (s : S) (m : ℝ) :
    bestValue M r (n + 1) s m = Finset.univ.sup' Finset.univ_nonempty (bestQ M r n s m) := rfl

-- One step forward: the mean of the value can only go down, and it stays the same when the
-- action is a maximizer of the action value.
private theorem stageMean_succ_le [Nonempty A] (π : HistoryPolicy available) (s₀ : S) (m : ℝ)
    (t j : ℕ) : stageMean M hM r π s₀ m (t + 1) j ≤ stageMean M hM r π s₀ m t (j + 1) := by
  rw [stageMean, sum_law_succ, stageMean]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [bestValue_succ]
  calc ∑ a, (π.actionLaw t x a).toReal * ∑ s, M.prob (History.last t x) a s *
        bestValue M r j (History.last (t + 1) (x, a, s)) (bestSoFar r m (t + 1) (x, a, s))
      = ∑ a, (π.actionLaw t x a).toReal *
          bestQ M r j (History.last t x) (bestSoFar r m t x) a := rfl
    _ ≤ ∑ a, (π.actionLaw t x a).toReal * Finset.univ.sup' Finset.univ_nonempty
          (bestQ M r j (History.last t x) (bestSoFar r m t x)) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (Finset.le_sup' (bestQ M r j _ _) (Finset.mem_univ a)) ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul]

-- The value of the rule `σ`, which plays `σ k s m` with `k` steps left in the state `s` after
-- the best result `m`.
private noncomputable def ruleValue (σ : ℕ → S → ℝ → A) : ℕ → S → ℝ → ℝ
  | 0 => fun _ m => m
  | j + 1 => fun s m =>
      ∑ s', M.prob s (σ (j + 1) s m) s' * ruleValue σ j s' (max m (r s (σ (j + 1) s m) s'))

-- The value of the randomized rule `μ`, which draws the action from `μ k s m` with `k` steps
-- left in the state `s` after the best result `m`.
private noncomputable def lawValue (μ : ℕ → S → ℝ → PMF A) : ℕ → S → ℝ → ℝ
  | 0 => fun _ m => m
  | j + 1 => fun s m => ∑ a, (μ (j + 1) s m a).toReal *
      ∑ s', M.prob s a s' * lawValue μ j s' (max m (r s a s'))

omit [DecidableEq S] in
-- A deterministic rule is the randomized rule of its point masses.
private theorem ruleValue_eq_lawValue (σ : ℕ → S → ℝ → A) :
    ∀ j s m, ruleValue M r σ j s m = lawValue M r (fun k s m => PMF.pure (σ k s m)) j s m := by
  intro j
  induction j with
  | zero => intro s m; rfl
  | succ j ih =>
    intro s m
    simp only [ruleValue, lawValue, sum_pure_mul, ih]

-- The mean, after `t` steps, of the value of the randomized rule with `j` steps left.
private noncomputable def lawMean (π : HistoryPolicy available) (s₀ : S)
    (μ : ℕ → S → ℝ → PMF A) (m : ℝ) (t j : ℕ) : ℝ :=
  ∑ h : History S A t, (law M hM π s₀ t h).toReal *
    lawValue M r μ j (History.last t h) (bestSoFar r m t h)

-- One step forward with a policy that follows the randomized rule.
private theorem lawMean_succ (π : HistoryPolicy available) (s₀ : S) (μ : ℕ → S → ℝ → PMF A)
    (m : ℝ) (t j : ℕ)
    (hπ : ∀ x, π.actionLaw t x = μ (j + 1) (History.last t x) (bestSoFar r m t x)) :
    lawMean M hM r π s₀ μ m (t + 1) j = lawMean M hM r π s₀ μ m t (j + 1) := by
  rw [lawMean, sum_law_succ, lawMean]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hπ]
  rfl

-- A policy that follows the randomized rule `μ` during an episode of `n` steps earns the value
-- of the rule.
private theorem expectedBest_eq_lawValue (π : HistoryPolicy available) (s₀ : S)
    (μ : ℕ → S → ℝ → PMF A) (n : ℕ) (m : ℝ)
    (hπ : ∀ t < n, ∀ x, π.actionLaw t x = μ (n - t) (History.last t x) (bestSoFar r m t x)) :
    expectedBest M hM r π s₀ n m = lawValue M r μ n s₀ m := by
  have key : ∀ j t, t + j = n → lawMean M hM r π s₀ μ m n 0 = lawMean M hM r π s₀ μ m t j := by
    intro j
    induction j with
    | zero =>
      intro t ht
      obtain rfl : t = n := by omega
      rfl
    | succ j ih =>
      intro t ht
      rw [ih (t + 1) (by omega)]
      refine lawMean_succ M hM r π s₀ μ m t j fun x => ?_
      rw [hπ t (by omega) x, show n - t = j + 1 by omega]
  have h := key n 0 (by omega)
  rw [lawMean, lawMean, sum_law_zero] at h
  exact h

-- A policy that follows the rule `σ` during an episode of `n` steps earns the value of the rule.
private theorem expectedBest_eq_ruleValue (π : HistoryPolicy available) (s₀ : S)
    (σ : ℕ → S → ℝ → A) (n : ℕ) (m : ℝ)
    (hπ : ∀ t < n, ∀ x, π.actionLaw t x =
      PMF.pure (σ (n - t) (History.last t x) (bestSoFar r m t x))) :
    expectedBest M hM r π s₀ n m = ruleValue M r σ n s₀ m := by
  rw [ruleValue_eq_lawValue]
  exact expectedBest_eq_lawValue M hM r π s₀ _ n m hπ

-- The mean of the value can only go down along the episode.
private theorem expectedBest_le [Nonempty A] (π : HistoryPolicy available) (s₀ : S) (n : ℕ)
    (m : ℝ) : expectedBest M hM r π s₀ n m ≤ bestValue M r n s₀ m := by
  have key : ∀ j t, t + j = n →
      stageMean M hM r π s₀ m n 0 ≤ stageMean M hM r π s₀ m t j := by
    intro j
    induction j with
    | zero =>
      intro t ht
      obtain rfl : t = n := by omega
      exact le_rfl
    | succ j ih =>
      intro t ht
      exact (ih (t + 1) (by omega)).trans (stageMean_succ_le M hM r π s₀ m t j)
  have h := key n 0 (by omega)
  rw [stageMean, stageMean, sum_law_zero] at h
  exact h

omit [DecidableEq S] in
-- A greedy rule has the value of the dynamic program.
private theorem ruleValue_eq_bestValue [Nonempty A] (σ : ℕ → S → ℝ → A)
    (hσ : ∀ k s m' a, bestQ M r k s m' a ≤ bestQ M r k s m' (σ (k + 1) s m')) :
    ∀ j s m, ruleValue M r σ j s m = bestValue M r j s m := by
  intro j
  induction j with
  | zero => intro s m; rfl
  | succ j ih =>
    intro s m
    rw [bestValue_succ]
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun a _ => ?_)
    · calc ruleValue M r σ (j + 1) s m = bestQ M r j s m (σ (j + 1) s m) := by
            simp only [ruleValue, bestQ, ih]
        _ ≤ _ := Finset.le_sup' _ (Finset.mem_univ _)
    · calc bestQ M r j s m a ≤ bestQ M r j s m (σ (j + 1) s m) := hσ j s m a
        _ = ruleValue M r σ (j + 1) s m := by simp only [ruleValue, bestQ, ih]

/-- **The largest expected best result of an episode of $n$ steps is $V_n(s, m)$, where
$V_0(s, m) = m$ and $V_{n+1}(s, m) = \max_a \sum_{s'} P(s, a, s')\, V_n(s', \max(m, r(s, a, s')))$,
and a policy that looks only at the steps left, the state and the best result so far attains it.**
Let a finite Markov decision process have transition probabilities $P(s, a, s')$, nonnegative and
summing to $1$ over $s'$, at least one action, and real rewards $r(s, a, s')$ for the transition
from $s$ to $s'$ under the action $a$. A policy chooses the law of each action from the whole
history: the earlier states and actions and the current state. In an episode of $n$ steps from the
state $s$, with a result $m$ already in hand before the episode, the best result is the largest of
$m$ and of the $n$ rewards received; the value of a policy is its expected best result. Let
$V_0(s, m) = m$ and $V_{k+1}(s, m) = \max_a Q_k(s, m, a)$, with
$Q_k(s, m, a) = \sum_{s'} P(s, a, s')\, V_k(s', \max(m, r(s, a, s')))$. Then:

1. every policy, even one restricted to some actions in each state, has a value at most
   $V_n(s, m)$;
2. a policy that, with $k \ge 1$ steps left, in the state $s'$ and with the best result $m'$ so
   far, takes an action that maximizes $Q_{k-1}(s', m', \cdot)$, has the value $V_n(s, m)$;
3. such a choice of actions exists.

Source: derived here. Background: K. H. Quah and C. Quek, *Maximum Reward Reinforcement Learning: A
Non-cumulative Reward Criterion*, Expert Systems with Applications 31, 2006 (not read; unverified).
-/
theorem expectedBest_le_bestValue [Nonempty A] (s₀ : S) (n : ℕ) (m : ℝ) :
    (∀ π : HistoryPolicy available, expectedBest M hM r π s₀ n m ≤ bestValue M r n s₀ m) ∧
    (∀ σ : ℕ → S → ℝ → A, (∀ k s m' a, bestQ M r k s m' a ≤ bestQ M r k s m' (σ (k + 1) s m')) →
      expectedBest M hM r (ofRule r σ n m) s₀ n m = bestValue M r n s₀ m) ∧
    ∃ σ : ℕ → S → ℝ → A, ∀ k s m' a, bestQ M r k s m' a ≤ bestQ M r k s m' (σ (k + 1) s m') := by
  refine ⟨fun π => expectedBest_le M hM r π s₀ n m, fun σ hσ => ?_, ?_⟩
  · rw [expectedBest_eq_ruleValue M hM r _ s₀ σ n m fun _ _ _ => rfl,
      ruleValue_eq_bestValue M r σ hσ]
  · have h : ∀ k s m', ∃ a, ∀ a', bestQ M r k s m' a' ≤ bestQ M r k s m' a := fun k s m' => by
      obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (bestQ M r k s m')
        Finset.univ_nonempty
      exact ⟨a, fun a' => ha a' (Finset.mem_univ a')⟩
    choose g hg using h
    exact ⟨fun k => match k with
      | 0 => fun _ _ => Classical.arbitrary A
      | k + 1 => g k, hg⟩

omit [DecidableEq S] in
include hM in
/-- **With a better result in hand at the start the largest expected best result is at least as
large and the gain over it at most as large; it is never below the result in hand, and one more
step never lowers it.** Let a finite Markov decision process have transition probabilities
$P(s, a, s')$, nonnegative and summing to $1$ over $s'$, at least one action, and real rewards
$r(s, a, s')$. Let $V_0(s, m) = m$ and
$V_{k+1}(s, m) = \max_a \sum_{s'} P(s, a, s')\, V_k(s', \max(m, r(s, a, s')))$, the dynamic
program for the expected best result of an episode of $k$ steps from $s$ with the result $m$ in
hand. Then, for all $k$ and $s$:

1. if $m \le m'$, then $V_k(s, m) \le V_k(s, m')$ and $V_k(s, m') - m' \le V_k(s, m) - m$;
2. $m \le V_k(s, m)$;
3. $V_k(s, m) \le V_{k+1}(s, m)$.

Source: derived here. Background: K. H. Quah and C. Quek, *Maximum Reward Reinforcement Learning: A
Non-cumulative Reward Criterion*, Expert Systems with Applications 31, 2006 (not read; unverified).
-/
theorem bestValue_mono [Nonempty A] :
    (∀ n s m m', m ≤ m' → bestValue M r n s m ≤ bestValue M r n s m' ∧
      bestValue M r n s m' - m' ≤ bestValue M r n s m - m) ∧
    (∀ n s m, m ≤ bestValue M r n s m) ∧
    ∀ n s m, bestValue M r n s m ≤ bestValue M r (n + 1) s m := by
  -- the dependence on the best result in hand
  have hmono : ∀ n s m m', m ≤ m' → bestValue M r n s m ≤ bestValue M r n s m' ∧
      bestValue M r n s m' ≤ bestValue M r n s m + (m' - m) := by
    intro n
    induction n with
    | zero => intro s m m' h; exact ⟨h, by simp only [bestValue]; linarith⟩
    | succ n ih =>
      intro s m m' h
      simp only [bestValue_succ]
      refine ⟨Finset.sup'_le _ _ fun a _ => (Finset.sum_le_sum fun s' _ =>
          mul_le_mul_of_nonneg_left (ih s' _ _ (max_le_max_right _ h)).1 (hM.1 s a s')).trans
          (Finset.le_sup' (bestQ M r n s m') (Finset.mem_univ a)), ?_⟩
      refine Finset.sup'_le _ _ fun a _ => ?_
      have hle : bestQ M r n s m' a ≤ bestQ M r n s m a + (m' - m) := by
        calc bestQ M r n s m' a ≤ ∑ s', M.prob s a s' *
              (bestValue M r n s' (max m (r s a s')) + (m' - m)) := by
              refine Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left ?_ (hM.1 s a s')
              have h2 := (ih s' _ _ (max_le_max_right (r s a s') h)).2
              have h3 : max m' (r s a s') - max m (r s a s') ≤ m' - m := by
                rcases le_total m' (r s a s') with h4 | h4
                · rw [max_eq_right h4, max_eq_right (h.trans h4)]
                  linarith
                · rw [max_eq_left h4]
                  linarith [le_max_left m (r s a s')]
              linarith
          _ = bestQ M r n s m a + (m' - m) := by
              simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hM.2 s a, one_mul,
                bestQ]
      linarith [Finset.le_sup' (bestQ M r n s m) (Finset.mem_univ a)]
  -- the best result in hand is a lower bound
  have hlow : ∀ n s m, m ≤ bestValue M r n s m := by
    intro n
    induction n with
    | zero => intro s m; exact le_rfl
    | succ n ih =>
      intro s m
      rw [bestValue_succ]
      obtain ⟨a⟩ := (inferInstance : Nonempty A)
      refine le_trans ?_ (Finset.le_sup' (bestQ M r n s m) (Finset.mem_univ a))
      calc m = ∑ s', M.prob s a s' * m := by rw [← Finset.sum_mul, hM.2 s a, one_mul]
        _ ≤ bestQ M r n s m a := Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left
            ((le_max_left m _).trans (ih s' _)) (hM.1 s a s')
  refine ⟨fun n s m m' h => ⟨(hmono n s m m' h).1, by linarith [(hmono n s m m' h).2]⟩, hlow,
    fun n => ?_⟩
  induction n with
  | zero => intro s m; exact hlow 1 s m
  | succ n ih =>
    intro s m
    rw [bestValue_succ, bestValue_succ]
    exact Finset.sup'_le _ _ fun a _ => (Finset.sum_le_sum fun s' _ =>
      mul_le_mul_of_nonneg_left (ih s' _) (hM.1 s a s')).trans
      (Finset.le_sup' (bestQ M r (n + 1) s m) (Finset.mem_univ a))

omit [Fintype S] [Fintype A] [DecidableEq S] in
-- For nonnegative rewards and the best result `0` in hand, the best result lies between `0` and
-- the sum of the rewards, which is at most `t` times the best result.
private theorem bestSoFar_le_rewardSum (r : S → A → S → ℝ) (hr : ∀ s a s', 0 ≤ r s a s') :
    ∀ (t : ℕ) (h : History S A t), 0 ≤ bestSoFar r 0 t h ∧ bestSoFar r 0 t h ≤ rewardSum r t h ∧
      rewardSum r t h ≤ t * bestSoFar r 0 t h
  | 0, _ => by simp [bestSoFar, rewardSum]
  | t + 1, h => by
    obtain ⟨h0, h1, h2⟩ := bestSoFar_le_rewardSum r hr t h.1
    have hρ := hr (History.last t h.1) h.2.1 h.2.2
    simp only [bestSoFar, rewardSum]
    refine ⟨le_max_of_le_left h0, ?_, ?_⟩
    · rcases le_total (bestSoFar r 0 t h.1) (r (History.last t h.1) h.2.1 h.2.2) with h3 | h3
      · rw [max_eq_right h3]; linarith
      · rw [max_eq_left h3]; linarith
    · push_cast
      have h4 := le_max_left (bestSoFar r 0 t h.1) (r (History.last t h.1) h.2.1 h.2.2)
      have h5 := le_max_right (bestSoFar r 0 t h.1) (r (History.last t h.1) h.2.1 h.2.2)
      nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]

/-- **For nonnegative rewards and no result in hand, the expected sum of the rewards lies between
the expected best result and $n$ times the expected best result, so that for $n \ge 1$ a policy of
largest expected sum has at least a fraction $1/n$ of the largest expected best result.** Let a
finite Markov decision process have transition probabilities $P(s, a, s')$, nonnegative and summing
to $1$ over $s'$, at least one action, and real rewards $r(s, a, s')$ for the transition from $s$
to $s'$ under the action $a$. A policy chooses the law of each action from the whole history: the
earlier states and actions and the current state. In an episode of $n$ steps from the state $s$,
with a result $m$ already in hand before the episode, the best result is the largest of $m$ and of
the $n$ rewards received; the value of a policy is its expected best result. Let $V_0(s, m) = m$
and $V_{k+1}(s, m) = \max_a Q_k(s, m, a)$, with
$Q_k(s, m, a) = \sum_{s'} P(s, a, s')\, V_k(s', \max(m, r(s, a, s')))$. Suppose that every reward
is nonnegative and take $m = 0$. Then:

1. every policy, even one restricted to some actions in each state, has an expected best result
   at most its expected sum of the rewards, and an expected sum at most $n$ times its expected
   best result;
2. if a policy that may take every action has an expected sum at least that of every other such
   policy, then $V_n(s, 0) \le n\, E$, where $E$ is its expected best result.

Source: derived here. Background: K. H. Quah and C. Quek, *Maximum Reward Reinforcement Learning: A
Non-cumulative Reward Criterion*, Expert Systems with Applications 31, 2006 (not read; unverified).
-/
theorem expectedBest_le_expectedSum [Nonempty A] (hr : ∀ s a s', 0 ≤ r s a s') (s₀ : S)
    (n : ℕ) :
    (∀ π : HistoryPolicy available, expectedBest M hM r π s₀ n 0 ≤ expectedSum M hM r π s₀ n ∧
      expectedSum M hM r π s₀ n ≤ n * expectedBest M hM r π s₀ n 0) ∧
    ∀ π : HistoryPolicy (fun _ : S => (Set.univ : Set A)),
      (∀ π' : HistoryPolicy (fun _ : S => (Set.univ : Set A)),
        expectedSum M hM r π' s₀ n ≤ expectedSum M hM r π s₀ n) →
      bestValue M r n s₀ 0 ≤ n * expectedBest M hM r π s₀ n 0 := by
  have hpath := bestSoFar_le_rewardSum r hr n
  have hcmp : ∀ {av : S → Set A} (π : HistoryPolicy av),
      expectedBest M hM r π s₀ n 0 ≤ expectedSum M hM r π s₀ n ∧
        expectedSum M hM r π s₀ n ≤ n * expectedBest M hM r π s₀ n 0 := fun π => by
    refine ⟨Finset.sum_le_sum fun h _ =>
      mul_le_mul_of_nonneg_left (hpath h).2.1 ENNReal.toReal_nonneg, ?_⟩
    rw [expectedBest, Finset.mul_sum]
    exact Finset.sum_le_sum fun h _ => by
      have := mul_le_mul_of_nonneg_left (hpath h).2.2
        (ENNReal.toReal_nonneg : 0 ≤ (law M hM π s₀ n h).toReal)
      linarith
  refine ⟨fun π => hcmp π, fun π hπ => ?_⟩
  obtain ⟨-, hgreedy, σ, hσ⟩ := expectedBest_le_bestValue M hM r (available := available) s₀ n 0
  rw [← hgreedy σ hσ]
  exact (hcmp _).1.trans ((hπ _).trans (hcmp π).2)

/-! ### Maximizing the sum can lose a factor close to `n` -/

-- From the start `0`, the action `0` leads to the state `1`, which is kept forever, and the
-- action `1` leads to the state `2`, which is kept forever.
@[nolint docBlame]
def trapProblem : MDP (Fin 3) (Fin 2) ℝ where
  reward _ _ := 0
  prob s a s' := if s = 0 then (if a = 0 then (if s' = 1 then 1 else 0) else
    (if s' = 2 then 1 else 0)) else (if s' = s then 1 else 0)

-- The transitions of the trap are probabilities.
theorem trapProblem_stochastic : trapProblem.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · simp only [trapProblem]
    split_ifs <;> norm_num
  · fin_cases s <;> fin_cases a <;> simp [trapProblem]

-- The rewards of the trap: `1` for the action `0` at the start and at every step in the state
-- `1`, `c` for the action `1` at the start, and `0` in the state `2`.
@[nolint docBlame]
def trapReward (c : ℝ) (s : Fin 3) (a : Fin 2) (_ : Fin 3) : ℝ :=
  if s = 0 then (if a = 0 then 1 else c) else if s = 1 then 1 else 0

-- The largest of two numbers indexed by `Fin 2`.
private theorem sup'_fin_two' (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (Finset.sup'_le _ _ fun b _ => by fin_cases b <;> simp)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))

section Trap

variable {available : Fin 3 → Set (Fin 2)}

-- After at least one step, a history of positive mass either stays in the state `1`, with the
-- sum of the rewards equal to the number of steps and the best result `1`, or stays in the
-- state `2`, with the sum and the best result `c`.
private theorem trap_support (π : HistoryPolicy available) {c : ℝ} (hc : 0 ≤ c) :
    ∀ (t : ℕ) (h : History (Fin 3) (Fin 2) (t + 1)),
      (law trapProblem trapProblem_stochastic π 0 (t + 1) h).toReal ≠ 0 →
      (History.last (t + 1) h = 1 ∧ rewardSum (trapReward c) (t + 1) h = t + 1 ∧
        bestSoFar (trapReward c) 0 (t + 1) h = 1) ∨
      (History.last (t + 1) h = 2 ∧ rewardSum (trapReward c) (t + 1) h = c ∧
        bestSoFar (trapReward c) 0 (t + 1) h = c)
  | 0, ⟨x, a, s'⟩, hne => by
    rw [law_toReal_apply_succ, law_zero_toReal] at hne
    have hx : x = 0 := by by_contra hx; simp [hx] at hne
    subst hx
    have hP : trapProblem.prob 0 a s' ≠ 0 := by
      intro h
      apply hne
      change _ * _ * trapProblem.prob 0 a s' = 0
      rw [h, mul_zero]
    fin_cases a <;> fin_cases s' <;> simp [trapProblem] at hP <;>
      simp [History.last, rewardSum, bestSoFar, trapReward, hc]
  | t + 1, ⟨x, a, s'⟩, hne => by
    rw [law_toReal_apply_succ] at hne
    have hx : (law trapProblem trapProblem_stochastic π 0 (t + 1) x).toReal ≠ 0 :=
      fun h => hne (by rw [h, zero_mul, zero_mul])
    have hP : trapProblem.prob (History.last (t + 1) x) a s' ≠ 0 :=
      fun h => hne (by rw [h, mul_zero])
    rcases trap_support π hc t x hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [h1] at hP
      have hs : s' = 1 := by by_contra hs; simp [trapProblem, hs] at hP
      subst hs
      left
      refine ⟨rfl, ?_, ?_⟩
      · change rewardSum (trapReward c) (t + 1) x + trapReward c (History.last (t + 1) x) a 1 = _
        rw [h2, h1]
        simp [trapReward]
      · change max (bestSoFar (trapReward c) 0 (t + 1) x)
          (trapReward c (History.last (t + 1) x) a 1) = 1
        rw [h3, h1]
        simp [trapReward]
    · rw [h1] at hP
      have hs : s' = 2 := by by_contra hs; simp [trapProblem, hs] at hP
      subst hs
      right
      refine ⟨rfl, ?_, ?_⟩
      · change rewardSum (trapReward c) (t + 1) x + trapReward c (History.last (t + 1) x) a 2 = _
        rw [h2, h1]
        simp [trapReward]
      · change max (bestSoFar (trapReward c) 0 (t + 1) x)
          (trapReward c (History.last (t + 1) x) a 2) = c
        rw [h3, h1]
        simp [trapReward, hc]

-- The policy that always takes the action `0` never reaches the state `2`.
private theorem trap_law_two (c : ℝ) :
    ∀ (t : ℕ) (h : History (Fin 3) (Fin 2) (t + 1)), History.last (t + 1) h = 2 →
      (law trapProblem trapProblem_stochastic (ofStationary fun _ => 0) 0 (t + 1) h).toReal = 0
  | 0, ⟨x, a, s'⟩, hs => by
    change s' = 2 at hs
    subst hs
    rw [law_toReal_apply_succ, law_zero_toReal]
    by_cases hx : x = 0
    · subst hx
      fin_cases a <;> simp [trapProblem, ofStationary, History.last]
    · simp [hx]
  | t + 1, ⟨x, a, s'⟩, hs => by
    change s' = 2 at hs
    subst hs
    rw [law_toReal_apply_succ]
    by_cases hx : History.last (t + 1) x = 2
    · rw [trap_law_two c t x hx, zero_mul, zero_mul]
    · by_cases ha : a = 0
      · subst ha
        have : trapProblem.prob (History.last (t + 1) x) 0 2 = 0 := by
          simp only [trapProblem]
          split_ifs <;> simp_all
        rw [this, mul_zero]
      · simp [ofStationary, ha]

-- In the state `1` and from a best result at least `1`, nothing more can be gained.
private theorem trap_bestValue_one (c : ℝ) :
    ∀ (k : ℕ) (m : ℝ), 1 ≤ m → bestValue trapProblem (trapReward c) k 1 m = m
  | 0, m, _ => rfl
  | k + 1, m, hm => by
    rw [bestValue_succ]
    have h : ∀ a, bestQ trapProblem (trapReward c) k 1 m a = m := fun a => by
      have p0 : trapProblem.prob 1 a 0 = 0 := by simp [trapProblem]
      have p1 : trapProblem.prob 1 a 1 = 1 := by simp [trapProblem]
      have p2 : trapProblem.prob 1 a 2 = 0 := by simp [trapProblem]
      have hr : trapReward c 1 a 1 = 1 := by simp [trapReward]
      rw [bestQ, Fin.sum_univ_three, p0, p1, p2, hr, max_eq_left hm,
        trap_bestValue_one c k m hm]
      ring
    simp only [h, Finset.sup'_const]

-- In the state `2` and from a nonnegative best result, nothing more can be gained.
private theorem trap_bestValue_two (c : ℝ) :
    ∀ (k : ℕ) (m : ℝ), 0 ≤ m → bestValue trapProblem (trapReward c) k 2 m = m
  | 0, m, _ => rfl
  | k + 1, m, hm => by
    rw [bestValue_succ]
    have h : ∀ a, bestQ trapProblem (trapReward c) k 2 m a = m := fun a => by
      have p0 : trapProblem.prob 2 a 0 = 0 := by simp [trapProblem]
      have p1 : trapProblem.prob 2 a 1 = 0 := by simp [trapProblem]
      have p2 : trapProblem.prob 2 a 2 = 1 := by simp [trapProblem]
      have hr : trapReward c 2 a 2 = 0 := by simp [trapReward]
      rw [bestQ, Fin.sum_univ_three, p0, p1, p2, hr, max_eq_left hm,
        trap_bestValue_two c k m hm]
      ring
    simp only [h, Finset.sup'_const]

end Trap

/-- **For $n \ge 2$ and $0 < \varepsilon < 1$ there is a process in which every policy of largest
expected sum has the expected best result $1$ while the largest expected best result is
$n - \varepsilon$.** Consider the Markov decision process with three states, a start, a steady
state and an end, and two actions. At the start, the first action gives the reward $1$ and leads
to the steady state, and the second gives the reward $n - \varepsilon$ and leads to the end. The
steady state gives $1$ and the end gives $0$, and both are kept forever, whatever the action. A
policy chooses the law of each action from the whole history; in an episode of $n$ steps from
the start, its expected sum is the expected sum of the $n$ rewards, and its expected best result
is the expected largest of $0$ and of the $n$ rewards. Let $V_n$ be the largest expected best
result, defined by $V_0(s, m) = m$ and
$V_{k+1}(s, m) = \max_a \sum_{s'} P(s, a, s')\, V_k(s', \max(m, r(s, a, s')))$, with
$P(s, a, s')$ the transition probabilities and $r(s, a, s')$ the rewards. Then:

1. the policy that always takes the first action has the largest expected sum;
2. every policy of largest expected sum has the expected best result $1$;
3. $V_n$ at the start, with nothing in hand, is $n - \varepsilon$.

Source: derived here. Background: K. H. Quah and C. Quek, *Maximum Reward Reinforcement Learning: A
Non-cumulative Reward Criterion*, Expert Systems with Applications 31, 2006 (not read; unverified).
-/
theorem expectedBest_trapProblem {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ π : HistoryPolicy (fun _ : Fin 3 => (Set.univ : Set (Fin 2))),
      expectedSum trapProblem trapProblem_stochastic (trapReward (n - ε)) π 0 n ≤
        expectedSum trapProblem trapProblem_stochastic (trapReward (n - ε))
          (ofStationary fun _ => 0) 0 n) ∧
    (∀ π : HistoryPolicy (fun _ : Fin 3 => (Set.univ : Set (Fin 2))),
      (∀ π' : HistoryPolicy (fun _ : Fin 3 => (Set.univ : Set (Fin 2))),
        expectedSum trapProblem trapProblem_stochastic (trapReward (n - ε)) π' 0 n ≤
          expectedSum trapProblem trapProblem_stochastic (trapReward (n - ε)) π 0 n) →
      expectedBest trapProblem trapProblem_stochastic (trapReward (n - ε)) π 0 n 0 = 1) ∧
    bestValue trapProblem (trapReward (n - ε)) n 0 0 = n - ε := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set c : ℝ := ((k + 1 : ℕ) : ℝ) - ε with hc_def
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hcast : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
  have hc0 : 0 ≤ c := by rw [hc_def, hcast]; linarith
  have hc1 : 1 < c := by rw [hc_def, hcast]; linarith
  have hnc : ((k + 1 : ℕ) : ℝ) - c = ε := by rw [hc_def]; ring
  -- the expected sum of every policy is at most `n`, with equality for always `0`
  have hle : ∀ π : HistoryPolicy (fun _ : Fin 3 => (Set.univ : Set (Fin 2))),
      expectedSum trapProblem trapProblem_stochastic (trapReward c) π 0 (k + 1) ≤ k + 1 := by
    intro π
    calc _ ≤ ∑ h : History (Fin 3) (Fin 2) (k + 1),
          (law trapProblem trapProblem_stochastic π 0 (k + 1) h).toReal * (k + 1) := by
          refine Finset.sum_le_sum fun h _ => ?_
          by_cases hne : (law trapProblem trapProblem_stochastic π 0 (k + 1) h).toReal = 0
          · rw [hne, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            rcases trap_support π hc0 k h hne with ⟨-, h2, -⟩ | ⟨-, h2, -⟩
            · rw [h2]
            · rw [h2, hc_def, hcast]; linarith
      _ = k + 1 := by rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul]
  have hzero : expectedSum trapProblem trapProblem_stochastic (trapReward c)
      (ofStationary fun _ => 0) 0 (k + 1) = k + 1 := by
    calc _ = ∑ h : History (Fin 3) (Fin 2) (k + 1), (law trapProblem trapProblem_stochastic
          (ofStationary fun _ => 0) 0 (k + 1) h).toReal * (k + 1) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          by_cases hne : (law trapProblem trapProblem_stochastic (ofStationary fun _ => 0) 0
              (k + 1) h).toReal = 0
          · rw [hne, zero_mul, zero_mul]
          · rcases trap_support _ hc0 k h hne with ⟨-, h2, -⟩ | ⟨h1, -, -⟩
            · rw [h2]
            · exact absurd (trap_law_two c k h h1) hne
      _ = k + 1 := by rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul]
  refine ⟨fun π => (hle π).trans hzero.ge, fun π hπ => ?_, ?_⟩
  · -- a policy of largest expected sum never leaves for the state `2`
    have hsum : expectedSum trapProblem trapProblem_stochastic (trapReward c) π 0 (k + 1) =
        k + 1 := le_antisymm (hle π) (hzero ▸ hπ _)
    have hlin : ∀ h : History (Fin 3) (Fin 2) (k + 1),
        (law trapProblem trapProblem_stochastic π 0 (k + 1) h).toReal *
          (ε * bestSoFar (trapReward c) 0 (k + 1) h) =
        (law trapProblem trapProblem_stochastic π 0 (k + 1) h).toReal *
          (ε + ((k + 1) - rewardSum (trapReward c) (k + 1) h) * (c - 1)) := by
      intro h
      by_cases hne : (law trapProblem trapProblem_stochastic π 0 (k + 1) h).toReal = 0
      · rw [hne, zero_mul, zero_mul]
      · congr 1
        rcases trap_support π hc0 k h hne with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
        · rw [h2, h3]; ring
        · rw [h2, h3, hc_def, hcast]; ring
    have htot := Finset.sum_congr rfl fun h (_ : h ∈ Finset.univ) => hlin h
    rw [expectedBest]
    have hS : ∑ h : History (Fin 3) (Fin 2) (k + 1),
        (law trapProblem trapProblem_stochastic π 0 (k + 1) h).toReal = 1 := sum_toReal_eq_one _
    have hE : ∑ h : History (Fin 3) (Fin 2) (k + 1),
        (law trapProblem trapProblem_stochastic π 0 (k + 1) h).toReal *
          rewardSum (trapReward c) (k + 1) h = k + 1 := hsum
    set L := fun h : History (Fin 3) (Fin 2) (k + 1) =>
      (law trapProblem trapProblem_stochastic π 0 (k + 1) h).toReal
    have e1 : ∑ h, L h * (ε * bestSoFar (trapReward c) 0 (k + 1) h) =
        ε * ∑ h, L h * bestSoFar (trapReward c) 0 (k + 1) h := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => by ring
    have e2 : ∑ h, L h * (ε + ((k + 1) - rewardSum (trapReward c) (k + 1) h) * (c - 1)) =
        ε * ∑ h, L h + (c - 1) * ((k + 1) * ∑ h, L h -
          ∑ h, L h * rewardSum (trapReward c) (k + 1) h) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun h _ => by ring
    have e3 : ε * ∑ h, L h * bestSoFar (trapReward c) 0 (k + 1) h = ε * 1 := by
      rw [← e1, htot, e2, hS, hE]
      ring
    exact mul_left_cancel₀ hε0.ne' e3
  · -- the dynamic program: the larger of `1` and `c`
    rw [bestValue_succ]
    have h0 : bestQ trapProblem (trapReward c) k 0 0 0 = 1 := by
      have p0 : trapProblem.prob 0 0 0 = 0 := by simp [trapProblem]
      have p1 : trapProblem.prob 0 0 1 = 1 := by simp [trapProblem]
      have p2 : trapProblem.prob 0 0 2 = 0 := by simp [trapProblem]
      have hr : trapReward c 0 0 1 = 1 := by simp [trapReward]
      rw [bestQ, Fin.sum_univ_three, p0, p1, p2, hr, max_eq_right zero_le_one,
        trap_bestValue_one c k 1 le_rfl]
      ring
    have h1 : bestQ trapProblem (trapReward c) k 0 0 1 = c := by
      have p0 : trapProblem.prob 0 1 0 = 0 := by simp [trapProblem]
      have p1 : trapProblem.prob 0 1 1 = 0 := by simp [trapProblem]
      have p2 : trapProblem.prob 0 1 2 = 1 := by simp [trapProblem]
      have hr : trapReward c 0 1 2 = c := by simp [trapReward]
      rw [bestQ, Fin.sum_univ_three, p0, p1, p2, hr, max_eq_right hc0,
        trap_bestValue_two c k c hc0]
      ring
    rw [sup'_fin_two', h0, h1, max_eq_right hc1.le]

/-! ### The best result so far matters -/

-- In every state, the action `0` gives `1/2` and leads to the state `0`; the action `1` leads
-- to the state `1` with probability `1/4`, with the reward `1`, and to the state `0` otherwise,
-- with the reward `0`.
@[nolint docBlame]
noncomputable def riskProblem : MDP (Fin 2) (Fin 2) ℝ where
  reward _ _ := 0
  prob _ a s' := if a = 0 then (if s' = 0 then 1 else 0) else (if s' = 1 then 1 / 4 else 3 / 4)

-- The transitions of the risky choice are probabilities.
theorem riskProblem_stochastic : riskProblem.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · simp only [riskProblem]
    split_ifs <;> norm_num
  · fin_cases a <;> norm_num [riskProblem]

-- The rewards of the risky choice.
@[nolint docBlame]
noncomputable def riskReward (_ : Fin 2) (a : Fin 2) (s' : Fin 2) : ℝ :=
  if a = 0 then 1 / 2 else if s' = 1 then 1 else 0

-- The plan that takes the action `a` at the first step and the action `b` afterwards.
@[nolint docBlame]
noncomputable def firstThen (a b : Fin 2) :
    HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set (Fin 2))) where
  actionLaw t _ := PMF.pure (if t = 0 then a else b)
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

/-- **The best last action depends on the best result so far: with a sure reward $1/2$ and a reward
$1$ of probability $1/4$, it is the sure one with nothing in hand and the risky one with $1/2$ in
hand; over two steps the largest expected best result is $5/8$, attained by the sure reward and
then the risky one and by the risky reward and then the sure one, while each action played twice
gives $1/2$ and $7/16$.** Consider the Markov decision process with two states and two actions in
which, from either state, the sure action gives the reward $1/2$ and leads to the first state,
and the risky action leads to the second state with probability $1/4$, with the reward $1$, and
to the first state otherwise, with the reward $0$. With transition probabilities $P(s, a, s')$ and
rewards $r(s, a, s')$, let $V_0(s, m) = m$, $V_{k+1}(s, m) = \max_a Q_k(s, m, a)$ and
$Q_k(s, m, a) = \sum_{s'} P(s, a, s')\, V_k(s', \max(m, r(s, a, s')))$: the value of the action
$a$ with $k + 1$ steps left, in the state $s$, with the best result $m$ so far. Then, in either
state $s$:

1. with one step left and nothing in hand, the sure action has the value $1/2$ and the risky one
   $1/4$;
2. with one step left and $1/2$ in hand, the sure action has the value $1/2$ and the risky one
   $5/8$;
3. $V_2(s, 0) = 5/8$;
4. from the first state with nothing in hand, the plans sure then risky and risky then sure have
   the expected best result $5/8$, the sure action played twice $1/2$ and the risky action played
   twice $7/16$.

Source: derived here. Background: K. H. Quah and C. Quek, *Maximum Reward Reinforcement Learning: A
Non-cumulative Reward Criterion*, Expert Systems with Applications 31, 2006 (not read; unverified).
-/
theorem bestValue_riskProblem :
    (∀ s, bestQ riskProblem riskReward 0 s 0 0 = 1 / 2 ∧
      bestQ riskProblem riskReward 0 s 0 1 = 1 / 4) ∧
    (∀ s, bestQ riskProblem riskReward 0 s (1 / 2) 0 = 1 / 2 ∧
      bestQ riskProblem riskReward 0 s (1 / 2) 1 = 5 / 8) ∧
    (∀ s, bestValue riskProblem riskReward 2 s 0 = 5 / 8) ∧
    expectedBest riskProblem riskProblem_stochastic riskReward (firstThen 0 1) 0 2 0 = 5 / 8 ∧
    expectedBest riskProblem riskProblem_stochastic riskReward (firstThen 1 0) 0 2 0 = 5 / 8 ∧
    expectedBest riskProblem riskProblem_stochastic riskReward (firstThen 0 0) 0 2 0 = 1 / 2 ∧
    expectedBest riskProblem riskProblem_stochastic riskReward (firstThen 1 1) 0 2 0 = 7 / 16 := by
  -- a plan of two actions follows a rule that reads only the steps left
  have hplan : ∀ a b, expectedBest riskProblem riskProblem_stochastic riskReward (firstThen a b)
      0 2 0 = ruleValue riskProblem riskReward (fun k _ _ => if k = 2 then a else b) 2 0 0 :=
    fun a b => expectedBest_eq_ruleValue _ _ _ _ _ _ 2 0
      fun t ht x => by interval_cases t <;> rfl
  refine ⟨fun s => ⟨?_, ?_⟩, fun s => ⟨?_, ?_⟩, fun s => ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [bestQ, bestValue, riskProblem, riskReward, Fin.sum_univ_two]
  · norm_num [bestQ, bestValue, riskProblem, riskReward, Fin.sum_univ_two]
  · norm_num [bestQ, bestValue, riskProblem, riskReward, Fin.sum_univ_two]
  · norm_num [bestQ, bestValue, riskProblem, riskReward, Fin.sum_univ_two]
  · simp [bestValue, sup'_fin_two', riskProblem, riskReward, Fin.sum_univ_two]
    norm_num
  all_goals rw [hplan]; norm_num [ruleValue, riskProblem, riskReward, Fin.sum_univ_two]

/-! ### A policy that forgets the best result so far can lose -/

-- From the start `0`, every action leads to the state `1` with probability `1/2`, with the
-- reward `1/2`, and to the state `2` otherwise, with the reward `0`; from the states `1` and `2`
-- every action leads to the state `3`; in the state `3` the action `0` gives `1/2` and leads to
-- the state `1`, and the action `1` leads to the state `1` with probability `1/4`, with the reward
-- `1`, and to the state `2` otherwise, with the reward `0`.
@[nolint docBlame]
noncomputable def hiddenProblem : MDP (Fin 4) (Fin 2) ℝ where
  reward _ _ := 0
  prob s a s' :=
    if s = 0 then (if s' = 1 ∨ s' = 2 then 1 / 2 else 0)
    else if s = 3 then
      (if a = 0 then (if s' = 1 then 1 else 0)
        else (if s' = 1 then 1 / 4 else if s' = 2 then 3 / 4 else 0))
    else (if s' = 3 then 1 else 0)

-- The transitions of the hidden choice are probabilities.
theorem hiddenProblem_stochastic : hiddenProblem.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · simp only [hiddenProblem]
    split_ifs <;> norm_num
  · fin_cases s <;> fin_cases a <;> norm_num [hiddenProblem, Fin.sum_univ_four]

-- The rewards of the hidden choice.
@[nolint docBlame]
noncomputable def hiddenReward (s : Fin 4) (a : Fin 2) (s' : Fin 4) : ℝ :=
  if s = 0 then (if s' = 1 then 1 / 2 else 0)
  else if s = 3 then (if a = 0 then 1 / 2 else if s' = 1 then 1 else 0)
  else 0

/-- **A rule that ignores the best result so far can lose: in an episode of three steps that starts
with a reward $1/2$ or $0$ of probability $1/2$ each and ends with a choice between a sure reward
$1/2$ and a reward $1$ of probability $1/4$, the largest expected best result is $9/16$, while every
rule that reads only the time and the state, deterministic or randomized, earns at most $1/2$.**
Consider the Markov decision process with four states, a start, two middle states and a last state,
and two actions. From the start every action leads to the first middle state with probability $1/2$,
with the reward $1/2$, and to the second otherwise, with the reward $0$; from both middle states
every action leads to the last state with the reward $0$. In the last state the sure action gives
the reward $1/2$ and leads to the first middle state, and the risky action leads to the first middle
state with probability $1/4$, with the reward $1$, and to the second otherwise, with the reward $0$.
In an episode of three steps from the start, the best result is the largest of $0$ and of the three
rewards. With transition probabilities $P(s, a, s')$ and rewards $r(s, a, s')$, let $V_0(s, m) = m$
and $V_{k+1}(s, m) = \max_a \sum_{s'} P(s, a, s')\, V_k(s', \max(m, r(s, a, s')))$. Then:

1. every policy whose law of the action at each step depends only on the time and the current
   state, deterministic or randomized, has an expected best result at most $1/2$;
2. $V_3$ at the start, with nothing in hand, is $9/16$.

Source: derived here. Background: K. H. Quah and C. Quek, *Maximum Reward Reinforcement Learning: A
Non-cumulative Reward Criterion*, Expert Systems with Applications 31, 2006 (not read; unverified).
-/
theorem bestValue_hiddenProblem :
    (∀ (ν : ℕ → Fin 4 → PMF (Fin 2))
      (π : HistoryPolicy (fun _ : Fin 4 => (Set.univ : Set (Fin 2)))),
      (∀ t h, π.actionLaw t h = ν t (History.last t h)) →
      expectedBest hiddenProblem hiddenProblem_stochastic hiddenReward π 0 3 0 ≤ 1 / 2) ∧
    bestValue hiddenProblem hiddenReward 3 0 0 = 9 / 16 := by
  refine ⟨fun ν π hπ => ?_, ?_⟩
  · set μ : ℕ → Fin 4 → ℝ → PMF (Fin 2) := fun k s _ => ν (3 - k) s with hμ
    rw [expectedBest_eq_lawValue _ _ _ π 0 μ 3 0 fun t ht x => by
      rw [hπ, hμ]
      exact congrArg (fun k => ν k (History.last t x)) (by omega)]
    have e : ∀ j s m, lawValue hiddenProblem hiddenReward μ (j + 1) s m =
        ∑ a, (μ (j + 1) s m a).toReal * ∑ s', hiddenProblem.prob s a s' *
          lawValue hiddenProblem hiddenReward μ j s' (max m (hiddenReward s a s')) :=
      fun _ _ _ => rfl
    -- the last step, in the state `3`
    have hz : ∀ m, lawValue hiddenProblem hiddenReward μ 1 3 m =
        (ν 2 3 0).toReal * max m (1 / 2) +
          (ν 2 3 1).toReal * (1 / 4 * max m 1 + 3 / 4 * max m 0) := fun m => by
      rw [e]
      simp [Fin.sum_univ_two, Fin.sum_univ_four, hiddenProblem, hiddenReward, hμ, lawValue]
    -- the middle step, where the action does not matter
    have hmid : ∀ s m, (s = 1 ∨ s = 2) → lawValue hiddenProblem hiddenReward μ 2 s m =
        lawValue hiddenProblem hiddenReward μ 1 3 (max m 0) := fun s m hs => by
      have inner : ∀ a, ∑ s', hiddenProblem.prob s a s' *
          lawValue hiddenProblem hiddenReward μ 1 s' (max m (hiddenReward s a s')) =
          lawValue hiddenProblem hiddenReward μ 1 3 (max m 0) := fun a => by
        rcases hs with rfl | rfl <;> simp [hiddenProblem, hiddenReward]
      rw [e]
      simp only [inner, ← Finset.sum_mul, sum_toReal_eq_one, one_mul]
    -- the first step, where the action does not matter either
    have inner : ∀ a, ∑ s', hiddenProblem.prob 0 a s' *
        lawValue hiddenProblem hiddenReward μ 2 s' (max 0 (hiddenReward 0 a s')) =
        1 / 2 * lawValue hiddenProblem hiddenReward μ 2 1 (1 / 2) +
          1 / 2 * lawValue hiddenProblem hiddenReward μ 2 2 0 := fun a => by
      simp [Fin.sum_univ_four, hiddenProblem, hiddenReward]
    rw [e]
    simp only [inner, ← Finset.sum_mul, sum_toReal_eq_one, one_mul]
    rw [hmid 1 _ (Or.inl rfl), hmid 2 _ (Or.inr rfl), hz, hz]
    have h1 := sum_toReal_eq_one (ν 2 3)
    rw [Fin.sum_univ_two] at h1
    have h2 : 0 ≤ (ν 2 3 1).toReal := ENNReal.toReal_nonneg
    norm_num
    linarith
  · simp [bestValue, sup'_fin_two', hiddenProblem, hiddenReward, Fin.sum_univ_four]
    norm_num

end Cslib.Algorithms.Lean.MarkovDecision.BestResult
