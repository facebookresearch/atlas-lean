/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A budget of tokens: many problems, or one problem

Several strategies (prompts, models, temperatures) can be called. Given the history, the next call
has the known outcome law of the chosen strategy, costs between $1$ and $C$ tokens and succeeds or
fails. Calls continue while the budget is positive, so the last call may overspend. With a budget of
$b$ tokens, which strategy should be used?

For many problems, every call may be for a new problem, and the goal is the expected number of
solved problems, or more generally the expected total reward. Then the right measure of a strategy
is its mean reward per mean token $\rho_a = \bar r_a / \bar c_a$: when there are finitely many
strategies, at least one, and the greatest $\rho_a = \rho^*$ is nonnegative, always calling a
strategy with $\rho_a = \rho^*$ gives at least $\rho^* b$, and no policy, even one that adapts to
the outcomes, gets more than $\rho^* (b + C - 1)$.

For one problem, the goal is to make the probability that no call succeeds as small as possible. For
success probability $0 < p_a < 1$, the rate $\lambda_a > 0$ solves $\mathbb{E}[1_{\text{failure}}
e^{\lambda c}] = 1$ for a call of $a$. With constant cost $c_a$ it equals $-\log(1 - p_a) / c_a$. If
at some $\lambda^* \ge 0$ the mean $\mathbb{E}[1_{\text{failure}} e^{\lambda^* c}]$ is at least $1$
for every strategy and at most $1$ for one of them, always calling that strategy fails with
probability at most $e^{-\lambda^* b}$, and no policy fails with probability below $e^{-\lambda^*
(b + C - 1)}$.

The two measures can disagree: a strategy that succeeds with probability $9/10$ for $10$ tokens and
one that succeeds with probability $1/10$ for $1$ token have $\rho = 9/100 < 1/10$ but $\lambda =
(\log 10) / 10 > \log(10/9)$. So the second one has the greater mean reward per mean token, and the
first one the greater rate.

## Results

* `many_problems`: under the conditions above ($P \ge 0$, $\sum_o P = 1$, costs at most $C$,
  $\rho \ge 0$), the upper bound for every policy when every strategy has
  $\bar r_a \le \rho\, \bar c_a$, the lower bound for a strategy with
  $\bar r_a \ge \rho\, \bar c_a$, and the existence of a strategy with the greatest mean reward
  per mean token when there are finitely many strategies and at least one.
* `one_problem`: under the same conditions with $\lambda \ge 0$, the corresponding bounds for the
  failure probability, the monotonicity of
  $\lambda \mapsto \mathbb{E}[1_{\text{failure}} e^{\lambda c}]$, the rate for a constant cost,
  and the existence and uniqueness of the rate of a strategy whose failure probability lies in
  $(0, 1)$.
* `cheap_or_expensive`: the example above.

## Implementation notes

The strategies are a type `A`, the outcomes a finite type `O` common to all strategies, with
`P a o` the probability of the outcome, `cost a o : ℕ+` its cost, `rew a o` its reward and
`ok a o` whether it is a success. A policy is a function `π : List (A × O) → A` of the history.
`value` and `failProb` are defined by recursion on the budget, which decreases at every call
since costs are positive; the budget after a call is the truncated difference, so that the last
call may exceed the budget.

Proof ideas. Both bounds are proved by induction on the budget. After a call of cost $c$ from a
budget $b$, the budget left is $b - c$ or $0$, and in both cases the bound $\rho (b - c + C - 1)$
applies, since $b - c + C - 1 \ge b - 1 \ge 0$; then $\bar r_a \le \rho\, \bar c_a$ closes the step.
The same argument with $e^{-\lambda (b - c + C - 1)}$ and $\mathbb{E}[1_{\text{failure}} e^{\lambda
c}] \ge 1$ gives the lower bound on failure probability. For failure probability in $(0,1)$ the
positive rate exists by the intermediate value theorem and is unique because $\lambda \mapsto
\mathbb{E}[1_{\text{failure}} e^{\lambda c}]$ is strictly increasing.

## References

* M. Luby, A. Sinclair and D. Zuckerman, *Optimal Speedup of Las Vegas Algorithms*,
  Information Processing Letters 47, 1993 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.TokenBudget

open Finset Real

variable {A O : Type*} [Fintype O]

/-! ### Definitions -/

/-- **Total reward recursion for an adaptive policy with real outcome weights and a token budget.**
Let $A$ be a set of strategies and $O$ a finite set of outcomes; a call of the strategy $a$ has the
outcome $o$ with weight $P(a, o)$ and costs $c(a, o) \ge 1$ tokens. It gives the reward $r(a, o)$. A
policy $\pi$ maps every history, a finite list of pairs of a strategy and an outcome, to a strategy.
The value with $b$ tokens left after the history $h$ is $V_\pi(h, 0) = 0$ and, for $b \ge 1$,
$$V_\pi(h, b) = \sum_o P(a, o) \bigl(r(a, o) + V_\pi(h', b - c(a, o))\bigr),$$ where $a = \pi(h)$,
$h'$ is $h$ followed by $(a, o)$, and $b - c(a, o)$ is read as $0$ when $c(a, o) > b$. When the
weights $P(a, \cdot)$ are probabilities, this is the expected total reward of the calls made while
the budget is positive.

Source: introduced here. -/
noncomputable def value (P : A → O → ℝ) (cost : A → O → ℕ+) (rew : A → O → ℝ)
    (π : List (A × O) → A) : List (A × O) → ℕ → ℝ
  | _, 0 => 0
  | h, b + 1 => ∑ o, P (π h) o *
      (rew (π h) o + value P cost rew π (h ++ [(π h, o)]) (b + 1 - cost (π h) o))
termination_by _ b => b
decreasing_by exact Nat.sub_lt (Nat.succ_pos b) (cost (π h) o).pos

/-- **Failure recursion for an adaptive policy with real outcome weights and a token budget.** Let
$A$ be a set of strategies and $O$ a finite set of outcomes; a call of the strategy $a$ has the
outcome $o$ with weight $P(a, o)$ and costs $c(a, o) \ge 1$ tokens. Each outcome of each strategy is
a success or a failure. A policy $\pi$ maps every history, a finite list of pairs of a strategy and
an outcome, to a strategy. With $b$ tokens left after the history $h$, $F_\pi(h, 0) = 1$ and, for $b
\ge 1$, $F_\pi(h, b)$ is the sum over the failures $o$ of $a = \pi(h)$ of $P(a, o) F_\pi(h', b -
c(a, o))$, where $h'$ is $h$ followed by $(a, o)$ and $b - c(a, o)$ is read as $0$ when $c(a, o) >
b$. When the weights are probabilities, this is the probability that no call made while the budget
is positive succeeds.

Source: introduced here. -/
noncomputable def failProb (P : A → O → ℝ) (cost : A → O → ℕ+) (ok : A → O → Bool)
    (π : List (A × O) → A) : List (A × O) → ℕ → ℝ
  | _, 0 => 1
  | h, b + 1 => ∑ o, P (π h) o *
      (if ok (π h) o then 0 else failProb P cost ok π (h ++ [(π h, o)]) (b + 1 - cost (π h) o))
termination_by _ b => b
decreasing_by exact Nat.sub_lt (Nat.succ_pos b) (cost (π h) o).pos

/-- **Weighted sum of the rewards of a strategy.** For real weights $P(a,o)$ and rewards $r(a,o)$ on
the finite outcome set of strategy $a$, put $\bar r_a = \sum_o P(a,o) r(a,o)$, zero for the empty
sum. This is the mean reward when the weights are probabilities.

Source: introduced here as notation. -/
noncomputable def meanReward (P : A → O → ℝ) (rew : A → O → ℝ) (a : A) : ℝ :=
  ∑ o, P a o * rew a o

/-- **Weighted sum of the token costs of a strategy.** For real weights $P(a,o)$ and token costs
$c(a,o) \ge 1$ on the finite outcome set of strategy $a$, put $\bar c_a = \sum_o P(a,o) c(a,o)$,
zero for the empty sum. This is the mean cost when the weights are probabilities.

Source: introduced here as notation. -/
noncomputable def meanCost (P : A → O → ℝ) (cost : A → O → ℕ+) (a : A) : ℝ :=
  ∑ o, P a o * (cost a o : ℕ)

/-- **Exponentially weighted sum over the failing outcomes of a strategy.** For weights $P(a, o)$ of
the outcomes $o$, in a finite set, of the strategy $a$, costs $c(a, o) \ge 1$ and a real number
$\lambda$, $w_a(\lambda)$ is the sum over the outcomes $o$ that are failures of $a$ of $P(a, o)\,
e^{\lambda c(a, o)}$: the mean of $\mathbf{1}_{\text{failure}} e^{\lambda c}$ for a call of $a$ when
the weights are probabilities.

Source: introduced here. -/
noncomputable def failWeight (P : A → O → ℝ) (cost : A → O → ℕ+) (ok : A → O → Bool) (a : A)
    (l : ℝ) : ℝ :=
  ∑ o, P a o * (if ok a o then 0 else exp (l * (cost a o : ℕ)))

/-! ### The budget recursion -/

variable {P : A → O → ℝ} {cost : A → O → ℕ+}

private lemma value_succ (rew : A → O → ℝ) (π : List (A × O) → A) (h : List (A × O)) (b : ℕ) :
    value P cost rew π h (b + 1) = ∑ o, P (π h) o *
      (rew (π h) o + value P cost rew π (h ++ [(π h, o)]) (b + 1 - cost (π h) o)) := by
  rw [value]

private lemma failProb_succ (ok : A → O → Bool) (π : List (A × O) → A) (h : List (A × O))
    (b : ℕ) : failProb P cost ok π h (b + 1) = ∑ o, P (π h) o *
      (if ok (π h) o then 0 else
        failProb P cost ok π (h ++ [(π h, o)]) (b + 1 - cost (π h) o)) := by
  rw [failProb]

-- A strategy has an outcome, so the bound `C` on the costs is at least `1`.
private lemma one_le_C (hP1 : ∀ a, ∑ o, P a o = 1) {C : ℕ} (hC : ∀ a o, (cost a o : ℕ) ≤ C)
    (a : A) : 1 ≤ C := by
  by_contra h
  have hO : IsEmpty O := ⟨fun o => h ((cost a o).pos.trans_le (hC a o))⟩
  have := hP1 a
  simp at this

-- The budget left after a call is at least `b - c`.
private lemma sub_cast_le (b c : ℕ) : ((b - c : ℕ) : ℝ) ≥ (b : ℝ) - c := by
  rcases le_total c b with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]
    simp only [Nat.cast_zero, ge_iff_le, sub_nonpos]
    exact_mod_cast h

-- The budget left after a call: either nothing, or exactly `b - c`.
private lemma left_cases (b c : ℕ) : b - c = 0 ∨ ((b - c : ℕ) : ℝ) = (b : ℝ) - c := by
  rcases le_total c b with h | h
  · exact Or.inr (by rw [Nat.cast_sub h])
  · exact Or.inl (Nat.sub_eq_zero_of_le h)

private lemma sum_mul_add (hP1 : ∀ a, ∑ o, P a o = 1) (a : A) (f g : O → ℝ) (k : ℝ) :
    ∑ o, P a o * (f o + (k - g o)) = ∑ o, P a o * f o + k - ∑ o, P a o * g o := by
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hP1 a, one_mul]
  ring

/-! ### The theorems -/

/-- **Many problems: the best reward per token.** Several strategies (prompts, models, temperatures)
can be called. A policy chooses the next strategy $a$ from the history of earlier strategies and
outcomes. Given that history, outcome $o$ in a finite set has probability $P(a,o) \ge 0$, with
$\sum_o P(a,o) = 1$. It costs $1 \le c(a,o) \le C$ tokens and gives reward $r(a,o)$. With a budget
of $b$ tokens, calls are made while the budget is positive, and the last call may exceed it. Let
$V_\pi(b)$ be the expected total reward of the policy $\pi$ after any history, let $\bar r_a$ and
$\bar c_a$ be the mean reward and the mean cost of a call of $a$, and let $\rho \ge 0$. Then:

1. if $\bar r_a \le \rho\, \bar c_a$ for every strategy $a$, then every policy has
   $V_\pi(b) \le \rho (b + C - 1)$ for every budget $b$;
2. if a strategy $a_0$ has $\bar r_{a_0} \ge \rho\, \bar c_{a_0}$, then the policy that always calls
   $a_0$ has $V(b) \ge \rho b$ for every budget $b$;
3. if there are finitely many strategies and at least one, some strategy $a_0$ has the greatest mean
   reward per mean token $\rho_0 = \bar r_{a_0} / \bar c_{a_0}$, and
   $\bar r_a \le \rho_0\, \bar c_a$ for every strategy $a$, with equality for $a_0$.

So, when $\rho_0 \ge 0$, a strategy with the greatest mean reward per mean token is optimal up to
$\rho_0 (C - 1)$, for every budget.

Source: derived here. The minimization of the expected running time of a Las Vegas algorithm by
restarts, through the expected time per success of a cutoff, is the subject of M. Luby, A. Sinclair
and D. Zuckerman, *Optimal Speedup of Las Vegas Algorithms*, Information Processing Letters 47, 1993
(not read; unverified). -/
theorem many_problems (rew : A → O → ℝ) (hP : ∀ a o, 0 ≤ P a o)
    (hP1 : ∀ a, ∑ o, P a o = 1) {C : ℕ} (hC : ∀ a o, (cost a o : ℕ) ≤ C) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((∀ a, meanReward P rew a ≤ ρ * meanCost P cost a) →
      ∀ π h (b : ℕ), value P cost rew π h b ≤ ρ * (b + C - 1)) ∧
    (∀ a₀, ρ * meanCost P cost a₀ ≤ meanReward P rew a₀ →
      ∀ h (b : ℕ), ρ * b ≤ value P cost rew (fun _ => a₀) h b) ∧
    (Finite A → Nonempty A → ∃ a₀, (∀ a, meanReward P rew a ≤
        (meanReward P rew a₀ / meanCost P cost a₀) * meanCost P cost a) ∧
      meanReward P rew a₀ = (meanReward P rew a₀ / meanCost P cost a₀) * meanCost P cost a₀) := by
  have hcost_pos : ∀ a, 0 < meanCost P cost a := fun a => by
    have : ∑ o, P a o * 1 ≤ meanCost P cost a :=
      sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (by exact_mod_cast (cost a o).pos) (hP a o)
    simp only [mul_one, hP1 a] at this
    linarith
  refine ⟨fun hρa π => ?_, fun a₀ ha₀ => ?_, fun _ hne => ?_⟩
  · -- every policy: at most `ρ (b + C - 1)`
    intro h b
    induction b using Nat.strong_induction_on generalizing h with
    | _ b ih =>
    rcases b with _ | b
    · have := one_le_C hP1 hC (π h)
      rw [value]
      have : (1 : ℝ) ≤ C := by exact_mod_cast this
      push_cast
      nlinarith
    rw [value_succ]
    have hterm : ∀ o, P (π h) o * (rew (π h) o +
        value P cost rew π (h ++ [(π h, o)]) (b + 1 - cost (π h) o)) ≤
        P (π h) o * (rew (π h) o + (ρ * (b + 1 + C - 1) - ρ * (cost (π h) o : ℕ))) := by
      intro o
      refine mul_le_mul_of_nonneg_left ((add_le_add_iff_left _).2 ?_) (hP _ o)
      have hcC := hC (π h) o
      have hcC' : ((cost (π h) o : ℕ) : ℝ) ≤ C := by exact_mod_cast hcC
      rcases left_cases (b + 1) (cost (π h) o) with h0 | hx
      · rw [h0, value]
        nlinarith
      · have hlt : b + 1 - (cost (π h) o : ℕ) < b + 1 :=
          Nat.sub_lt (Nat.succ_pos b) (cost (π h) o).pos
        have := ih _ hlt (h ++ [(π h, o)])
        rw [hx] at this
        push_cast at this ⊢
        nlinarith
    refine (sum_le_sum fun o _ => hterm o).trans ?_
    have e : ∑ o, P (π h) o * (ρ * ((cost (π h) o : ℕ) : ℝ)) = ρ * meanCost P cost (π h) := by
      rw [meanCost, mul_sum]
      exact sum_congr rfl fun o _ => by ring
    rw [sum_mul_add hP1, e]
    have := hρa (π h)
    rw [meanReward] at this
    push_cast
    linarith
  · -- always the strategy `a₀`: at least `ρ b`
    intro h b
    induction b using Nat.strong_induction_on generalizing h with
    | _ b ih =>
    rcases b with _ | b
    · simp [value]
    rw [value_succ]
    have hterm : ∀ o, P a₀ o * (rew a₀ o + (ρ * (b + 1) - ρ * (cost a₀ o : ℕ))) ≤
        P a₀ o * (rew a₀ o +
          value P cost rew (fun _ => a₀) (h ++ [(a₀, o)]) (b + 1 - cost a₀ o)) := by
      intro o
      refine mul_le_mul_of_nonneg_left ((add_le_add_iff_left _).2 ?_) (hP _ o)
      have hlt : b + 1 - (cost a₀ o : ℕ) < b + 1 := Nat.sub_lt (Nat.succ_pos b) (cost a₀ o).pos
      have h1 := ih _ hlt (h ++ [(a₀, o)])
      have h2 := sub_cast_le (b + 1) (cost a₀ o)
      have h3 := mul_le_mul_of_nonneg_left h2 hρ
      push_cast at h1 h3 ⊢
      linarith
    refine le_trans ?_ (sum_le_sum fun o _ => hterm o)
    have e : ∑ o, P a₀ o * (ρ * ((cost a₀ o : ℕ) : ℝ)) = ρ * meanCost P cost a₀ := by
      rw [meanCost, mul_sum]
      exact sum_congr rfl fun o _ => by ring
    rw [sum_mul_add hP1, e]
    rw [meanReward] at ha₀
    push_cast
    linarith
  · -- the strategy with the greatest reward per token
    obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => meanReward P rew a / meanCost P cost a
    refine ⟨a₀, fun a => ?_, ?_⟩
    · have h1 := ha₀ a
      rw [div_le_iff₀ (hcost_pos a)] at h1
      exact h1
    · rw [div_mul_cancel₀ _ (hcost_pos a₀).ne']

/-- **One problem: the best decay of the failure probability per token.** Several strategies
(prompts, models, temperatures) can be called. A policy chooses the next strategy $a$ from the
history of earlier strategies and outcomes. Given that history, outcome $o$ in a finite set has
probability $P(a,o) \ge 0$, with $\sum_o P(a,o) = 1$. It costs $1 \le c(a,o) \le C$ tokens and is a
success or a failure. With a budget of $b$ tokens, calls are made while the budget is positive, and
the last call may exceed it. Let $F_\pi(b)$ be the probability that no call of the policy $\pi$
succeeds, after any history, let $w_a(\lambda) = \mathbb{E}[1_{\text{failure}} e^{\lambda c}]$ for a
call of $a$, and let $\lambda \ge 0$. Then:

1. if $w_a(\lambda) \ge 1$ for every strategy $a$, then every policy has
   $F_\pi(b) \ge e^{-\lambda (b + C - 1)}$ for every budget $b$;
2. if a strategy $a_0$ has $w_{a_0}(\lambda) \le 1$, then the policy that always calls $a_0$ has
   $F(b) \le e^{-\lambda b}$ for every budget $b$;
3. $w_a$ is nondecreasing for every strategy $a$;
4. if all calls of $a$ cost the same number $c$ of tokens and fail with probability $q > 0$, then
   $w_a(-\log q / c) = 1$; the argument is zero when $q = 1$;
5. if a call of $a$ fails with probability $q$, $0 < q < 1$, then $w_a(\lambda) = 1$ has exactly one
   solution $\lambda_a > 0$.

So if $w_a(\lambda) \ge 1$ for every strategy $a$ and $w_{a_0}(\lambda) = 1$ for one strategy $a_0$,
always calling $a_0$ fails with probability at most $e^{-\lambda b}$, and no policy fails with
probability below $e^{-\lambda (b + C - 1)}$.

Source: derived here. The minimization of the expected running time of a Las Vegas algorithm by
restarts, through the expected time per success of a cutoff, is the subject of M. Luby, A. Sinclair
and D. Zuckerman, *Optimal Speedup of Las Vegas Algorithms*, Information Processing Letters 47, 1993
(not read; unverified). -/
theorem one_problem (ok : A → O → Bool) (hP : ∀ a o, 0 ≤ P a o) (hP1 : ∀ a, ∑ o, P a o = 1)
    {C : ℕ} (hC : ∀ a o, (cost a o : ℕ) ≤ C) {l : ℝ} (hl : 0 ≤ l) :
    ((∀ a, 1 ≤ failWeight P cost ok a l) →
      ∀ π h (b : ℕ), exp (-(l * (b + C - 1))) ≤ failProb P cost ok π h b) ∧
    (∀ a₀, failWeight P cost ok a₀ l ≤ 1 →
      ∀ h (b : ℕ), failProb P cost ok (fun _ => a₀) h b ≤ exp (-(l * b))) ∧
    (∀ a m, m ≤ l → failWeight P cost ok a m ≤ failWeight P cost ok a l) ∧
    (∀ a (c : ℕ+), (∀ o, cost a o = c) → 0 < ∑ o, P a o * (if ok a o then 0 else 1) →
      failWeight P cost ok a (-log (∑ o, P a o * (if ok a o then 0 else 1)) / (c : ℕ)) = 1) ∧
    (∀ a, 0 < ∑ o, P a o * (if ok a o then 0 else 1) →
      ∑ o, P a o * (if ok a o then 0 else 1) < 1 → ∃! m, 0 < m ∧ failWeight P cost ok a m = 1) := by
  -- the sum of the terms `P o (if ok then 0 else exp(l c) K)` is `K` times the weight
  have hsum : ∀ a K, ∑ o, P a o * (if ok a o then 0 else exp (l * (cost a o : ℕ)) * K) =
      K * failWeight P cost ok a l := fun a K => by
    rw [failWeight, mul_sum]
    refine sum_congr rfl fun o _ => ?_
    split_ifs <;> ring
  refine ⟨fun hw π => ?_, fun a₀ hw => ?_, fun a m hm => ?_, fun a c hc hq => ?_,
    fun a hq0 hq1 => ?_⟩
  · -- every policy: at least `exp(-l (b + C - 1))`
    intro h b
    induction b using Nat.strong_induction_on generalizing h with
    | _ b ih =>
    rcases b with _ | b
    · have := one_le_C hP1 hC (π h)
      have : (1 : ℝ) ≤ C := by exact_mod_cast this
      rw [failProb, exp_le_one_iff]
      push_cast
      nlinarith
    rw [failProb_succ]
    set K := exp (-(l * ((b + 1 : ℕ) + C - 1)))
    have hterm : ∀ o, P (π h) o * (if ok (π h) o then 0 else
        exp (l * (cost (π h) o : ℕ)) * K) ≤ P (π h) o * (if ok (π h) o then 0 else
          failProb P cost ok π (h ++ [(π h, o)]) (b + 1 - cost (π h) o)) := by
      intro o
      refine mul_le_mul_of_nonneg_left ?_ (hP _ o)
      split_ifs
      · exact le_rfl
      have hcC' : ((cost (π h) o : ℕ) : ℝ) ≤ C := by exact_mod_cast hC (π h) o
      rw [← exp_add]
      rcases left_cases (b + 1) (cost (π h) o) with h0 | hx
      · rw [h0, failProb, exp_le_one_iff]
        push_cast
        nlinarith
      · have hlt : b + 1 - (cost (π h) o : ℕ) < b + 1 :=
          Nat.sub_lt (Nat.succ_pos b) (cost (π h) o).pos
        refine le_trans (le_of_eq ?_) (ih _ hlt (h ++ [(π h, o)]))
        rw [hx]
        congr 1
        push_cast
        ring
    refine le_trans ?_ (sum_le_sum fun o _ => hterm o)
    rw [hsum]
    have := hw (π h)
    have hK : 0 ≤ K := (exp_pos _).le
    nlinarith
  · -- always the strategy `a₀`: at most `exp(-l b)`
    intro h b
    induction b using Nat.strong_induction_on generalizing h with
    | _ b ih =>
    rcases b with _ | b
    · simp [failProb]
    rw [failProb_succ]
    set K := exp (-(l * ((b + 1 : ℕ) : ℝ)))
    have hterm : ∀ o, P a₀ o * (if ok a₀ o then 0 else
        failProb P cost ok (fun _ => a₀) (h ++ [(a₀, o)]) (b + 1 - cost a₀ o)) ≤
          P a₀ o * (if ok a₀ o then 0 else exp (l * (cost a₀ o : ℕ)) * K) := by
      intro o
      refine mul_le_mul_of_nonneg_left ?_ (hP _ o)
      split_ifs
      · exact le_rfl
      have hlt : b + 1 - (cost a₀ o : ℕ) < b + 1 := Nat.sub_lt (Nat.succ_pos b) (cost a₀ o).pos
      refine (ih _ hlt (h ++ [(a₀, o)])).trans ?_
      rw [← exp_add, exp_le_exp]
      have h2 := mul_le_mul_of_nonneg_left (sub_cast_le (b + 1) (cost a₀ o)) hl
      push_cast at h2 ⊢
      linarith
    refine (sum_le_sum fun o _ => hterm o).trans ?_
    rw [hsum]
    have hK : 0 ≤ K := (exp_pos _).le
    nlinarith
  · -- the weight increases with the rate
    refine sum_le_sum fun o _ => mul_le_mul_of_nonneg_left ?_ (hP a o)
    split_ifs
    · exact le_rfl
    · exact exp_le_exp.2 (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))
  · -- all calls of the strategy cost the same
    set q := ∑ o, P a o * (if ok a o then 0 else 1)
    have hc0 : ((c : ℕ) : ℝ) ≠ 0 := by exact_mod_cast c.pos.ne'
    have e : ∀ o, P a o * (if ok a o then 0 else exp (-log q / (c : ℕ) * (cost a o : ℕ))) =
        P a o * (if ok a o then 0 else 1) * q⁻¹ := fun o => by
      rw [hc o, div_mul_cancel₀ _ hc0, exp_neg, exp_log hq]
      split_ifs <;> ring
    rw [failWeight]
    simp_rw [e]
    rw [← sum_mul, mul_inv_cancel₀ hq.ne']
  · -- the rate of one strategy exists and is unique
    obtain ⟨o₁, -, ho₁⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
      (g := fun o => P a o * (if ok a o then 0 else 1)) (by simpa using hq0)
    have hfail : ok a o₁ = false := by
      by_contra h
      rw [Bool.not_eq_false] at h
      simp [h] at ho₁
    have hp₁ : 0 < P a o₁ := by simpa [hfail] using ho₁
    have hg0 : failWeight P cost ok a 0 < 1 := by simpa [failWeight] using hq1
    -- strictly increasing
    have hmono : StrictMono (failWeight P cost ok a) := fun m₁ m₂ h12 =>
      sum_lt_sum (fun o _ => mul_le_mul_of_nonneg_left (by
          split_ifs
          · exact le_rfl
          · exact exp_le_exp.2 (mul_le_mul_of_nonneg_right h12.le (Nat.cast_nonneg _))) (hP a o))
        ⟨o₁, mem_univ _, mul_lt_mul_of_pos_left (by
          simp only [hfail, Bool.false_eq_true, ite_false]
          exact exp_lt_exp.2 (mul_lt_mul_of_pos_right h12 (by exact_mod_cast (cost a o₁).pos)))
          hp₁⟩
    have hcont : Continuous (failWeight P cost ok a) := by
      unfold failWeight
      refine continuous_finsetSum _ fun o _ => continuous_const.mul ?_
      split_ifs
      · exact continuous_const
      · fun_prop
    -- a large rate gives a weight at least `1`
    set M := -log (P a o₁)
    have hM0 : 0 ≤ M := by
      have : P a o₁ ≤ 1 := (hP1 a) ▸ single_le_sum (fun o _ => hP a o) (mem_univ o₁)
      exact neg_nonneg.2 (log_nonpos hp₁.le this)
    have hgM : 1 ≤ failWeight P cost ok a M := by
      refine le_trans ?_ (single_le_sum (f := fun o => P a o * (if ok a o then 0 else
        exp (M * (cost a o : ℕ)))) (fun o _ => mul_nonneg (hP a o) (by split_ifs <;> positivity))
        (mem_univ o₁))
      simp only [hfail, Bool.false_eq_true, ite_false]
      calc (1 : ℝ) = P a o₁ * exp M := by rw [exp_neg, exp_log hp₁, mul_inv_cancel₀ hp₁.ne']
        _ ≤ P a o₁ * exp (M * (cost a o₁ : ℕ)) := mul_le_mul_of_nonneg_left (exp_le_exp.2
            (le_mul_of_one_le_right hM0 (by exact_mod_cast (cost a o₁).pos))) hp₁.le
    obtain ⟨m, hm, hgm⟩ := intermediate_value_Icc hM0 hcont.continuousOn ⟨hg0.le, hgM⟩
    refine ⟨m, ⟨lt_of_le_of_ne hm.1 fun h => by rw [← h] at hgm; linarith, hgm⟩,
      fun m' ⟨_, hm'⟩ => hmono.injective (hm'.trans hgm.symm)⟩

/-- **The strategy with the greatest mean reward per mean token and the strategy whose failure
probability decreases fastest per token can differ.** Two strategies: the first succeeds with
probability $9/10$ and costs $10$ tokens, the second succeeds with probability $1/10$ and costs $1$
token, and the reward of a call is $1$ for a success and $0$ for a failure. Then the mean rewards
per mean token are $9/100$ and $1/10$, while $\lambda_1 = (\log 10) / 10$ and
$\lambda_2 = \log(10/9)$ solve $\mathbb{E}[1_{\text{failure}} e^{\lambda c}] = 1$ for the two
strategies, with $\lambda_2 < \lambda_1$. So the cheap strategy has the greater mean reward per
mean token, and the expensive one the greater rate.

Source: derived here. -/
theorem cheap_or_expensive :
    let P : Fin 2 → Bool → ℝ := ![fun o => if o then 9 / 10 else 1 / 10,
      fun o => if o then 1 / 10 else 9 / 10]
    let cost : Fin 2 → Bool → ℕ+ := ![fun _ => 10, fun _ => 1]
    let rew : Fin 2 → Bool → ℝ := fun _ o => if o then 1 else 0
    let ok : Fin 2 → Bool → Bool := fun _ o => o
    meanReward P rew 0 / meanCost P cost 0 = 9 / 100 ∧
      meanReward P rew 1 / meanCost P cost 1 = 1 / 10 ∧
      failWeight P cost ok 0 (log 10 / 10) = 1 ∧ failWeight P cost ok 1 (log (10 / 9)) = 1 ∧
      log (10 / 9) < log 10 / 10 := by
  intro P cost rew ok
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [meanReward, meanCost, P, cost, rew]
  · norm_num [meanReward, meanCost, P, cost, rew]
  · norm_num [failWeight, Fintype.sum_bool, P, cost, ok, exp_log]
  · norm_num [failWeight, Fintype.sum_bool, P, cost, ok, exp_log]
  · have h1 : log ((10 / 9 : ℝ) ^ 10) < log 10 := log_lt_log (by positivity) (by norm_num)
    rw [log_pow] at h1
    push_cast at h1
    rw [lt_div_iff₀ (by norm_num)]
    linarith

end Cslib.MachineLearning.VerifiableRewards.TokenBudget
