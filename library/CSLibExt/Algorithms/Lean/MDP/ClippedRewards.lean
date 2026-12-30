/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import CSLibExt.Algorithms.Lean.MDP.OptimalPolicySets

/-!
# What clipped rewards can cost

In the training of V. Mnih et al., *Human-level control through deep reinforcement learning*, Nature
518 (2015), 529–533, Methods, section *Training details* (not read; unverified), rewards are cut to
$[-1, 1]$. For rewards that are zero or at least one this is a cut at one: every prize then counts
as one. Take a policy that is optimal, or nearly optimal, for the cut rewards. How much of the
optimum for the true rewards can it lose?

**Setting.** A Markov decision process with finite sets of states and actions, the actions nonempty,
transition probabilities $P(s, a, s')$ and a discount $0 \le \gamma < 1$. The reward $r(s, a)$ is a
function of the state and the action, and the cut rewards are computed from it, with the same
transitions. Values $V^\pi$ of stationary stochastic policies $\pi$ and the optimal value $V^*$ are
defined by their Bellman equations; $\tilde V^\pi$ and $\tilde V^*$ are the values for other rewards
$\tilde r$.

* `rewardedBy`, `cutAtOne`, `cutBoth`: the process with other rewards, with the rewards cut at one,
  and with the rewards cut to $[-1, 1]$.
* `share_kept`: for $c \, r \le \tilde r \le r$ and $\beta \ge 0$, a policy with
  $\tilde V^\pi(s) \ge \beta \tilde V^*(s)$ in a state has $V^\pi(s) \ge \beta c V^*(s)$ there.
* `cut_at_one`: for rewards in $[0, M]$ with $M \ge 1$ and $\beta \ge 0$, a policy with at least
  $\beta$ times the optimal value for the rewards cut at one in a state keeps at least $\beta / M$
  times the optimal value there; rewards at most $1$ are not changed.
* `twoRoutes`, `twoRoutes_stochastic`: a sure prize $1$ against a prize $M$ reached with probability
  $p$, for $0 \le p \le 1$.
* `two_routes`: the values at the start in that process, for $0 \le \gamma < 1$; for $M \ge 1$,
  $0 < \gamma$ and $p < 1$, every policy that is optimal at the start for the cut rewards gets
  exactly the share $1 / \max(1, p M)$ of the optimal value there.
* `no_better_share`: for every $M \ge 1$, $0 < \gamma < 1$ and $c > 1/M$, a process with rewards in
  $[0, M]$ in which every policy that is optimal at the start for the cut rewards gets less than $c$
  times the optimal value there, and such a policy exists.
* `prizes_counted`: for rewards that are $0$ or at least $1$, the cut reward is $1$ at the pairs
  with a prize and $0$ elsewhere, whatever the size of the prizes.
* `prizeThenLoss`, `prizeThenLoss_stochastic`: a reward $1$ followed by a reward $-K$ on one route,
  for real $K$.
* `losses_not_kept`: in that process, for $K \ge 1$ and $0 < \gamma < 1$, every policy that is
  optimal at the start for the rewards cut to $[-1, 1]$ has the value $\gamma (1 - \gamma K)$ there,
  while the optimal value there is $\max(0, \gamma (1 - \gamma K))$; for every real $N$ there is a
  loss $K' \ge 1$ with $\gamma K' \ge 1$ and $\gamma (1 - \gamma K') < N$.

**Reading.** For $c \, r \le \tilde r \le r$ and $\beta \ge 0$, a policy with at least $\beta$ times
the optimal value for $\tilde r$ in a state keeps at least $\beta c$ times the optimal value for $r$
in that state. For rewards in $[0, M]$ with $M \ge 1$, a policy that is optimal for the rewards cut
at one keeps at least one part in $M$ of the optimal value in every state, and for every $M \ge 1$,
$0 < \gamma < 1$ and every $c > 1/M$ there is a process in which every policy that is optimal at the
start for the cut rewards gets less than the share $c$ of the optimum there. When every reward is
$0$ or at least $1$, cutting replaces each prize by $1$, whatever its size; this formalizes an
observation of H. van Hasselt, A. Guez, M. Hessel, V. Mnih and D. Silver, *Learning values across
many orders of magnitude*, NIPS 2016 (arXiv:1602.07714), Section 1 (not read; unverified). With
losses no such guarantee holds: for fixed $0 < \gamma < 1$ and any real $N < 0$, there is a loss $K
\ge 1$ after the prize with $\gamma K \ge 1$ such that the optimal value at the start is $0$, while
every policy that is optimal there for the rewards cut to $[-1, 1]$ has value $\gamma (1 - \gamma K)
< N$.

**Not claimed:** rewards that are random given the state and the action and cut afterwards, or what
cutting does to the speed of learning.

## References

* V. Mnih et al., *Human-level control through deep reinforcement learning*, Nature 518 (2015),
  529–533, Methods, section *Training details* (not read; unverified), for the rewards cut to $[-1,
  1]$.
* H. van Hasselt, A. Guez, M. Hessel, V. Mnih and D. Silver, *Learning values across many orders of
  magnitude*, NIPS 2016 (arXiv:1602.07714), Section 1 (not read; unverified), for what rewards cut
  at one count.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.ClippedRewards

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- **The process with other rewards.** For a Markov decision process and real rewards
$\tilde r(s, a)$, the process with the same states, actions and transition values and the rewards
$\tilde r(s, a)$; another name for `OptimalPolicySets.withReward`.

Source: introduced here. -/
abbrev rewardedBy (M : MDP S A ℝ) (r : S → A → ℝ) : MDP S A ℝ :=
  OptimalPolicySets.withReward M r

/-- **Rewards cut at one.** For a Markov decision process with real rewards $r(s, a)$, the process
with the same transition values and the rewards $\min(r(s, a), 1)$.

Source: for rewards equal to zero or at least one this agrees with sign clipping, in which positive
rewards become $1$ and negative rewards $-1$, as in the reward clipping of V. Mnih et al.,
*Human-level control through deep reinforcement learning*, Nature 518 (2015), 529–533, Methods,
section *Training details* (not read; unverified). Introduced here: the cut at one alone, for
rewards of any sign, which leaves all rewards below $1$ unchanged. -/
def cutAtOne (M : MDP S A ℝ) : MDP S A ℝ :=
  rewardedBy M fun s a => min (M.reward s a) 1

/-- **Rewards cut to $[-1, 1]$.** For a Markov decision process with real rewards $r(s, a)$, the
process with the same transition values and the rewards $\max(-1, \min(r(s, a), 1))$.

Source: for rewards equal to zero or of absolute value at least one this agrees with sign clipping,
in which positive rewards become $1$ and negative rewards $-1$, as in the reward clipping of V. Mnih
et al., *Human-level control through deep reinforcement learning*, Nature 518 (2015), 529–533,
Methods, section *Training details* (not read; unverified). Introduced here: the cut for all
rewards, which leaves those between $-1$ and $1$ unchanged. -/
def cutBoth (M : MDP S A ℝ) : MDP S A ℝ :=
  rewardedBy M fun s a => max (-1) (min (M.reward s a) 1)

omit [Nonempty A] in
-- For fixed transitions, the value of a stochastic policy is monotone in the reward.
private theorem stochValue_rewardedBy_mono {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {r₁ r₂ : S → A → ℝ} (h : ∀ s a, r₁ s a ≤ r₂ s a)
    (π : StochasticPolicy S A) :
    stochValue (rewardedBy M r₁) γ hM hγ0 hγ1 π ≤ stochValue (rewardedBy M r₂) γ hM hγ0 hγ1 π :=
  mrpValue_mono (policyKernel_mem hM π) hγ0 hγ1 fun s =>
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h s a) (π.prob_nonneg s a)

omit [Nonempty A] in
-- Multiplying the reward by `c` multiplies the value of every stochastic policy by `c`.
private theorem stochValue_rewardedBy_smul {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (c : ℝ) (π : StochasticPolicy S A) :
    stochValue (rewardedBy M fun s a => c * M.reward s a) γ hM hγ0 hγ1 π =
      c • stochValue M γ hM hγ0 hγ1 π := by
  change mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1
      (policyReward (rewardedBy M fun s a => c * M.reward s a) π) =
    c • mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1 (policyReward M π)
  rw [← mrpValue_smul]
  congr 1
  funext s
  simp only [policyReward, rewardedBy, OptimalPolicySets.withReward, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- **For a finite process with transition probabilities, $0 \le \gamma < 1$ and rewards $\tilde r$
with $c \, r \le \tilde r \le r$ at every pair, a stationary stochastic policy whose value for
$\tilde r$ in a state is at least $\beta \ge 0$ times the optimal value for $\tilde r$ in that state
has a value for $r$ at least $\beta c$ times the optimal value for $r$ in that state.** Let a Markov
decision process have finite sets of states $S$ and actions $A$, the actions nonempty, real rewards
$r(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$,
and let $0 \le \gamma < 1$. For a stationary stochastic policy $\pi$, the value $V^\pi$ is the
solution of $V^\pi(s) = \sum_a \pi(a \mid s) (r(s, a) + \gamma \sum_{s'} P(s, a, s') V^\pi(s'))$,
and the optimal value $V^*$ is the solution of
$V^*(s) = \max_a (r(s, a) + \gamma \sum_{s'} P(s, a, s') V^*(s'))$. Write $\tilde V^\pi$ and
$\tilde V^*$ for the same values with rewards $\tilde r(s, a)$ and the same transitions. Let $c$ be
real, let $c \, r(s, a) \le \tilde r(s, a) \le r(s, a)$ for all $s$ and $a$, and let $\beta \ge 0$.
If $\tilde V^\pi(s) \ge \beta \tilde V^*(s)$ in a state $s$, then $V^\pi(s) \ge \beta c V^*(s)$.

Source: derived here. -/
theorem share_kept {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {r : S → A → ℝ} {c β : ℝ} (hr : ∀ s a, c * M.reward s a ≤ r s a ∧ r s a ≤ M.reward s a)
    (hβ : 0 ≤ β) (π : StochasticPolicy S A) (s : S)
    (hπ : β * optimalValue (rewardedBy M r) γ hM hγ0 hγ1 s ≤
      stochValue (rewardedBy M r) γ hM hγ0 hγ1 π s) :
    β * c * optimalValue M γ hM hγ0 hγ1 s ≤ stochValue M γ hM hγ0 hγ1 π s := by
  classical
  set g := greedy M γ (optimalValue M γ hM hγ0 hγ1)
  have hV : stochValue M γ hM hγ0 hγ1 (StochasticPolicy.ofDet g) = optimalValue M γ hM hγ0 hγ1 :=
    (stochValue_ofDet hM hγ0 hγ1 g).trans (policyValue_greedy hM hγ0 hγ1)
  have h1 : c * stochValue M γ hM hγ0 hγ1 (StochasticPolicy.ofDet g) s ≤
      stochValue (rewardedBy M r) γ hM hγ0 hγ1 (StochasticPolicy.ofDet g) s := by
    have h := stochValue_rewardedBy_mono hM hγ0 hγ1 (r₁ := fun s a => c * M.reward s a)
      (r₂ := r) (fun s a => (hr s a).1) (StochasticPolicy.ofDet g) s
    rwa [stochValue_rewardedBy_smul] at h
  have h2 : stochValue (rewardedBy M r) γ hM hγ0 hγ1 (StochasticPolicy.ofDet g) s ≤
      optimalValue (rewardedBy M r) γ hM hγ0 hγ1 s :=
    stochValue_le_optimalValue (M := rewardedBy M r) hM hγ0 hγ1 _ s
  have h3 : stochValue (rewardedBy M r) γ hM hγ0 hγ1 π s ≤ stochValue M γ hM hγ0 hγ1 π s :=
    stochValue_rewardedBy_mono hM hγ0 hγ1 (r₂ := M.reward) (fun s a => (hr s a).2) π s
  calc β * c * optimalValue M γ hM hγ0 hγ1 s
      = β * (c * stochValue M γ hM hγ0 hγ1 (StochasticPolicy.ofDet g) s) := by rw [hV]; ring
    _ ≤ β * stochValue (rewardedBy M r) γ hM hγ0 hγ1 (StochasticPolicy.ofDet g) s :=
        mul_le_mul_of_nonneg_left h1 hβ
    _ ≤ β * optimalValue (rewardedBy M r) γ hM hγ0 hγ1 s := mul_le_mul_of_nonneg_left h2 hβ
    _ ≤ stochValue (rewardedBy M r) γ hM hγ0 hγ1 π s := hπ
    _ ≤ stochValue M γ hM hγ0 hγ1 π s := h3

/-- **For a finite process with transition probabilities, $0 \le \gamma < 1$ and rewards in $[0, M]$
with $M \ge 1$, a stationary stochastic policy whose value for the rewards cut at one is at least
$\beta \ge 0$ times the optimal value for the cut rewards in a state has a value at least
$\beta / M$ times the optimal value in that state; rewards at most $1$ are not changed by the cut.**
Let a Markov decision process have finite sets of states $S$ and actions $A$, the actions nonempty,
real rewards $r(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to
$1$ over $s'$, and let $0 \le \gamma < 1$. For a stationary stochastic policy $\pi$, the value
$V^\pi$ is the solution of
$V^\pi(s) = \sum_a \pi(a \mid s) (r(s, a) + \gamma \sum_{s'} P(s, a, s') V^\pi(s'))$, and the
optimal value $V^*$ is the solution of
$V^*(s) = \max_a (r(s, a) + \gamma \sum_{s'} P(s, a, s') V^*(s'))$. Let $0 \le r(s, a) \le M$ for
all $s$ and $a$, with $M \ge 1$, and write $\tilde V^\pi$ and $\tilde V^*$ for the values with the
rewards $\min(r(s, a), 1)$.

1. If $\beta \ge 0$ and $\tilde V^\pi(s) \ge \beta \tilde V^*(s)$ in a state $s$, then
   $V^\pi(s) \ge (\beta / M) V^*(s)$.
2. If $r(s, a) \le 1$ for all $s$ and $a$, the rewards cut at one are the rewards $r$.

Source: derived here. -/
theorem cut_at_one {M : MDP S A ℝ} {γ B : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hB : 1 ≤ B) (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ B) :
    (∀ (β : ℝ) (π : StochasticPolicy S A) (s : S), 0 ≤ β →
      β * optimalValue (cutAtOne M) γ hM hγ0 hγ1 s ≤ stochValue (cutAtOne M) γ hM hγ0 hγ1 π s →
      β / B * optimalValue M γ hM hγ0 hγ1 s ≤ stochValue M γ hM hγ0 hγ1 π s) ∧
    ((∀ s a, M.reward s a ≤ 1) → cutAtOne M = M) := by
  have hB0 : 0 < B := by linarith
  refine ⟨fun β π s hβ hπ => ?_, fun h => ?_⟩
  · have hr' : ∀ s a, 1 / B * M.reward s a ≤ min (M.reward s a) 1 ∧
        min (M.reward s a) 1 ≤ M.reward s a := fun s a => by
      obtain ⟨h0, h1⟩ := hr s a
      refine ⟨le_min ?_ ?_, min_le_left _ _⟩
      · have : 1 / B ≤ 1 := by rw [div_le_one hB0]; exact hB
        nlinarith
      · rw [div_mul_eq_mul_div, one_mul, div_le_one hB0]
        exact h1
    have := share_kept hM hγ0 hγ1 hr' hβ π s hπ
    calc β / B * optimalValue M γ hM hγ0 hγ1 s
        = β * (1 / B) * optimalValue M γ hM hγ0 hγ1 s := by ring
      _ ≤ stochValue M γ hM hγ0 hγ1 π s := this
  · obtain ⟨r, P⟩ := M
    simp only [cutAtOne, rewardedBy, OptimalPolicySets.withReward, MDP.mk.injEq, and_true]
    funext s a
    exact min_eq_left (h s a)

/-- **A process with two routes, the second with transition weights $p$ and $1-p$ for real $p$.**
For real numbers $M$ and $p$, the process with states $0, 1, 2, 3$ and actions $0, 1$ in which the
reward is $1$ in state $1$, $M$ in state $2$ and $0$ in states $0$ and $3$, for both actions; from
state $0$, action $0$ leads to state $1$ and action $1$ leads to state $2$ with probability $p$ and
to state $3$ with probability $1 - p$; from states $1$, $2$ and $3$ both actions lead back to state
$0$; for a $p$ outside $[0, 1]$ these are transition values.

Source: introduced here. -/
def twoRoutes (B p : ℝ) : MDP (Fin 4) (Fin 2) ℝ where
  reward s _ := ![0, 1, B, 0] s
  prob s a s' :=
    if s = 0 then
      if a = 0 then (if s' = 1 then 1 else 0)
      else (if s' = 2 then p else if s' = 3 then 1 - p else 0)
    else (if s' = 0 then 1 else 0)

/-- **For $0 \le p \le 1$, the two-route process with transition weights $p$ and $1-p$ on the second
route has transition probabilities.** For a real prize $M$ and $0 \le p \le 1$, its transition
values are nonnegative and sum to $1$ from every state and action.

Source: derived here. -/
theorem twoRoutes_stochastic (B : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoRoutes B p).Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · simp only [twoRoutes]
    split_ifs <;> linarith
  · fin_cases s <;> fin_cases a <;> simp [twoRoutes, Fin.sum_univ_four]

-- The largest of the values of two actions.
private theorem sup'_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  refine le_antisymm (Finset.sup'_le _ _ fun b _ => ?_)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
  fin_cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

-- The probabilities of the two actions add up to one.
private theorem prob_add {T : Type*} (π : StochasticPolicy T (Fin 2)) (s : T) :
    π.prob s 0 + π.prob s 1 = 1 := by
  have h := π.sum_prob s
  rwa [Fin.sum_univ_two] at h

omit [Nonempty A] in
-- Equal processes give equal values.
private theorem stochValue_congr {M₁ M₂ : MDP S A ℝ} (h : M₁ = M₂) (h₁ : M₁.Stochastic)
    (h₂ : M₂.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : StochasticPolicy S A) :
    stochValue M₁ γ h₁ hγ0 hγ1 π = stochValue M₂ γ h₂ hγ0 hγ1 π := by
  subst h
  rfl

omit [DecidableEq S] in
-- Equal processes give equal optimal values.
private theorem optimalValue_congr {M₁ M₂ : MDP S A ℝ} (h : M₁ = M₂) (h₁ : M₁.Stochastic)
    (h₂ : M₂.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optimalValue M₁ γ h₁ hγ0 hγ1 = optimalValue M₂ γ h₂ hγ0 hγ1 := by
  subst h
  rfl

-- The value at the start of a stochastic policy in the process with two routes.
private theorem twoRoutes_value {B p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (π : StochasticPolicy (Fin 4) (Fin 2)) :
    stochValue (twoRoutes B p) γ (twoRoutes_stochastic B hp0 hp1) hγ0 hγ1 π 0 =
      γ * (π.prob 0 0 + π.prob 0 1 * (p * B)) / (1 - γ ^ 2) := by
  have hd : 1 - γ ^ 2 ≠ 0 := by nlinarith
  obtain ⟨x, hx⟩ : ∃ x, x = γ * (π.prob 0 0 + π.prob 0 1 * (p * B)) / (1 - γ ^ 2) := ⟨_, rfl⟩
  have hx' : x * (1 - γ ^ 2) = γ * (π.prob 0 0 + π.prob 0 1 * (p * B)) := by
    rw [hx]
    field_simp
  have h := eq_stochValue (twoRoutes_stochastic B hp0 hp1) hγ0 hγ1 π
    (V := ![x, 1 + γ * x, B + γ * x, γ * x]) (fun s => by
      fin_cases s
      · simp [qValue, twoRoutes, Fin.sum_univ_four]
        linear_combination hx' - γ ^ 2 * x * prob_add π 0
      · simp [qValue, twoRoutes]
        linear_combination -(1 + γ * x) * prob_add π 1
      · simp [qValue, twoRoutes]
        linear_combination -(B + γ * x) * prob_add π 2
      · simp [qValue, twoRoutes]
        linear_combination -(γ * x) * prob_add π 3)
  rw [← h, ← hx]
  rfl

-- The optimal value at the start of the process with two routes.
private theorem twoRoutes_optimal {B p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) :
    optimalValue (twoRoutes B p) γ (twoRoutes_stochastic B hp0 hp1) hγ0 hγ1 0 =
      γ * max 1 (p * B) / (1 - γ ^ 2) := by
  have hd : 0 < 1 - γ ^ 2 := by nlinarith
  obtain ⟨y, hy⟩ : ∃ y, y = γ * max 1 (p * B) / (1 - γ ^ 2) := ⟨_, rfl⟩
  have hy' : y * (1 - γ ^ 2) = γ * max 1 (p * B) := by
    rw [hy]
    field_simp
  have h := eq_optimalValue_of_bellman_eq (twoRoutes_stochastic B hp0 hp1) hγ0 hγ1
    (V := ![y, 1 + γ * y, B + γ * y, γ * y]) (by
      funext s
      simp only [bellman, sup'_fin_two]
      fin_cases s
      · simp only [qValue, twoRoutes, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
          Fin.zero_eta, Matrix.cons_val_zero, ↓reduceIte, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, Matrix.cons_val_one, zero_add, one_ne_zero,
          Fin.sum_univ_four, Fin.reduceEq, add_zero, Matrix.cons_val]
        rcases le_total 1 (p * B) with hm | hm
        · rw [max_eq_right hm] at hy'
          rw [max_eq_right (by nlinarith)]
          linear_combination -hy'
        · rw [max_eq_left hm] at hy'
          rw [max_eq_left (by nlinarith)]
          linear_combination -hy'
      all_goals simp [qValue, twoRoutes])
  rw [← h, ← hy]
  rfl

-- With prizes of size at least one, the cut process has the prize `1` on the long route.
private theorem cutAtOne_twoRoutes {B p : ℝ} (hB : 1 ≤ B) :
    cutAtOne (twoRoutes B p) = twoRoutes 1 p := by
  simp only [cutAtOne, rewardedBy, OptimalPolicySets.withReward, twoRoutes, MDP.mk.injEq, and_true]
  funext s a
  fin_cases s <;> simp [hB]

/-- **In the process with a sure prize $1$ and a prize $M$ reached with probability $p$, for
$0 \le p \le 1$ and $0 \le \gamma < 1$, the values at the start are
$\gamma (\pi(0 \mid 0) + \pi(1 \mid 0) p M) / (1 - \gamma^2)$ and, for the optimum,
$\gamma \max(1, p M) / (1 - \gamma^2)$; for $M \ge 1$ cutting the rewards at one gives the same
process with $M = 1$, and for $M \ge 1$, $\gamma > 0$ and $p < 1$ every stationary stochastic policy
that is optimal at the start for the cut rewards gets exactly the share $1 / \max(1, p M)$ of the
optimal value there.** Consider the process with states $0, 1, 2, 3$ and actions $0, 1$ in which the
reward is $1$ in state $1$, $M$ in state $2$ and $0$ in states $0$ and $3$, for both actions; from
state $0$, action $0$ leads to state $1$ and action $1$ leads to state $2$ with probability $p$ and
to state $3$ with probability $1 - p$; from states $1$, $2$ and $3$ both actions lead back to state
$0$, with $0 \le p \le 1$ and $0 \le \gamma < 1$. Write $V^\pi$ and $V^*$ for the values of a
stationary stochastic policy $\pi$ and the optimal value, defined by their Bellman equations, and
$\tilde V^\pi$, $\tilde V^*$ for the same values with the rewards cut at one.

1. $V^\pi(0) = \gamma (\pi(0 \mid 0) + \pi(1 \mid 0) p M) / (1 - \gamma^2)$ for every $\pi$.
2. $V^*(0) = \gamma \max(1, p M) / (1 - \gamma^2)$.
3. If $M \ge 1$, cutting the rewards at one gives the same process with $M = 1$.
4. If $M \ge 1$, $\gamma > 0$ and $p < 1$, every $\pi$ with $\tilde V^\pi(0) = \tilde V^*(0)$ has
   $V^\pi(0) \max(1, p M) = V^*(0)$.

Source: derived here. -/
theorem two_routes {B p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∀ π : StochasticPolicy (Fin 4) (Fin 2),
      stochValue (twoRoutes B p) γ (twoRoutes_stochastic B hp0 hp1) hγ0 hγ1 π 0 =
        γ * (π.prob 0 0 + π.prob 0 1 * (p * B)) / (1 - γ ^ 2)) ∧
    optimalValue (twoRoutes B p) γ (twoRoutes_stochastic B hp0 hp1) hγ0 hγ1 0 =
      γ * max 1 (p * B) / (1 - γ ^ 2) ∧
    (1 ≤ B → cutAtOne (twoRoutes B p) = twoRoutes 1 p) ∧
    (1 ≤ B → 0 < γ → p < 1 → ∀ π : StochasticPolicy (Fin 4) (Fin 2),
      stochValue (cutAtOne (twoRoutes B p)) γ (twoRoutes_stochastic B hp0 hp1) hγ0 hγ1 π 0 =
        optimalValue (cutAtOne (twoRoutes B p)) γ (twoRoutes_stochastic B hp0 hp1) hγ0 hγ1 0 →
      stochValue (twoRoutes B p) γ (twoRoutes_stochastic B hp0 hp1) hγ0 hγ1 π 0 * max 1 (p * B) =
        optimalValue (twoRoutes B p) γ (twoRoutes_stochastic B hp0 hp1) hγ0 hγ1 0) := by
  refine ⟨twoRoutes_value hp0 hp1 hγ0 hγ1, twoRoutes_optimal hp0 hp1 hγ0 hγ1,
    fun hB => cutAtOne_twoRoutes hB, fun hB hγ hp π hopt => ?_⟩
  have hcut := cutAtOne_twoRoutes (p := p) hB
  rw [stochValue_congr hcut (twoRoutes_stochastic B hp0 hp1) (twoRoutes_stochastic 1 hp0 hp1),
    optimalValue_congr hcut (twoRoutes_stochastic B hp0 hp1) (twoRoutes_stochastic 1 hp0 hp1),
    twoRoutes_value hp0 hp1 hγ0 hγ1, twoRoutes_optimal hp0 hp1 hγ0 hγ1, mul_one,
    max_eq_left hp1] at hopt
  rw [twoRoutes_value hp0 hp1 hγ0 hγ1, twoRoutes_optimal hp0 hp1 hγ0 hγ1]
  have hd : 0 < 1 - γ ^ 2 := by nlinarith
  have hsum := prob_add π 0
  have h1 : π.prob 0 0 + π.prob 0 1 * p = 1 := by
    field_simp at hopt
    nlinarith
  have h0 : π.prob 0 1 = 0 := by
    have : π.prob 0 1 * (1 - p) = 0 := by linear_combination hsum - h1
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (by linarith)
  have h00 : π.prob 0 0 = 1 := by linarith
  rw [h0, h00]
  field_simp
  ring

/-- **For every $M \ge 1$, $0 < \gamma < 1$ and $c > 1/M$, there is a process with rewards in
$[0, M]$ in which some stationary stochastic policy is optimal at the start for the rewards cut at
one, and every such policy gets less than $c$ times the optimal value there.** Let $M \ge 1$,
$0 < \gamma < 1$ and $c > 1/M$. There is a $p$ with $0 \le p < 1$ such that, in the process with
states $0, 1, 2, 3$ and actions $0, 1$ in which the reward is $1$ in state $1$, $M$ in state $2$ and
$0$ in states $0$ and $3$, for both actions; from state $0$, action $0$ leads to state $1$ and
action $1$ leads to state $2$ with probability $p$ and to state $3$ with probability $1 - p$; from
states $1$, $2$ and $3$ both actions lead back to state $0$, with $V^\pi$, $V^*$ the values and
$\tilde V^\pi$, $\tilde V^*$ the values with the rewards cut at one:

1. every reward lies in $[0, M]$;
2. some stationary stochastic policy $\pi$ has $\tilde V^\pi(0) = \tilde V^*(0)$;
3. every stationary stochastic policy $\pi$ with $\tilde V^\pi(0) = \tilde V^*(0)$ has
   $V^\pi(0) < c V^*(0)$.

Source: derived here. -/
theorem no_better_share {B γ c : ℝ} (hB : 1 ≤ B) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : 1 / B < c) :
    ∃ (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1), p < 1 ∧
      (∀ s a, 0 ≤ (twoRoutes B p).reward s a ∧ (twoRoutes B p).reward s a ≤ B) ∧
      (∃ π : StochasticPolicy (Fin 4) (Fin 2),
        stochValue (cutAtOne (twoRoutes B p)) γ (twoRoutes_stochastic B hp.1 hp.2) hγ0.le hγ1 π 0 =
          optimalValue (cutAtOne (twoRoutes B p)) γ (twoRoutes_stochastic B hp.1 hp.2) hγ0.le hγ1
            0) ∧
      ∀ π : StochasticPolicy (Fin 4) (Fin 2),
        stochValue (cutAtOne (twoRoutes B p)) γ (twoRoutes_stochastic B hp.1 hp.2) hγ0.le hγ1 π 0 =
          optimalValue (cutAtOne (twoRoutes B p)) γ (twoRoutes_stochastic B hp.1 hp.2) hγ0.le hγ1
            0 →
        stochValue (twoRoutes B p) γ (twoRoutes_stochastic B hp.1 hp.2) hγ0.le hγ1 π 0 <
          c * optimalValue (twoRoutes B p) γ (twoRoutes_stochastic B hp.1 hp.2) hγ0.le hγ1 0 := by
  classical
  have hB0 : 0 < B := by linarith
  have hcB : 1 < c * B := by rwa [div_lt_iff₀ hB0] at hc
  have hc0 : 0 < c := by nlinarith
  have hq0 : 0 < 1 / (c * B) := by positivity
  have hq1 : 1 / (c * B) < 1 := by rw [div_lt_one (by linarith)]; exact hcB
  set p := (1 + 1 / (c * B)) / 2 with hp
  have hp0 : 0 ≤ p := by rw [hp]; linarith
  have hp1 : p < 1 := by rw [hp]; linarith
  have hpq : 1 / (c * B) < p := by rw [hp]; linarith
  refine ⟨p, ⟨hp0, hp1.le⟩, hp1, fun s a => ?_, ⟨StochasticPolicy.ofDet fun _ => 0, ?_⟩,
    fun π hopt => ?_⟩
  · fin_cases s <;> simp [twoRoutes] <;> linarith
  · have hcut := cutAtOne_twoRoutes (p := p) hB
    rw [stochValue_congr hcut (twoRoutes_stochastic B hp0 hp1.le)
        (twoRoutes_stochastic 1 hp0 hp1.le),
      optimalValue_congr hcut (twoRoutes_stochastic B hp0 hp1.le)
        (twoRoutes_stochastic 1 hp0 hp1.le), twoRoutes_value hp0 hp1.le hγ0.le hγ1,
      twoRoutes_optimal hp0 hp1.le hγ0.le hγ1, mul_one, max_eq_left hp1.le]
    simp [StochasticPolicy.ofDet_prob]
  · have hmain := (two_routes (B := B) hp0 hp1.le hγ0.le hγ1).2.2.2 hB hγ0 hp1 π hopt
    have hd : 0 < 1 - γ ^ 2 := by nlinarith
    have hm : 1 / c < max 1 (p * B) := by
      refine lt_of_lt_of_le ?_ (le_max_right _ _)
      rw [div_lt_iff₀ hc0]
      have : 1 < p * (c * B) := by
        rw [div_lt_iff₀ (by linarith)] at hpq
        linarith
      linarith
    have hm1 : 1 ≤ max 1 (p * B) := le_max_left _ _
    have hV : 0 < optimalValue (twoRoutes B p) γ (twoRoutes_stochastic B hp0 hp1.le) hγ0.le hγ1
        0 := by
      rw [twoRoutes_optimal hp0 hp1.le hγ0.le hγ1]
      positivity
    rw [← hmain]
    have hpos : 0 < stochValue (twoRoutes B p) γ (twoRoutes_stochastic B hp0 hp1.le) hγ0.le hγ1
        π 0 := by
      by_contra hneg
      push Not at hneg
      have := mul_nonpos_of_nonpos_of_nonneg hneg (by linarith : (0 : ℝ) ≤ max 1 (p * B))
      linarith
    have : 1 < c * max 1 (p * B) := by
      rw [div_lt_iff₀ hc0] at hm
      linarith
    nlinarith

omit [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] in
open Classical in
/-- **For rewards on a finite process that are $0$ or at least $1$ at every pair, cutting them at
one gives the reward $1$ at every pair with a nonzero reward and $0$ elsewhere, so two such rewards
that are $0$ at the same pairs give the same cut process.** For a Markov decision process and
rewards $r(s, a)$ with $r(s, a) = 0$ or $r(s, a) \ge 1$ for all $s$ and $a$:

1. the process with the rewards $\min(r(s, a), 1)$ is the process with the reward $0$ where
   $r(s, a) = 0$ and $1$ elsewhere;
2. if other rewards $r'(s, a)$, also $0$ or at least $1$, are $0$ at exactly the pairs where $r$ is
   $0$, the two cut processes are equal.

Source: the observation that, once rewards are cut at one, a large prize counts no more than a small
one, so that a policy is rewarded for how often it obtains prizes rather than for their sum: H. van
Hasselt, A. Guez, M. Hessel, V. Mnih and D. Silver, *Learning values across many orders of
magnitude*, NIPS 2016 (arXiv:1602.07714), Section 1 (not read; unverified); that the cut rewards do
not tell rewards of different sizes apart is also remarked by V. Mnih et al., *Human-level control
through deep reinforcement learning*, Nature 518 (2015), 529–533, Methods, section *Training
details* (not read; unverified). Derived here: the statement in this form, with its proof. -/
theorem prizes_counted (M : MDP S A ℝ) {r : S → A → ℝ} (hr : ∀ s a, r s a = 0 ∨ 1 ≤ r s a) :
    cutAtOne (rewardedBy M r) = rewardedBy M (fun s a => if r s a = 0 then 0 else 1) ∧
    ∀ r' : S → A → ℝ, (∀ s a, r' s a = 0 ∨ 1 ≤ r' s a) → (∀ s a, r s a = 0 ↔ r' s a = 0) →
      cutAtOne (rewardedBy M r) = cutAtOne (rewardedBy M r') := by
  have key : ∀ q : S → A → ℝ, (∀ s a, q s a = 0 ∨ 1 ≤ q s a) →
      cutAtOne (rewardedBy M q) = rewardedBy M (fun s a => if q s a = 0 then 0 else 1) := by
    intro q hq
    simp only [cutAtOne, rewardedBy, OptimalPolicySets.withReward, MDP.mk.injEq, and_true]
    funext s a
    rcases hq s a with h | h
    · simp [h]
    · have hne : q s a ≠ 0 := by linarith
      simp [hne, h]
  refine ⟨key r hr, fun r' hr' hzero => ?_⟩
  rw [key r hr, key r' hr']
  simp only [rewardedBy, OptimalPolicySets.withReward, MDP.mk.injEq, and_true]
  funext s a
  simp only [hzero s a]

/-- **A process with successive rewards $1$ and $-K$ on one route, for real $K$.** For a real number
$K$, the process with states $0, 1, 2, 3$ and actions $0, 1$ in which the reward is $1$ in state
$1$, $-K$ in state $2$ and $0$ in states $0$ and $3$, for both actions; from state $0$, action $0$
leads to state $3$ and action $1$ to state $1$; state $1$ leads to state $2$, and states $2$ and $3$
lead to state $3$, for both actions.

Source: introduced here. -/
def prizeThenLoss (K : ℝ) : MDP (Fin 4) (Fin 2) ℝ where
  reward s _ := ![0, 1, -K, 0] s
  prob s a s' :=
    if s = 0 then
      if a = 0 then (if s' = 3 then 1 else 0) else (if s' = 1 then 1 else 0)
    else if s = 1 then (if s' = 2 then 1 else 0)
    else (if s' = 3 then 1 else 0)

/-- **For every real $K$, the process with successive rewards $1$ and $-K$ on one route has
transition probabilities.** For every real $K$, its transition values are nonnegative and sum to $1$
from every state and action.

Source: derived here. -/
theorem prizeThenLoss_stochastic (K : ℝ) : (prizeThenLoss K).Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · simp only [prizeThenLoss]
    split_ifs <;> norm_num
  · fin_cases s <;> fin_cases a <;> simp [prizeThenLoss]

-- The value at the start of a stochastic policy in the process with a prize and then a loss.
private theorem prizeThenLoss_value {K γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : StochasticPolicy (Fin 4) (Fin 2)) :
    stochValue (prizeThenLoss K) γ (prizeThenLoss_stochastic K) hγ0 hγ1 π 0 =
      π.prob 0 1 * (γ * (1 - γ * K)) := by
  have h := eq_stochValue (prizeThenLoss_stochastic K) hγ0 hγ1 π
    (V := ![π.prob 0 1 * (γ * (1 - γ * K)), 1 - γ * K, -K, 0]) (fun s => by
      fin_cases s
      · simp [qValue, prizeThenLoss]
      · simp [qValue, prizeThenLoss]
        linear_combination -(1 - γ * K) * prob_add π 1
      · simp [qValue, prizeThenLoss]
        linear_combination K * prob_add π 2
      · simp [qValue, prizeThenLoss])
  rw [← h]
  rfl

-- The optimal value at the start of the process with a prize and then a loss.
private theorem prizeThenLoss_optimal {K γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optimalValue (prizeThenLoss K) γ (prizeThenLoss_stochastic K) hγ0 hγ1 0 =
      max 0 (γ * (1 - γ * K)) := by
  have h := eq_optimalValue_of_bellman_eq (prizeThenLoss_stochastic K) hγ0 hγ1
    (V := ![max 0 (γ * (1 - γ * K)), 1 - γ * K, -K, 0]) (by
      funext s
      simp only [bellman, sup'_fin_two]
      fin_cases s <;> simp [qValue, prizeThenLoss, sub_eq_add_neg])
  rw [← h]
  rfl

-- With a loss of at least one, cutting the rewards to `[-1, 1]` turns the loss into `-1`.
private theorem cutBoth_prizeThenLoss {K : ℝ} (hK : 1 ≤ K) :
    cutBoth (prizeThenLoss K) = prizeThenLoss 1 := by
  simp only [cutBoth, rewardedBy, OptimalPolicySets.withReward, prizeThenLoss, MDP.mk.injEq,
    and_true]
  funext s a
  fin_cases s
  · simp
  · simp
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  · simp

/-- **In the process with a prize $1$ followed by a loss $K \ge 1$, for $0 < \gamma < 1$, every
stationary stochastic policy that is optimal at the start for the rewards cut to $[-1, 1]$ has the
value $\gamma (1 - \gamma K)$ there, while the optimal value there is $\max(0, \gamma (1 - \gamma
K))$; for every real $N$ there is a loss $K' \ge 1$ with $\gamma K' \ge 1$ and $\gamma (1 - \gamma
K') < N$.** Consider the process with states $0, 1, 2, 3$ and actions $0, 1$ in which the reward is
$1$ in state $1$, $-K$ in state $2$ and $0$ in states $0$ and $3$, for both actions; from state $0$,
action $0$ leads to state $3$ and action $1$ to state $1$; state $1$ leads to state $2$, and states
$2$ and $3$ lead to state $3$, for both actions, with $K \ge 1$ and $0 < \gamma < 1$. Write $V^\pi$
and $V^*$ for the values of a stationary stochastic policy $\pi$ and the optimal value, defined by
their Bellman equations, and $\tilde V^\pi$, $\tilde V^*$ for the same values with the rewards cut
to $[-1, 1]$.

1. $V^\pi(0) = \pi(1 \mid 0) \gamma (1 - \gamma K)$ for every $\pi$.
2. $V^*(0) = \max(0, \gamma (1 - \gamma K))$.
3. Cutting the rewards to $[-1, 1]$ gives the same process with $K = 1$.
4. $\tilde V^*(0) = \gamma (1 - \gamma)$.
5. Every $\pi$ with $\tilde V^\pi(0) = \tilde V^*(0)$ has $V^\pi(0) = \gamma (1 - \gamma K)$.
6. For every real $N$ there is $K' \ge 1$ with $\gamma K' \ge 1$ and $\gamma (1 - \gamma K') < N$.

Source: derived here. -/
theorem losses_not_kept {K γ : ℝ} (hK : 1 ≤ K) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∀ π : StochasticPolicy (Fin 4) (Fin 2),
      stochValue (prizeThenLoss K) γ (prizeThenLoss_stochastic K) hγ0.le hγ1 π 0 =
        π.prob 0 1 * (γ * (1 - γ * K))) ∧
    optimalValue (prizeThenLoss K) γ (prizeThenLoss_stochastic K) hγ0.le hγ1 0 =
      max 0 (γ * (1 - γ * K)) ∧
    cutBoth (prizeThenLoss K) = prizeThenLoss 1 ∧
    optimalValue (cutBoth (prizeThenLoss K)) γ (prizeThenLoss_stochastic K) hγ0.le hγ1 0 =
      γ * (1 - γ) ∧
    (∀ π : StochasticPolicy (Fin 4) (Fin 2),
      stochValue (cutBoth (prizeThenLoss K)) γ (prizeThenLoss_stochastic K) hγ0.le hγ1 π 0 =
        optimalValue (cutBoth (prizeThenLoss K)) γ (prizeThenLoss_stochastic K) hγ0.le hγ1 0 →
      stochValue (prizeThenLoss K) γ (prizeThenLoss_stochastic K) hγ0.le hγ1 π 0 =
        γ * (1 - γ * K)) ∧
    ∀ N : ℝ, ∃ K' : ℝ, 1 ≤ K' ∧ 1 ≤ γ * K' ∧ γ * (1 - γ * K') < N := by
  have hcut := cutBoth_prizeThenLoss hK
  have hcutV : ∀ π : StochasticPolicy (Fin 4) (Fin 2),
      stochValue (cutBoth (prizeThenLoss K)) γ (prizeThenLoss_stochastic K) hγ0.le hγ1 π 0 =
        π.prob 0 1 * (γ * (1 - γ * 1)) := fun π => by
    rw [stochValue_congr hcut (prizeThenLoss_stochastic K) (prizeThenLoss_stochastic 1),
      prizeThenLoss_value hγ0.le hγ1]
  have hcutO : optimalValue (cutBoth (prizeThenLoss K)) γ (prizeThenLoss_stochastic K) hγ0.le
      hγ1 0 = γ * (1 - γ) := by
    rw [optimalValue_congr hcut (prizeThenLoss_stochastic K) (prizeThenLoss_stochastic 1),
      prizeThenLoss_optimal hγ0.le hγ1, mul_one, max_eq_right (by nlinarith)]
  refine ⟨prizeThenLoss_value hγ0.le hγ1, prizeThenLoss_optimal hγ0.le hγ1, hcut, hcutO,
    fun π hopt => ?_, fun N => ?_⟩
  · rw [hcutV, hcutO, mul_one] at hopt
    have hpos : 0 < γ * (1 - γ) := by nlinarith
    have h1 : π.prob 0 1 = 1 := by
      have : (π.prob 0 1 - 1) * (γ * (1 - γ)) = 0 := by linear_combination hopt
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    rw [prizeThenLoss_value hγ0.le hγ1, h1, one_mul]
  · refine ⟨max 1 (max (1 / γ) ((γ - N) / γ ^ 2 + 1)), le_max_left _ _, ?_, ?_⟩
    · have h1 : 1 / γ ≤ max 1 (max (1 / γ) ((γ - N) / γ ^ 2 + 1)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      calc (1 : ℝ) = γ * (1 / γ) := by field_simp
        _ ≤ γ * max 1 (max (1 / γ) ((γ - N) / γ ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left h1 hγ0.le
    · have h2 : (γ - N) / γ ^ 2 + 1 ≤ max 1 (max (1 / γ) ((γ - N) / γ ^ 2 + 1)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hγ2 : 0 < γ ^ 2 := by positivity
      have h3 : γ ^ 2 * ((γ - N) / γ ^ 2 + 1) = γ - N + γ ^ 2 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left h2 hγ2.le]

end Cslib.Algorithms.Lean.MarkovDecision.ClippedRewards
