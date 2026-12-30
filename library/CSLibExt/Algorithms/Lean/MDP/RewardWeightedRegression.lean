/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.DiscountedLP
public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference
public import MathlibExt.Analysis.Convex.StdSimplexWeights

/-!
# Reward-weighted regression

Reward-weighted regression reweights each action of the present stationary stochastic policy `π` by
its action value and normalizes: `π⁺(a | s) = π(a | s) Q^π(s, a) / V^π(s)` (`rwrStep`), where
`V^π(s) = ∑_a π(a | s) Q^π(s, a)` is the value of `π`. It has no step size. Here all rewards are
positive, so the action values are nonnegative and the value is positive for every policy.

* `le_stochValue_rwrStep_sub`: the step improves every policy at every state by at least the
  variance of the action values under `π(· | s)` divided by `V^π(s)`.
* `tendsto_stochValue_rwrStep_iterate`: from a policy that takes every action with positive
  probability, the values of the iterates are nondecreasing and tend to the optimal value at every
  state.

## Proof outline

* **Improvement.** Since `∑_a π Q^π = V^π`, the average of the advantage `Q^π - V^π` under `π⁺`
  is `∑_a π (Q^π)² / V^π - V^π`, the variance divided by `V^π`. The difference `V^{π⁺} - V^π` is
  the value, under `π⁺`, of this nonnegative averaged advantage
  (`stochValue_sub_eq_mrpValue`), so it is at least the averaged advantage itself.
* **Convergence.** The values do not decrease and are bounded by the optimal value, so they converge
  to a limit `V_∞`, and the action values converge to the action values `Q_∞` of `V_∞`. If
  `Q_∞(s, a) > V_∞(s)`, the ratio `π_{k+1}(a | s) / π_k(a | s) = Q^{π_k}(s, a) / V^{π_k}(s)` is
  eventually at least some `c > 1`, and the probabilities `π_k(a | s)`, positive at every step,
  would exceed `1`. So `Q_∞ ≤ V_∞`: `V_∞` is a feasible point of the linear program of the process,
  whose least feasible point is the optimal value (`DiscountedLP.isLeast_primalFeasible`).

## References

* P. Dayan and G. E. Hinton, *Using Expectation-Maximization for Reinforcement Learning*, Neural
  Computation 9 (1997) (not read; unverified): an update by expectation–maximization that reweights
  the actions by their rewards.
* M. Štrupl, F. Faccio, D. R. Ashley, R. K. Srivastava and J. Schmidhuber, *Reward-Weighted
  Regression Converges to a Global Optimum*, AAAI 2022 (not read; unverified): reward-weighted
  regression with exact action values and positive rewards improves the policy and converges to the
  optimal value.
-/

@[expose] public section

open Finset Filter Topology Convexity

namespace Cslib.Algorithms.Lean.MarkovDecision.RewardWeightedRegression

open Simplex Simplex.StochasticPolicy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
  (hr : ∀ s a, 0 < M.reward s a)

include hM hγ0 hγ1 hr in
/-- **Positive rewards give positive values.** Let a Markov decision process have finitely many
states and actions, transition probabilities $P(s, a, s')$, nonnegative and of sum $1$ over $s'$,
and rewards $r(s, a) > 0$, and let $0 \le \gamma < 1$. For every stationary stochastic policy $\pi$
and every state $s$, the value $V^\pi(s)$ is positive.

Source: derived here. -/
theorem stochValue_pos (π : StochasticPolicy S A) (s : S) :
    0 < stochValue M γ hM hγ0 hγ1 π s := by
  have hc : 0 ≤ Simplex.policyReward M π := fun s ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (π.prob_nonneg s a) (hr s a).le
  have hV0 : 0 ≤ stochValue M γ hM hγ0 hγ1 π :=
    mrpValue_nonneg (policyKernel_mem hM π) hγ0 hγ1 hc
  have hrs : 0 < Simplex.policyReward M π s := by
    obtain ⟨a, ha⟩ : ∃ a, 0 < π.prob s a := by
      by_contra h
      push Not at h
      have := Finset.sum_nonpos fun a (_ : a ∈ univ) ↦ h a
      rw [π.sum_prob] at this
      linarith
    exact Finset.sum_pos' (fun a _ ↦ mul_nonneg (π.prob_nonneg s a) (hr s a).le)
      ⟨a, mem_univ a, mul_pos ha (hr s a)⟩
  have he : stochValue M γ hM hγ0 hγ1 π s = Simplex.policyReward M π s +
      γ * ∑ s', policyKernel M π s s' * stochValue M γ hM hγ0 hγ1 π s' :=
    mrpValue_eq (policyKernel_mem hM π) hγ0 hγ1 (Simplex.policyReward M π) s
  have hP : 0 ≤ ∑ s', policyKernel M π s s' * stochValue M γ hM hγ0 hγ1 π s' :=
    Finset.sum_nonneg fun s' _ ↦ mul_nonneg
      (Matrix.nonneg_of_mem_rowStochastic (policyKernel_mem hM π)) (hV0 s')
  rw [he]
  have := mul_nonneg hγ0 hP
  linarith

include hM hγ0 hγ1 hr in
/-- **Positive rewards give positive action values.** Let a Markov decision process have finitely
many states and actions, transition probabilities $P(s, a, s')$, nonnegative and of sum $1$ over
$s'$, and rewards $r(s, a) > 0$, and let $0 \le \gamma < 1$. For every stationary stochastic policy
$\pi$, every state $s$ and every action $a$, the action value $Q^\pi(s, a) = r(s, a) + \gamma
\sum_{s'} P(s, a, s') V^\pi(s')$ is positive.

Source: derived here. -/
theorem stochQValue_pos (π : StochasticPolicy S A) (s : S) (a : A) :
    0 < stochQValue hM hγ0 hγ1 π s a := by
  unfold stochQValue qValue
  have : 0 ≤ ∑ s', M.prob s a s' * stochValue M γ hM hγ0 hγ1 π s' :=
    Finset.sum_nonneg fun s' _ ↦ mul_nonneg (hM.1 s a s') (stochValue_pos hM hγ0 hγ1 hr π s').le
  have := mul_nonneg hγ0 this
  linarith [hr s a]

include hr in
/-- **The weights of reward-weighted regression add up to one.** Let a Markov decision process have
finitely many states and actions, transition probabilities $P(s, a, s')$, nonnegative and of sum $1$
over $s'$, and rewards $r(s, a) > 0$, and let $0 \le \gamma < 1$. For every stationary stochastic
policy $\pi$ with value $V^\pi$ and action values $Q^\pi$ and every state $s$, $\sum_a \pi(a \mid
s)\, Q^\pi(s, a) / V^\pi(s) = 1$.

Source: derived here. -/
theorem sum_rwrWeights (π : StochasticPolicy S A) (s : S) :
    ∑ a, π.prob s a * stochQValue hM hγ0 hγ1 π s a / stochValue M γ hM hγ0 hγ1 π s = 1 := by
  rw [← Finset.sum_div]
  unfold stochQValue
  rw [← stochValue_eq hM hγ0 hγ1 π s]
  exact div_self (stochValue_pos hM hγ0 hγ1 hr π s).ne'

/-- **The reward-weighted regression step.** Let a Markov decision process have finitely many states
and actions, transition probabilities $P(s, a, s')$, nonnegative and of sum $1$ over $s'$, and
rewards $r(s, a) > 0$, and let $0 \le \gamma < 1$. A stationary stochastic policy $\pi$, with value
$V^\pi$ and action values $Q^\pi$, is sent to the policy $$\pi^+(a \mid s) = \frac{\pi(a \mid s)\,
Q^\pi(s, a)}{V^\pi(s)},$$ a probability on the actions at every state, since the values are
positive.

Source: M. Štrupl, F. Faccio, D. R. Ashley, R. K. Srivastava and J. Schmidhuber, *Reward-Weighted
Regression Converges to a Global Optimum*, AAAI 2022 (not read; unverified), for the update $\pi^+(a
\mid s) \propto \pi(a \mid s)\, Q^\pi(s, a)$ with positive rewards and exact action values; an
update by expectation–maximization that reweights the actions by their rewards is in P. Dayan and G.
E. Hinton, *Using Expectation-Maximization for Reinforcement Learning*, Neural Computation 9 (1997)
(not read; unverified). -/
noncomputable def rwrStep (π : StochasticPolicy S A) : StochasticPolicy S A :=
  fun s ↦ StdSimplex.ofWeights
    (fun a ↦ π.prob s a * stochQValue hM hγ0 hγ1 π s a / stochValue M γ hM hγ0 hγ1 π s)
    (fun a ↦ div_nonneg (mul_nonneg (π.prob_nonneg s a) (stochQValue_pos hM hγ0 hγ1 hr π s a).le)
      (stochValue_pos hM hγ0 hγ1 hr π s).le)
    (sum_rwrWeights hM hγ0 hγ1 hr π s)

/-- **Probabilities of the reward-weighted regression step.** Let a Markov decision process have
finitely many states and actions, transition probabilities $P(s, a, s')$, nonnegative and of sum $1$
over $s'$, and rewards $r(s, a) > 0$, and let $0 \le \gamma < 1$. For every stationary stochastic
policy $\pi$, the step gives the action $a$ at the state $s$ the probability $\pi(a \mid s)\,
Q^\pi(s, a) / V^\pi(s)$.

Source: derived here. -/
theorem rwrStep_prob (π : StochasticPolicy S A) (s : S) (a : A) :
    (rwrStep hM hγ0 hγ1 hr π).prob s a =
      π.prob s a * stochQValue hM hγ0 hγ1 π s a / stochValue M γ hM hγ0 hγ1 π s := by
  simp [rwrStep, StochasticPolicy.prob]

/-- **In a finite discounted process with $0 \le \gamma < 1$ and positive rewards, reward-weighted
regression improves the value of every policy at every state by at least the variance of the action
values divided by the value.** Let a Markov decision process have a finite set of states, a finite
set of actions, transition probabilities $P(s, a, s')$ and rewards $r(s, a) > 0$, and let $0 \le
\gamma < 1$. For a stationary stochastic policy $\pi$ let $V^\pi$ be its value and $Q^\pi(s, a) =
r(s, a) + \gamma \sum_{s'} P(s, a, s') V^\pi(s')$ its action values, so that $V^\pi(s) = \sum_a
\pi(a \mid s) Q^\pi(s, a) > 0$. The reward-weighted regression step gives the policy $$\pi^+(a \mid
s) = \frac{\pi(a \mid s)\, Q^\pi(s, a)}{V^\pi(s)}.$$ Then at every state $s$, $$V^{\pi^+}(s) -
V^\pi(s) \ge \frac{\sum_a \pi(a \mid s) \bigl(Q^\pi(s, a) - V^\pi(s)\bigr)^2}{V^\pi(s)} \ge 0,$$ the
variance of the action values under $\pi(\cdot \mid s)$ divided by the value.

Source: for positive rewards and exact action values, that the step does not decrease the value is
known: M. Štrupl, F. Faccio, D. R. Ashley, R. K. Srivastava and J. Schmidhuber, *Reward-Weighted
Regression Converges to a Global Optimum*, AAAI 2022 (not read; unverified); for one decision, the
improvement by an update by expectation–maximization that reweights the actions by their rewards is
in P. Dayan and G. E. Hinton, *Using Expectation-Maximization for Reinforcement Learning*, Neural
Computation 9 (1997) (not read; unverified). Derived here: the lower bound by the variance of the
action values divided by the value, with its proof. -/
theorem le_stochValue_rwrStep_sub (π : StochasticPolicy S A) (s : S) :
    (∑ a, π.prob s a * (stochQValue hM hγ0 hγ1 π s a - stochValue M γ hM hγ0 hγ1 π s) ^ 2) /
        stochValue M γ hM hγ0 hγ1 π s ≤
      stochValue M γ hM hγ0 hγ1 (rwrStep hM hγ0 hγ1 hr π) s - stochValue M γ hM hγ0 hγ1 π s := by
  set π' := rwrStep hM hγ0 hγ1 hr π
  set V := stochValue M γ hM hγ0 hγ1 π
  set Q := stochQValue hM hγ0 hγ1 π
  have hV : ∀ s, 0 < V s := stochValue_pos hM hγ0 hγ1 hr π
  -- the averaged advantage of the step is the variance divided by the value
  set g : S → ℝ := fun s ↦ ∑ a, π'.prob s a * Simplex.advantage hM hγ0 hγ1 π s a
  have hg : ∀ s, g s = (∑ a, π.prob s a * (Q s a - V s) ^ 2) / V s := fun s ↦ by
    have h0 : ∑ a, π.prob s a * (Q s a - V s) = 0 :=
      Simplex.sum_prob_mul_advantage hM hγ0 hγ1 π s
    have h1 : ∑ a, (π.prob s a * (Q s a - V s) ^ 2 - π.prob s a * Q s a * (Q s a - V s)) =
        -V s * ∑ a, π.prob s a * (Q s a - V s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [h0, mul_zero, Finset.sum_sub_distrib, sub_eq_zero] at h1
    simp only [g, Simplex.advantage]
    rw [h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change π.prob s a * Q s a / V s * (Q s a - V s) = _
    ring
  have hg0 : 0 ≤ g := fun s ↦ by
    rw [hg]
    exact div_nonneg (Finset.sum_nonneg fun a _ ↦ mul_nonneg (π.prob_nonneg s a) (sq_nonneg _))
      (hV s).le
  have hdiff := congrFun (stochValue_sub_eq_mrpValue hM hγ0 hγ1 π π') s
  rw [Pi.sub_apply] at hdiff
  change stochValue M γ hM hγ0 hγ1 π' s - V s = mrpValue _ _ hγ0 hγ1 g s at hdiff
  rw [hdiff, mrpValue_eq, ← hg s]
  have hm := mrpValue_nonneg (policyKernel_mem hM π') hγ0 hγ1 hg0
  have : 0 ≤ ∑ s', policyKernel M π' s s' * mrpValue (policyKernel M π')
      (policyKernel_mem hM π') hγ0 hγ1 g s' :=
    Finset.sum_nonneg fun s' _ ↦ mul_nonneg
      (Matrix.nonneg_of_mem_rowStochastic (policyKernel_mem hM π')) (hm s')
  have := mul_nonneg hγ0 this
  linarith

/-- **In a finite discounted process with $0 \le \gamma < 1$, positive rewards and at least one
action, the values of reward-weighted regression from a policy of full support do not decrease and
tend to the optimal value.** Let a Markov decision process have a finite set of states, a finite
nonempty set of actions, transition probabilities $P(s, a, s')$ and rewards $r(s, a) > 0$, and let
$0 \le \gamma < 1$. Let $\pi_0$ be a stationary stochastic policy with $\pi_0(a \mid s) > 0$ for
every state $s$ and action $a$, and let $\pi_{k+1}(a \mid s) = \pi_k(a \mid s)\, Q^{\pi_k}(s, a) /
V^{\pi_k}(s)$ be the iterates of reward-weighted regression, where $V^\pi$ is the value of a policy
$\pi$ and $Q^\pi$ its action values. Then at every state $s$ the values $V^{\pi_k}(s)$ are
nondecreasing in $k$ and tend to the optimal value $V^*(s)$.

Source: for positive rewards, exact action values and a policy of full support, the convergence of
the values of reward-weighted regression to the optimal value is known: M. Štrupl, F. Faccio, D. R.
Ashley, R. K. Srivastava and J. Schmidhuber, *Reward-Weighted Regression Converges to a Global
Optimum*, AAAI 2022 (not read; unverified). -/
theorem tendsto_stochValue_rwrStep_iterate [Nonempty A] {π₀ : StochasticPolicy S A}
    (hπ₀ : ∀ s a, 0 < π₀.prob s a) (s : S) :
    Monotone (fun k ↦ stochValue M γ hM hγ0 hγ1 ((rwrStep hM hγ0 hγ1 hr)^[k] π₀) s) ∧
      Tendsto (fun k ↦ stochValue M γ hM hγ0 hγ1 ((rwrStep hM hγ0 hγ1 hr)^[k] π₀) s) atTop
        (𝓝 (optimalValue M γ hM hγ0 hγ1 s)) := by
  set π : ℕ → StochasticPolicy S A := fun k ↦ (rwrStep hM hγ0 hγ1 hr)^[k] π₀ with hπdef
  have hsucc : ∀ k, π (k + 1) = rwrStep hM hγ0 hγ1 hr (π k) := fun k ↦
    Function.iterate_succ_apply' _ k π₀
  set V : ℕ → S → ℝ := fun k ↦ stochValue M γ hM hγ0 hγ1 (π k) with hVdef
  have hmono : ∀ s, Monotone fun k ↦ V k s := fun s ↦ monotone_nat_of_le_succ fun k ↦ by
    have h := le_stochValue_rwrStep_sub hM hγ0 hγ1 hr (π k) s
    have hvar : 0 ≤ (∑ a, (π k).prob s a * (stochQValue hM hγ0 hγ1 (π k) s a -
        stochValue M γ hM hγ0 hγ1 (π k) s) ^ 2) / stochValue M γ hM hγ0 hγ1 (π k) s :=
      div_nonneg (Finset.sum_nonneg fun a _ ↦ mul_nonneg ((π k).prob_nonneg s a) (sq_nonneg _))
        (stochValue_pos hM hγ0 hγ1 hr (π k) s).le
    change V k s ≤ stochValue M γ hM hγ0 hγ1 (π (k + 1)) s
    rw [hsucc]
    change stochValue M γ hM hγ0 hγ1 (π k) s ≤ _
    linarith
  have hle : ∀ k s, V k s ≤ optimalValue M γ hM hγ0 hγ1 s := fun k s ↦
    stochValue_le_optimalValue hM hγ0 hγ1 (π k) s
  set L : S → ℝ := fun s ↦ ⨆ k, V k s with hLdef
  have hbdd : ∀ s, BddAbove (Set.range fun k ↦ V k s) := fun s ↦
    ⟨_, by rintro _ ⟨k, rfl⟩; exact hle k s⟩
  have hL : ∀ s, Tendsto (fun k ↦ V k s) atTop (𝓝 (L s)) := fun s ↦
    tendsto_atTop_ciSup (hmono s) (hbdd s)
  have hLle : L ≤ optimalValue M γ hM hγ0 hγ1 := fun s ↦ ciSup_le fun k ↦ hle k s
  have hVL : ∀ k s, V k s ≤ L s := fun k s ↦ le_ciSup (hbdd s) k
  have hLpos : ∀ s, 0 < L s := fun s ↦
    (stochValue_pos hM hγ0 hγ1 hr (π 0) s).trans_le (hVL 0 s)
  -- the action values converge
  have hQ : ∀ s a, Tendsto (fun k ↦ stochQValue hM hγ0 hγ1 (π k) s a) atTop
      (𝓝 (qValue M γ L s a)) := fun s a ↦ by
    unfold stochQValue qValue
    exact tendsto_const_nhds.add ((tendsto_finsetSum _ fun s' _ ↦ (hL s').const_mul _).const_mul γ)
  -- the iterates keep full support
  have hpos : ∀ k s a, 0 < (π k).prob s a := by
    intro k
    induction k with
    | zero => exact hπ₀
    | succ k ih =>
      intro s a
      rw [hsucc, rwrStep_prob]
      exact div_pos (mul_pos (ih s a) (stochQValue_pos hM hγ0 hγ1 hr _ s a))
        (stochValue_pos hM hγ0 hγ1 hr _ s)
  -- the limit is a supersolution of the optimality equation
  have hfeas : ∀ s a, qValue M γ L s a ≤ L s := by
    intro s a
    by_contra hlt
    push Not at hlt
    have hratio : 1 < qValue M γ L s a / L s := (one_lt_div (hLpos s)).2 hlt
    set c := (qValue M γ L s a / L s + 1) / 2 with hcdef
    have hc1 : 1 < c := by linarith
    have hcr : c < qValue M γ L s a / L s := by linarith
    have hT : Tendsto (fun k ↦ stochQValue hM hγ0 hγ1 (π k) s a / V k s) atTop
        (𝓝 (qValue M γ L s a / L s)) := (hQ s a).div (hL s) (hLpos s).ne'
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hT.eventually (lt_mem_nhds hcr))
    have hgrow : ∀ j, c ^ j * (π K).prob s a ≤ (π (K + j)).prob s a := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [← add_assoc, hsucc, rwrStep_prob, mul_div_assoc, pow_succ]
        have hk := (hK (K + j) (by omega)).le
        have h0 := (hpos (K + j) s a).le
        calc c ^ j * c * (π K).prob s a = c * (c ^ j * (π K).prob s a) := by ring
          _ ≤ c * (π (K + j)).prob s a := mul_le_mul_of_nonneg_left ih (by linarith)
          _ ≤ stochQValue hM hγ0 hγ1 (π (K + j)) s a / V (K + j) s * (π (K + j)).prob s a :=
              mul_le_mul_of_nonneg_right hk h0
          _ = _ := by ring
    have hlim : Tendsto (fun j ↦ c ^ j * (π K).prob s a) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hc1).atTop_mul_const (hpos K s a)
    obtain ⟨j, hj⟩ := (hlim.eventually_gt_atTop 1).exists
    have hle1 : (π (K + j)).prob s a ≤ 1 := (π (K + j) s).weights_apply_le_one a
    linarith [hgrow j]
  have hge : optimalValue M γ hM hγ0 hγ1 ≤ L :=
    (DiscountedLP.isLeast_primalFeasible hM hγ0 hγ1).2 hfeas
  have hLeq : L = optimalValue M γ hM hγ0 hγ1 := le_antisymm hLle hge
  refine ⟨hmono s, ?_⟩
  have h := hL s
  rw [hLeq] at h
  exact h

end Cslib.Algorithms.Lean.MarkovDecision.RewardWeightedRegression
