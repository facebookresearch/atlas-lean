/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.StochasticPolicy

/-! # Discounting on the policy's own states

An agent never stops. One chooses a discount $\gamma \in [0, 1)$ and evaluates every policy by the
mean of its discounted value over a stationary law of its own chain. What does the choice of
$\gamma$ change?

In a finite Markov decision process, let $P_\pi$ and $r_\pi$ be the transition matrix and reward
vector of a stationary stochastic policy $\pi$. For $0\le\gamma<1$, let $V^\pi_\gamma$ solve
$V=r_\pi+\gamma P_\pi V$. Fix a probability vector $\mu$ with $\mu P_\pi=\mu$ and put
$\rho=\sum_s\mu(s)r_\pi(s)$. Then $\sum_s \mu(s) V^\pi_\gamma(s) = \rho/(1 - \gamma)$: averaged over
a stationary law of the policy, the discounted value is the mean reward in other units.

* `sum_mul_chainValue_of_stationary`: for a chain and a stationary law $\mu$, the mean under $\mu$
  of the discounted value of every reward is its mean divided by $1 - \gamma$, and the normalized
  discounted occupancy from $\mu$ is $\mu$.
* `sum_mul_stochPolicyValue_of_stationary`: the mean discounted value of a policy under its
  stationary law is $\rho/(1-\gamma)$.
* `ranking_on_own_states`: with one stationary law fixed per policy across discounts, comparison by
  mean discounted value agrees with comparison by mean reward.
* `fixed_start_ranking_depends_on_discount`: in an example, from a fixed state the ranking depends
  on the discount, and a policy at least as good at every state and better at one can have a smaller
  mean on its own stationary law.

**Reading.** When each policy is evaluated under a stationary law of its own, fixed independently of
the discount, the ranking of the policies does not depend on the discount, although the discount can
change the values of the states. With a fixed law of starting states the ranking can depend on the
discount. A policy may have several stationary laws, and which one is chosen is part of the
criterion. Nothing is claimed on function approximation, on learning speed, on episodic tasks, or on
gradients.

## References

* R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd ed., MIT Press
  (2018), Section 10.4, box *The Futility of Discounting in Continuing Problems*, p. 254 (not read;
  unverified)
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.DiscountOnOwnStates

variable {S A : Type*} [Fintype S] [Fintype A]

/-- **For a stochastic matrix $P$, a stationary law $\mu$ and $0 \le \gamma < 1$, the mean under
$\mu$ of the discounted value of every reward is the mean of the reward divided by $1 - \gamma$, and
the normalized discounted occupancy from $\mu$ is $\mu$.** Let $S$ be a finite set, $P(s, s')$
nonnegative numbers that sum to $1$ over $s'$, $0 \le \gamma < 1$, and $\mu$ a real vector on $S$
with $\sum_s \mu(s) P(s, s') = \mu(s')$ for every $s'$. For a reward $f$ on $S$ let $V_f$ be the
unique solution of $V = f + \gamma P V$. Then:

1. $\sum_s \mu(s) V_f(s) = \frac{1}{1 - \gamma} \sum_s \mu(s) f(s)$ for every $f$;
2. $(1 - \gamma) \sum_{s_0} \mu(s_0) V_{1_t}(s_0) = \mu(t)$ for every state $t$, where $1_t$ is the
   reward $1$ at $t$ and $0$ elsewhere.

These are identities of sums for every real vector $\mu$ with $\mu P = \mu$; they are statements on
means when $\mu \ge 0$ has total $1$, a stationary law. The left side of item 2 is then the
normalized discounted occupancy of $t$ from $\mu$.

Source: That the mean, under the stationary law of a policy, of its discounted value is its mean
reward divided by $1 - \gamma$, so that the discount does not change the order of policies compared
in this way, is in R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd ed.,
MIT Press (2018), Section 10.4, box *The Futility of Discounting in Continuing Problems*, p. 254
(not read; unverified). Derived here: item 1 for every stochastic matrix and every real vector $\mu$
with $\mu P = \mu$, and item 2. -/
theorem sum_mul_chainValue_of_stationary {P : S → S → ℝ} (hP : IsRowStochastic P) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {μ : S → ℝ} (hμ : ∀ s', ∑ s, μ s * P s s' = μ s') :
    (∀ f : S → ℝ, ∑ s, μ s * chainValue P hP γ hγ0 hγ1 f s = (∑ s, μ s * f s) / (1 - γ)) ∧
    ∀ [DecidableEq S] (t : S), chainOccupancy P hP γ hγ0 hγ1 μ t = μ t := by
  have h1 : 1 - γ ≠ 0 := by linarith
  have hmean : ∀ f : S → ℝ,
      ∑ s, μ s * chainValue P hP γ hγ0 hγ1 f s = (∑ s, μ s * f s) / (1 - γ) := by
    intro f
    -- Average the Bellman equation over the stationary vector.
    have h : ∑ s, μ s * chainValue P hP γ hγ0 hγ1 f s =
        ∑ s, μ s * f s + γ * ∑ s, μ s * chainValue P hP γ hγ0 hγ1 f s := by
      calc ∑ s, μ s * chainValue P hP γ hγ0 hγ1 f s
          = ∑ s, μ s * (f s + γ * ∑ s', P s s' * chainValue P hP γ hγ0 hγ1 f s') :=
            sum_congr rfl fun s _ ↦ congrArg (μ s * ·) (chainValue_eq hP hγ0 hγ1 f s)
        _ = ∑ s, μ s * f s +
            γ * ∑ s', (∑ s, μ s * P s s') * chainValue P hP γ hγ0 hγ1 f s' := by
            simp only [mul_add, sum_add_distrib, mul_sum, sum_mul]
            rw [sum_comm (s := univ) (t := univ) (f := fun s s' ↦ _)]
            congr 1
            exact sum_congr rfl fun s' _ ↦ sum_congr rfl fun s _ ↦ by ring
        _ = _ := by simp only [hμ]
    rw [eq_div_iff h1]
    linarith
  refine ⟨hmean, fun t ↦ ?_⟩
  rw [chainOccupancy, hmean]
  simp only [indicatorReward, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  field_simp

/-- **For a finite Markov decision process, $0 \le \gamma < 1$, a stationary stochastic policy and a
stationary law $\mu$ of its chain, the mean under $\mu$ of the discounted value is $\rho/(1 -
\gamma)$, where $\rho = \sum_s \mu(s) r_\pi(s)$ is the mean reward under $\mu$.** Let a Markov
decision process have a finite set of states $S$, a finite set of actions, real rewards $r(s, a)$
and transition probabilities $P(s' \mid s, a)$ that are nonnegative and sum to $1$ over $s'$, and
let $0 \le \gamma < 1$. A stationary stochastic policy $\pi$ plays $a$ in $s$ with probability
$\pi(a \mid s)$; its chain has the transition probabilities $P_\pi(s, s') = \sum_a \pi(a \mid s)
P(s' \mid s, a)$, its mean reward in $s$ is $r_\pi(s) = \sum_a \pi(a \mid s) r(s, a)$, and its
discounted value $V^\pi_\gamma$ is the unique solution of $V = r_\pi + \gamma P_\pi V$. If $\mu$ is
a real vector on $S$ with $\sum_s \mu(s) P_\pi(s, s') = \mu(s')$ for every $s'$, then $$\sum_s
\mu(s) V^\pi_\gamma(s) = \frac{1}{1 - \gamma} \sum_s \mu(s) r_\pi(s).$$ The statement holds for
every real vector $\mu$ with $\mu P_\pi = \mu$, as an identity of sums; it is a statement on means
when $\mu \ge 0$ has total $1$, a stationary law.

Source: That the mean, under the stationary law of a policy, of its discounted value is its mean
reward divided by $1 - \gamma$, so that the discount does not change the order of policies compared
in this way, is in R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd ed.,
MIT Press (2018), Section 10.4, box *The Futility of Discounting in Continuing Problems*, p. 254
(not read; unverified). Derived here: the identity for every real vector $\mu$ with $\mu P_\pi =
\mu$. -/
theorem sum_mul_stochPolicyValue_of_stationary {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {π : S → A → ℝ} (hπ : IsRowStochastic π) {μ : S → ℝ}
    (hμ : ∀ s', ∑ s, μ s * stateKernel M π s s' = μ s') :
    ∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s =
      (∑ s, μ s * policyReward M π s) / (1 - γ) :=
  (sum_mul_chainValue_of_stationary (isRowStochastic_stateKernel hM hπ) hγ0 hγ1 hμ).1 _

/-- **For stationary stochastic policies of a finite Markov decision process, fix one stationary law
per policy independently of the discount. Ranking by mean discounted value under these laws agrees
with ranking by mean reward for every discount in $[0,1)$, so any best policy for one discount is
best for all.** Let a Markov decision process have a finite set of states $S$, a finite set of
actions, real rewards $r(s, a)$ and transition probabilities $P(s' \mid s, a)$ that are nonnegative
and sum to $1$ over $s'$, and let $0 \le \gamma < 1$. A stationary stochastic policy $\pi$ plays $a$
in $s$ with probability $\pi(a \mid s)$; its chain has the transition probabilities $P_\pi(s, s') =
\sum_a \pi(a \mid s) P(s' \mid s, a)$, its mean reward in $s$ is $r_\pi(s) = \sum_a \pi(a \mid s)
r(s, a)$, and its discounted value $V^\pi_\gamma$ is the unique solution of $V = r_\pi + \gamma
P_\pi V$. Let $\pi_i$ be stationary stochastic policies, for $i$ in any index set, and for each $i$
fix a real vector $\mu_i$ with $\mu_i P_{\pi_i} = \mu_i$ (a policy may have several stationary
laws). Write $J_\gamma(i) = \sum_s \mu_i(s) V^{\pi_i}_\gamma(s)$ and $\rho_i = \sum_s \mu_i(s)
r_{\pi_i}(s)$, and let $0 \le \gamma' < 1$ be a second discount. Then:

1. $J_\gamma(i) \le J_\gamma(j)$ exactly when $\rho_i \le \rho_j$, for all $i$ and $j$;
2. $J_\gamma(i) \le J_\gamma(j)$ exactly when $J_{\gamma'}(i) \le J_{\gamma'}(j)$, for all $i$ and
   $j$;
3. if $J_\gamma(j) \le J_\gamma(i)$ for every $j$, then $J_{\gamma'}(j) \le J_{\gamma'}(i)$ for
   every $j$.

When every $\mu_i$ is a stationary law, $J_\gamma(i)$ is the mean discounted value of $\pi_i$ on its
own stationary law and $\rho_i$ is its mean reward.

Source: That the mean, under the stationary law of a policy, of its discounted value is its mean
reward divided by $1 - \gamma$, so that the discount does not change the order of policies compared
in this way, is in R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd ed.,
MIT Press (2018), Section 10.4, box *The Futility of Discounting in Continuing Problems*, p. 254
(not read; unverified). Derived here: the statement for any family of policies, each with its own
vector. -/
theorem ranking_on_own_states {ι : Type*} {M : MDP S A ℝ} (hM : M.Stochastic)
    {π : ι → S → A → ℝ} (hπ : ∀ i, IsRowStochastic (π i)) {μ : ι → S → ℝ}
    (hμ : ∀ i s', ∑ s, μ i s * stateKernel M (π i) s s' = μ i s') {γ γ' : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hγ0' : 0 ≤ γ') (hγ1' : γ' < 1) :
    let J : ι → ℝ := fun i ↦ ∑ s, μ i s * stochPolicyValue M γ hM hγ0 hγ1 (π i) (hπ i) s
    let J' : ι → ℝ := fun i ↦ ∑ s, μ i s * stochPolicyValue M γ' hM hγ0' hγ1' (π i) (hπ i) s
    let ρ : ι → ℝ := fun i ↦ ∑ s, μ i s * policyReward M (π i) s
    (∀ i j, J i ≤ J j ↔ ρ i ≤ ρ j) ∧ (∀ i j, J i ≤ J j ↔ J' i ≤ J' j) ∧
    ∀ i, (∀ j, J j ≤ J i) → ∀ j, J' j ≤ J' i := by
  intro J J' ρ
  have hJ : ∀ i, J i = ρ i / (1 - γ) := fun i ↦
    sum_mul_stochPolicyValue_of_stationary hM hγ0 hγ1 (hπ i) (hμ i)
  have hJ' : ∀ i, J' i = ρ i / (1 - γ') := fun i ↦
    sum_mul_stochPolicyValue_of_stationary hM hγ0' hγ1' (hπ i) (hμ i)
  have hrank : ∀ i j, J i ≤ J j ↔ ρ i ≤ ρ j := fun i j ↦ by
    rw [hJ, hJ, div_le_div_iff_of_pos_right (by linarith)]
  have hrank' : ∀ i j, J' i ≤ J' j ↔ ρ i ≤ ρ j := fun i j ↦ by
    rw [hJ', hJ', div_le_div_iff_of_pos_right (by linarith)]
  refine ⟨hrank, fun i j ↦ (hrank i j).trans (hrank' i j).symm, fun i hi j ↦ ?_⟩
  exact (hrank' j i).2 ((hrank j i).1 (hi j))

/-- **In a process with two states, where staying in the first state pays $1$ and moving leads to
the second state, which is never left and pays $2$: for $0 \le \gamma < 1/2$ staying is at least as
good as moving at every state and strictly better at the first state, although its mean value on the
point mass at the first state, one of the stationary laws of its chain, is smaller than the mean
value of moving on the point mass at the second state, the stationary law of its chain; for $1/2 <
\gamma < 1$ moving is better from the first state.** The states and the actions are false and true;
from the state $s$ the action $a$ leads to the state $s \lor a$ with probability $1$, and the reward
is $2$ in the state true, $1$ for the action false in the state false and $0$ for the action true in
the state false. The policy $A$ always plays false (stay) and the policy $B$ always plays true
(move). Let $0 \le \gamma < 1$, $\mu_A$ the point mass at false and $\mu_B$ the point mass at true.
Then:

1. $\mu_A$ is stationary for the chain of $A$, and $\mu_B$ for the chain of $B$;
2. $V^A_\gamma(\mathrm{false}) = 1/(1 - \gamma)$,
   $V^B_\gamma(\mathrm{false}) = 2\gamma/(1 - \gamma)$ and
   $V^A_\gamma(\mathrm{true}) = V^B_\gamma(\mathrm{true}) = 2/(1 - \gamma)$;
3. $\sum_s \mu_A(s) V^A_\gamma(s) = 1/(1 - \gamma)$ and
   $\sum_s \mu_B(s) V^B_\gamma(s) = 2/(1 - \gamma)$;
4. if $\gamma < 1/2$, then $V^B_\gamma \le V^A_\gamma$ at every state,
   $V^B_\gamma(\mathrm{false}) < V^A_\gamma(\mathrm{false})$ and
   $\sum_s \mu_A(s) V^A_\gamma(s) < \sum_s \mu_B(s) V^B_\gamma(s)$;
5. if $\gamma = 1/2$, then $V^A_\gamma(\mathrm{false}) = V^B_\gamma(\mathrm{false})$;
6. if $\gamma > 1/2$, then $V^A_\gamma(\mathrm{false}) < V^B_\gamma(\mathrm{false})$.

Source: derived here: the example and the proof. -/
theorem fixed_start_ranking_depends_on_discount (M : MDP Bool Bool ℝ) (hM : M.Stochastic)
    (hr : ∀ s a, M.reward s a = if s then 2 else if a then 0 else 1)
    (hp : ∀ s a s', M.prob s a s' = if s' = (s || a) then 1 else 0) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) :
    let VA := stochPolicyValue M γ hM hγ0 hγ1 (detPolicy fun _ ↦ false)
      (isRowStochastic_detPolicy _)
    let VB := stochPolicyValue M γ hM hγ0 hγ1 (detPolicy fun _ ↦ true)
      (isRowStochastic_detPolicy _)
    let μA : Bool → ℝ := fun s ↦ if s then 0 else 1
    let μB : Bool → ℝ := fun s ↦ if s then 1 else 0
    (∀ s', ∑ s, μA s * stateKernel M (detPolicy fun _ ↦ false) s s' = μA s') ∧
    (∀ s', ∑ s, μB s * stateKernel M (detPolicy fun _ ↦ true) s s' = μB s') ∧
    VA false = 1 / (1 - γ) ∧ VB false = 2 * γ / (1 - γ) ∧ VA true = 2 / (1 - γ) ∧
    VB true = 2 / (1 - γ) ∧ ∑ s, μA s * VA s = 1 / (1 - γ) ∧ ∑ s, μB s * VB s = 2 / (1 - γ) ∧
    (γ < 1 / 2 → (∀ s, VB s ≤ VA s) ∧ VB false < VA false ∧
      ∑ s, μA s * VA s < ∑ s, μB s * VB s) ∧
    (γ = 1 / 2 → VA false = VB false) ∧ (1 / 2 < γ → VA false < VB false) := by
  intro VA VB μA μB
  have h1 : 0 < 1 - γ := by linarith
  -- The chain and the reward of a deterministic policy.
  have hK : ∀ (σ : Bool → Bool) s s',
      stateKernel M (detPolicy σ) s s' = if s' = (s || σ s) then 1 else 0 := by
    intro σ s s'
    simp only [stateKernel, detPolicy, hp, Fintype.sum_bool]
    generalize σ s = b
    cases s <;> cases s' <;> cases b <;> simp
  have hR : ∀ (σ : Bool → Bool) s, policyReward M (detPolicy σ) s = M.reward s (σ s) := by
    intro σ s
    simp [policyReward, detPolicy]
  -- The values, from the uniqueness of the solution of the Bellman equation.
  have hVA : VA = fun s ↦ if s then 2 / (1 - γ) else 1 / (1 - γ) := by
    refine (eq_chainValue (isRowStochastic_stateKernel hM (isRowStochastic_detPolicy _)) hγ0
      hγ1 fun s ↦ ?_).symm
    cases s <;> simp only [hK, hR, hr, Fintype.sum_bool] <;> simp <;> field_simp <;> ring
  have hVB : VB = fun s ↦ if s then 2 / (1 - γ) else 2 * γ / (1 - γ) := by
    refine (eq_chainValue (isRowStochastic_stateKernel hM (isRowStochastic_detPolicy _)) hγ0
      hγ1 fun s ↦ ?_).symm
    cases s
    · simp only [hK, hR, hr, Fintype.sum_bool]
      simp
      field_simp
    · simp only [hK, hR, hr, Fintype.sum_bool]
      simp
      field_simp
      ring
  have hA0 : VA false = 1 / (1 - γ) := by rw [hVA]; simp
  have hB0 : VB false = 2 * γ / (1 - γ) := by rw [hVB]; simp
  have hA1 : VA true = 2 / (1 - γ) := by rw [hVA]; simp
  have hB1 : VB true = 2 / (1 - γ) := by rw [hVB]; simp
  have hJA : ∑ s, μA s * VA s = 1 / (1 - γ) := by simp [μA, hA0]
  have hJB : ∑ s, μB s * VB s = 2 / (1 - γ) := by simp [μB, hB1]
  refine ⟨fun s' ↦ ?_, fun s' ↦ ?_, hA0, hB0, hA1, hB1, hJA, hJB,
    fun hγ ↦ ⟨fun s ↦ ?_, ?_, ?_⟩, fun hγ ↦ ?_, fun hγ ↦ ?_⟩
  · cases s' <;> simp [μA, hK]
  · cases s' <;> simp [μB, hK]
  · cases s
    · rw [hA0, hB0]
      exact div_le_div_of_nonneg_right (by linarith) h1.le
    · rw [hA1, hB1]
  · rw [hA0, hB0]
    exact div_lt_div_of_pos_right (by linarith) h1
  · rw [hJA, hJB]
    exact div_lt_div_of_pos_right (by norm_num) h1
  · rw [hA0, hB0, hγ]
    norm_num
  · rw [hA0, hB0]
    exact div_lt_div_of_pos_right (by linarith) h1

end Cslib.Algorithms.Lean.MarkovDecision.DiscountOnOwnStates
