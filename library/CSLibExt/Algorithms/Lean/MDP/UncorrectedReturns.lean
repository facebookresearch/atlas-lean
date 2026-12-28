/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BellmanConsistentDistributionShift
public import CSLibExt.Algorithms.Lean.MDP.QBellmanComparison

/-!
# What n-step returns learn from another policy's data

Data come from a policy $\mu$. A learner updates the action value of $(s, a)$ with the first $n$
rewards seen after it and its own estimate $n$ steps later; the actions in between were chosen by
$\mu$, not by the policy $\pi$ that is learned, and nothing corrects for this. What does the learner
converge to?

**Setting.** A Markov decision process with finite sets of states $S$ and actions $A$, real rewards
$r(s, a)$, transition probabilities $P(s, a, s')$ and a discount $0 \le \gamma < 1$; stationary
stochastic policies $\mu$ and $\pi$; action values $Q : S \times A \to \mathbb{R}$ with the supremum
norm. The Bellman operator of a policy $\nu$ is
$(T^\nu Q)(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') \sum_{a'} \nu(a' \mid s') Q(s', a')$, and
$T$ is the Bellman optimality operator. The expected uncorrected $n$-step update is
$U_n = (T^\mu)^{n-1} T^\pi$, and with the best action instead of $\pi$ it is
$U^*_n = (T^\mu)^{n-1} T$, for $n \ge 1$.

* `uncorrected`, `uncorrectedMax`: the operators $U_n$ and $U^*_n$.
* `contracting`: for $n \ge 1$ both contract with factor $\gamma^n$.
* `uncorrectedValue`, `uncorrectedMaxValue`: their fixed points $Q_n$ and $Q^*_n$, for $n \ge 1$.
* `clock`, `clockPolicy`, `clock_stochastic`: the process with a clock modulo $n$, and the policy
  that plays $\pi$ at clock $0$ and $\mu$ otherwise.
* `periodic_policy_value`: for $n \ge 1$, $Q_n$ is the action value of the policy that after the
  first action follows $\mu$ for $n - 1$ steps, then $\pi$ once, and repeats this.
* `best_choice_every_nth`: for $n \ge 1$, $Q^*_n$ is the largest of the $Q_n$ over all stationary
  stochastic policies $\pi$, and some $\pi$ attains it.
* `distance_to_target`: for $n \ge 1$, $\lVert Q_n - Q^\pi \rVert$ is at most
  $(1 - \gamma^{n-1}) / ((1 - \gamma)(1 - \gamma^n))$ times $\lVert T^\mu Q^\pi - Q^\pi \rVert$, and
  the same holds for $Q^*_n$ and the optimal action value $Q^*$.
* `exact_cases`: $Q_1 = Q^\pi$, $Q^*_1 = Q^*$, and $Q_n = Q^\pi$ for every $n \ge 1$ when
  $\mu = \pi$.
* `fewer_choices`: for $n, m \ge 1$, $Q^*_n \le Q^*$, and $Q^*_m \le Q^*_n$ when $n$ divides $m$.
* `coin`, `coin_stochastic`, `halfHalf`: one state and two actions paying $1$ and $0$, and the
  policy that picks each with probability $1/2$.
* `one_state_example`: in that process, with $\mu$ picking each action with probability $1/2$, $\pi$
  always the first action, $0 \le \gamma < 1$ and $n \ge 1$:
  $Q_n(a) = Q^*_n(a) = r(a) + \gamma / (2(1 - \gamma)) + \gamma^n / (2(1 - \gamma^n))$, which tends
  to the action value of $\mu$, and the distance bound is attained.

**Reading.** For $n \ge 1$ the operators of uncorrected $n$-step returns contract with factor
$\gamma^n$, faster for longer returns, but their fixed point is the action value of a policy that
follows the data policy $\mu$ at $n - 1$ of every $n$ steps and $\pi$ at one of them: the data
policy is not corrected. The distance to the action value of $\pi$ is at most the factor
$(1 - \gamma^{n-1}) / ((1 - \gamma)(1 - \gamma^n))$ times the one-step change
$\lVert T^\mu Q^\pi - Q^\pi \rVert$, which is $0$ when $\mu = \pi$; the factor is $0$ for $n = 1$
and tends to $1 / (1 - \gamma)$ as $n \to \infty$ (not formalized), and the one-state example
attains the bound for every $n \ge 1$. With the best action in place of $\pi$, the fixed point is
the best value among agents that choose by a stationary rule at every $n$-th step and follow $\mu$
in between; when $n$ divides $m$, choosing every $m$-th step is not better. So the length of the
return trades speed against target. The operators act on exact values: no noise, no learning rate.

Not claimed: noise of sampled returns, learning rates and function approximation; that corrected
methods are better in practice; the comparison of $Q^*_m$ and $Q^*_n$ when $n$ does not divide $m$;
choices that depend on the clock or on the history.

## References

* C. J. C. H. Watkins and P. Dayan, *Technical Note: Q-Learning*, Machine Learning 8 (1992), 279-292
  (not read; unverified).
* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16
  (1994), 185-202 (not read; unverified).
* M. L. Puterman, *Markov Decision Processes*, Theorem 6.2.3 and Section 6.3 (not read; unverified).
* Bellman 1957 (not read; unverified).
* A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and Algorithms*,
  https://rltheorybook.github.io/rltheorybook_AJKS_V3.pdf, Theorems 1.7 and 1.8 (not read;
  unverified).
* A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, working draft of June 27, 2026, Section 1.1.1 and Theorem 1.7 (Section 1.1.3), pp.
  3–7 (the source works with rewards in $[0, 1]$ and defines the optimal value as a supremum) (not
  read; unverified).
* M. Rowland, W. Dabney and R. Munos, *Adaptive trade-offs in off-policy learning*, AISTATS (2020),
  PMLR 108, 34-44 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.UncorrectedReturns

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Filter Topology

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- **The uncorrected $n$-step operator.** For a Markov decision process with finite sets of states
$S$ and actions $A$, real rewards $r(s, a)$ and real transition values $P(s, a, s')$, a real
$\gamma$ and stationary stochastic policies $\mu$ and $\pi$, the operator
$U_n Q = (T^\mu)^{n-1} T^\pi Q$ on functions $Q : S \times A \to \mathbb{R}$, where
$(T^\nu Q)(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') \sum_{a'} \nu(a' \mid s') Q(s', a')$ is
the Bellman operator of a stationary stochastic policy $\nu$. It takes $n - 1$ steps with $\mu$ and
then uses $\pi$ once; for $n = 0$ it is $T^\pi$.

Source: introduced here. Background: M. Rowland, W. Dabney and R. Munos, *Adaptive trade-offs in
off-policy learning*, AISTATS (2020), PMLR 108, 34–44 (not read; unverified). -/
noncomputable def uncorrected (M : MDP S A ℝ) (γ : ℝ) (μ π : StochasticPolicy S A) (n : ℕ)
    (Q : S × A → ℝ) : S × A → ℝ :=
  (stochQBellman M γ μ)^[n - 1] (stochQBellman M γ π Q)

/-- **The uncorrected $n$-step optimality operator.** For a Markov decision process with finite sets
of states $S$ and actions $A$, the actions nonempty, real rewards and real transition values, a real
$\gamma$ and a stationary stochastic policy $\mu$, the operator $U^*_n Q = (T^\mu)^{n-1} T Q$, where
$(T Q)(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') \max_{a'} Q(s', a')$ is the Bellman optimality
operator. It takes $n - 1$ steps with $\mu$ and then uses the best action once; for $n = 0$ it is
$T$.

Source: introduced here. -/
noncomputable def uncorrectedMax (M : MDP S A ℝ) (γ : ℝ) (μ : StochasticPolicy S A) (n : ℕ)
    (Q : S × A → ℝ) : S × A → ℝ :=
  (stochQBellman M γ μ)^[n - 1] (qBellman M γ Q)

omit [Fintype S] [Nonempty A] in
-- The policy average of action values is monotone.
private theorem expect_mono (μ : StochasticPolicy S A) {Q Q' : S × A → ℝ} (h : Q ≤ Q') :
    μ.expect Q ≤ μ.expect Q' := fun x =>
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h (x, a)) (μ.prob_nonneg x a)

omit [Nonempty A] in
-- The Bellman operator of a stochastic policy on action values is monotone.
private theorem stochQBellman_mono {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (μ : StochasticPolicy S A) : Monotone (stochQBellman M γ μ) := by
  intro Q Q' h p
  obtain ⟨x, a⟩ := p
  rw [stochQBellman_apply, stochQBellman_apply]
  exact qValue_mono hM hγ0 (expect_mono μ h) x a

omit [Nonempty A] in
-- The Bellman operator of a stochastic policy on action values is `γ`-Lipschitz in the sup
-- metric.
private theorem stochQBellman_lipschitz {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (μ : StochasticPolicy S A) :
    LipschitzWith γ.toNNReal (stochQBellman M γ μ) := by
  refine LipschitzWith.of_dist_le_mul fun Q Q' => ?_
  rw [Real.coe_toNNReal _ hγ0, dist_pi_le_iff (mul_nonneg hγ0 dist_nonneg)]
  intro p
  obtain ⟨x, a⟩ := p
  rw [Real.dist_eq, stochQBellman_apply, stochQBellman_apply]
  refine abs_qValue_sub_le hM hγ0 (fun y => ?_) x a
  have hb : ∀ b, |Q (y, b) - Q' (y, b)| ≤ dist Q Q' := fun b => by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist _ _ _
  calc |μ.expect Q y - μ.expect Q' y|
      = |∑ b, μ.prob y b * (Q (y, b) - Q' (y, b))| := by
        simp only [StochasticPolicy.expect, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ b, μ.prob y b * |Q (y, b) - Q' (y, b)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
        rw [abs_mul, abs_of_nonneg (μ.prob_nonneg y b)]
    _ ≤ ∑ b, μ.prob y b * dist Q Q' :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hb b) (μ.prob_nonneg y b)
    _ = dist Q Q' := by rw [← Finset.sum_mul, StochasticPolicy.sum_prob, one_mul]

omit [Nonempty A] in
-- A Lipschitz bound with factor below `1` for an iterate.
private theorem contracting_iterate {f : (S × A → ℝ) → (S × A → ℝ)} {K : NNReal}
    (hf : ContractingWith K f) {k : ℕ} (hk : k ≠ 0) : ContractingWith (K ^ k) f^[k] :=
  ⟨pow_lt_one₀ (by simp) hf.1 hk, hf.2.iterate k⟩

omit [Nonempty A] in
-- A function below its image under a monotone contraction lies below the fixed point.
private theorem le_fixedPoint {g : (S × A → ℝ) → (S × A → ℝ)} {K : NNReal}
    (hg : ContractingWith K g) (hmono : Monotone g) {x : S × A → ℝ} (hx : x ≤ g x) :
    x ≤ ContractingWith.fixedPoint g hg := by
  have hle : ∀ k, x ≤ g^[k] x := by
    intro k
    induction k with
    | zero => exact le_refl x
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hx.trans (hmono ih)
  have ht := ContractingWith.tendsto_iterate_fixedPoint hg x
  intro p
  exact ge_of_tendsto' ((continuous_apply p).continuousAt.tendsto.comp ht) fun k => hle k p

omit [Fintype S] [Fintype A] [Nonempty A] in
-- Iterates of a monotone operator below another operator stay below its iterates.
private theorem iterate_le_iterate {F G : (S × A → ℝ) → (S × A → ℝ)} (hF : Monotone F)
    (hFG : ∀ x, F x ≤ G x) : ∀ (k : ℕ) (x : S × A → ℝ), F^[k] x ≤ G^[k] x := by
  intro k
  induction k with
  | zero => intro x; exact le_refl x
  | succ k ih =>
    intro x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hF (ih x)).trans (hFG _)

/-- **For a finite process with transition probabilities, $0 \le \gamma < 1$, $n \ge 1$ and
stationary stochastic policies $\mu$ and $\pi$, the uncorrected $n$-step operators contract with
factor $\gamma^n$ in the supremum norm.** Let $M$ be a Markov decision process with finite sets of
states $S$ and actions $A$, the actions nonempty, real rewards $r(s, a)$ and transition
probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$
and let $\mu$ and $\pi$ be stationary stochastic policies. Then $\gamma^n < 1$ and, for all
$Q, Q' : S \times A \to \mathbb{R}$,

$$
\lVert U_n Q - U_n Q' \rVert \le \gamma^n \lVert Q - Q' \rVert, \qquad
\lVert U^*_n Q - U^*_n Q' \rVert \le \gamma^n \lVert Q - Q' \rVert,
$$

where $U_n = (T^\mu)^{n-1} T^\pi$ and $U^*_n = (T^\mu)^{n-1} T$.

Source: derived here, except that for $n = 1$ the contraction of the Bellman optimality operator
with factor $\gamma$ is a case of Tsitsiklis (1994), Section 7 (in cost form) (not read;
unverified); M. L. Puterman, *Markov Decision Processes*, Theorem 6.2.3 (not read; unverified). -/
theorem contracting {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (μ π : StochasticPolicy S A) {n : ℕ} (hn : 1 ≤ n) :
    ContractingWith (γ ^ n).toNNReal (uncorrected M γ μ π n) ∧
      ContractingWith (γ ^ n).toNNReal (uncorrectedMax M γ μ n) := by
  have hK : (γ ^ n).toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (pow_nonneg hγ0 n), NNReal.coe_one]
    exact pow_lt_one₀ hγ0 hγ1 (by omega)
  have hpow : (γ ^ n).toNNReal = γ.toNNReal ^ (n - 1) * γ.toNNReal := by
    rw [Real.toNNReal_pow hγ0, ← pow_succ, Nat.sub_add_cancel hn]
  have hT := stochQBellman_lipschitz hM hγ0 μ
  refine ⟨⟨hK, ?_⟩, ⟨hK, ?_⟩⟩
  · rw [hpow]
    exact (hT.iterate (n - 1)).comp (stochQBellman_lipschitz hM hγ0 π)
  · rw [hpow]
    exact (hT.iterate (n - 1)).comp (qBellman_contracting hM hγ0 hγ1).2

/-- **The fixed point of the uncorrected operator.** For a finite process with transition
probabilities, $0 \le \gamma < 1$, $n \ge 1$ and stationary stochastic policies $\mu$ and $\pi$, the
unique $Q_n$ with $(T^\mu)^{n-1} T^\pi Q_n = Q_n$, from the Banach fixed point theorem.

Source: introduced here. -/
noncomputable def uncorrectedValue {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (μ π : StochasticPolicy S A) {n : ℕ} (hn : 1 ≤ n) : S × A → ℝ :=
  ContractingWith.fixedPoint _ (contracting hM hγ0 hγ1 μ π hn).1

/-- **The fixed point of the uncorrected optimality operator.** For a finite process with transition
probabilities, $0 \le \gamma < 1$, $n \ge 1$ and a stationary stochastic policy $\mu$, the unique
$Q^*_n$ with $(T^\mu)^{n-1} T Q^*_n = Q^*_n$, from the Banach fixed point theorem.

Source: introduced here. -/
noncomputable def uncorrectedMaxValue {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : StochasticPolicy S A) {n : ℕ} (hn : 1 ≤ n) :
    S × A → ℝ :=
  ContractingWith.fixedPoint _ (contracting hM hγ0 hγ1 μ μ hn).2

/-- **The process with a clock modulo $n$.** For a Markov decision process $M$ with states $S$ and
actions $A$ and a number $n$, the process on the states $(s, k)$ with $k \in \{0, \dots, n - 1\}$,
with the reward $r(s, a)$ and the transition value $P(s, a, s')$ to $(s', k + 1 \bmod n)$ and $0$ to
the other clocks.

Source: introduced here. -/
def clock (M : MDP S A ℝ) (n : ℕ) : MDP (S × Fin n) A ℝ where
  reward s a := M.reward s.1 a
  prob s a s' := M.prob s.1 a s'.1 * if s'.2 = finRotate n s.2 then 1 else 0

/-- **The policy that plays $\pi$ at clock $0$ and $\mu$ otherwise.** On the process with a clock
modulo $n$, the stationary stochastic policy that plays $\pi(\cdot \mid s)$ in the state $(s, 0)$
and $\mu(\cdot \mid s)$ in the states $(s, k)$ with $k \ne 0$.

Source: introduced here. -/
noncomputable def clockPolicy (μ π : StochasticPolicy S A) (n : ℕ) :
    StochasticPolicy (S × Fin n) A :=
  fun s => if s.2.val = 0 then π s.1 else μ s.1

omit [Fintype A] [Nonempty A] in
/-- **The process with a clock has transition probabilities.** If the transition values of $M$ are
nonnegative and sum to $1$, so are those of the process with a clock modulo $n$.

Source: derived here. -/
theorem clock_stochastic {M : MDP S A ℝ} (hM : M.Stochastic) (n : ℕ) :
    (clock M n).Stochastic := by
  refine ⟨fun s a s' => mul_nonneg (hM.1 _ _ _) (by split_ifs <;> norm_num), fun s a => ?_⟩
  change ∑ s' : S × Fin n, M.prob s.1 a s'.1 * (if s'.2 = finRotate n s.2 then 1 else 0) = 1
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  simp [hM.2]

omit [Nonempty A] in
-- The Bellman operator of the clock process at clock `k` is a Bellman operator of the original
-- process, applied to the action values at the next clock.
private theorem stochQBellman_clock (M : MDP S A ℝ) (γ : ℝ) (μ π : StochasticPolicy S A)
    (n : ℕ) (W : (S × Fin n) × A → ℝ) (s : S) (k : Fin n) (a : A) :
    stochQBellman (clock M n) γ (clockPolicy μ π n) W ((s, k), a) =
      stochQBellman M γ (if (finRotate n k).val = 0 then π else μ)
        (fun p => W ((p.1, finRotate n k), p.2)) (s, a) := by
  rw [stochQBellman_apply, stochQBellman_apply]
  simp only [qValue, clock]
  congr 2
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (finRotate n k)]
  · simp only [ite_true, mul_one]
    congr 1
    by_cases h : (finRotate n k).val = 0
    · simp only [StochasticPolicy.expect, StochasticPolicy.prob, clockPolicy, h, ite_true]
    · simp only [StochasticPolicy.expect, StochasticPolicy.prob, clockPolicy, h, ite_false]
  · intro j _ hj
    simp only [hj, ite_false, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **For a finite process with transition probabilities, $0 \le \gamma < 1$, $n \ge 1$ and
stationary stochastic policies $\mu$ and $\pi$, the fixed point of the uncorrected operator is the
action value of the policy that after the first action follows $\mu$ for $n - 1$ steps, then $\pi$
once, and repeats this.** Let $M$ be a Markov decision process with finite sets of states $S$ and
actions $A$, the actions nonempty, real rewards $r(s, a)$ and transition probabilities $P(s, a, s')$
that are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$ and let $\mu$ and $\pi$ be
stationary stochastic policies. Write $Q_n$ for the fixed point of $(T^\mu)^{n-1} T^\pi$. The
process with a clock modulo $n$ has the states $(s, k)$ with $k \in \{0, \dots, n - 1\}$, the
rewards $r(s, a)$ and the transition probabilities $P(s, a, s')$ from $(s, k)$ to
$(s', k + 1 \bmod n)$. Write $Q^\nu_n((s, k), a)$ for the action value, in that process, of the
policy $\nu$ that plays $\pi$ at clock $0$ and $\mu$ at the other clocks.

1. For every clock $k$ and every pair $(s, a)$,
   $Q^\nu_n((s, k), a) = ((T^\mu)^{n-1-k} T^\pi Q_n)(s, a)$.
2. $Q_n(s, a) = Q^\nu_n((s, 0), a)$ for every pair $(s, a)$.

From clock $0$ the clock is back at $0$ after every $n$ steps, so after the first action $\nu$ plays
$\mu$ for $n - 1$ steps and then $\pi$ once.

Source: derived here. -/
theorem periodic_policy_value [DecidableEq S] {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ π : StochasticPolicy S A) {n : ℕ} (hn : 1 ≤ n) :
    (∀ (k : Fin n) (s : S) (a : A),
      stochQValue (clock_stochastic hM n) hγ0 hγ1 (clockPolicy μ π n) (s, k) a =
        (stochQBellman M γ μ)^[n - 1 - k]
          (stochQBellman M γ π (uncorrectedValue hM hγ0 hγ1 μ π hn)) (s, a)) ∧
    ∀ (s : S) (a : A), uncorrectedValue hM hγ0 hγ1 μ π hn (s, a) =
      stochQValue (clock_stochastic hM n) hγ0 hγ1 (clockPolicy μ π n) (s, ⟨0, hn⟩) a := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set Qn := uncorrectedValue hM hγ0 hγ1 μ π hn with hQn
  have hfix : (stochQBellman M γ μ)^[m] (stochQBellman M γ π Qn) = Qn := by
    have h : uncorrected M γ μ π (m + 1) Qn = Qn :=
      ContractingWith.fixedPoint_isFixedPt (contracting hM hγ0 hγ1 μ π hn).1
    simpa only [uncorrected, Nat.add_sub_cancel] using h
  set W : (S × Fin (m + 1)) × A → ℝ := fun p =>
    (stochQBellman M γ μ)^[m + 1 - 1 - p.1.2] (stochQBellman M γ π Qn) (p.1.1, p.2) with hW
  have hWfix : stochQBellman (clock M (m + 1)) γ (clockPolicy μ π (m + 1)) W = W := by
    funext p
    obtain ⟨⟨s, k⟩, a⟩ := p
    rw [stochQBellman_clock]
    by_cases hk : k = Fin.last m
    · subst hk
      rw [finRotate_last]
      simp only [Fin.val_zero, ite_true, hW, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self,
        Function.iterate_zero, id_eq, Nat.sub_zero]
      rw [hfix]
    · have hrot : ((finRotate (m + 1) k : Fin (m + 1)) : ℕ) = k + 1 :=
        coe_finRotate_of_ne_last hk
      have hklt : (k : ℕ) < m := by
        have := Fin.val_lt_last hk
        simpa using this
      have hne : ((finRotate (m + 1) k : Fin (m + 1)) : ℕ) ≠ 0 := by omega
      rw [ite_eq_right hne]
      simp only [hW, hrot]
      have e : m + 1 - 1 - (k : ℕ) = (m + 1 - 1 - ((k : ℕ) + 1)) + 1 := by omega
      rw [e, Function.iterate_succ_apply']
  have hval := (stochQBellman_eq_self_iff (clock_stochastic hM (m + 1)) hγ0 hγ1 _ W).1 hWfix
  refine ⟨fun k s a => (congrFun hval ((s, k), a)).symm, fun s a => ?_⟩
  have h0 := congrFun hval ((s, ⟨0, hn⟩), a)
  simp only [hW, Nat.add_sub_cancel, Nat.sub_zero] at h0
  rw [hfix] at h0
  exact h0

/-- **For a finite process with transition probabilities, $0 \le \gamma < 1$, $n \ge 1$ and a
stationary stochastic policy $\mu$, the fixed point of the uncorrected optimality operator is the
largest of the fixed points of the uncorrected operators of all stationary stochastic policies
$\pi$, and some policy attains it.** Let $M$ be a Markov decision process with finite sets of states
$S$ and actions $A$, the actions nonempty, real rewards $r(s, a)$ and transition probabilities
$P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$ and let $\mu$ be
a stationary stochastic policy. Write $Q^*_n$ for the fixed point of $(T^\mu)^{n-1} T$ and $Q^\pi_n$
for the fixed point of $(T^\mu)^{n-1} T^\pi$.

1. $Q^\pi_n \le Q^*_n$ at every pair, for every stationary stochastic policy $\pi$.
2. Some stationary stochastic policy $\pi$ has $Q^\pi_n = Q^*_n$.

Source: derived here, except that for $n = 1$ item 1 follows from AJKS Theorem 1.7, for stationary
policies (A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
Algorithms*) (not read; unverified), and item 2, the existence of a stationary policy whose action
value is $Q^*$, follows from A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun,
*Reinforcement Learning: Theory and Algorithms*, working draft of June 27, 2026, Section 1.1.1 and
Theorem 1.7 (Section 1.1.3), pp. 3–7 (the source works with rewards in $[0, 1]$ and defines the
optimal value as a supremum) (not read; unverified), and from the optimality of a policy that is
greedy for the optimal value: Puterman, *Markov Decision Processes*, Section 6.3 (not read;
unverified); Bellman 1957 (not read; unverified). -/
theorem best_choice_every_nth {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (μ : StochasticPolicy S A) {n : ℕ} (hn : 1 ≤ n) :
    (∀ π : StochasticPolicy S A,
      uncorrectedValue hM hγ0 hγ1 μ π hn ≤ uncorrectedMaxValue hM hγ0 hγ1 μ hn) ∧
    ∃ π : StochasticPolicy S A,
      uncorrectedValue hM hγ0 hγ1 μ π hn = uncorrectedMaxValue hM hγ0 hγ1 μ hn := by
  have hc := (contracting hM hγ0 hγ1 μ μ hn).2
  have hmonoU : Monotone (uncorrectedMax M γ μ n) :=
    ((stochQBellman_mono hM hγ0 μ).iterate (n - 1)).comp (qBellman_mono hM hγ0)
  constructor
  · intro π
    have hY : uncorrected M γ μ π n (uncorrectedValue hM hγ0 hγ1 μ π hn) =
        uncorrectedValue hM hγ0 hγ1 μ π hn :=
      ContractingWith.fixedPoint_isFixedPt (contracting hM hγ0 hγ1 μ π hn).1
    refine le_fixedPoint hc hmonoU ?_
    calc uncorrectedValue hM hγ0 hγ1 μ π hn
        = uncorrected M γ μ π n (uncorrectedValue hM hγ0 hγ1 μ π hn) := hY.symm
      _ ≤ uncorrectedMax M γ μ n (uncorrectedValue hM hγ0 hγ1 μ π hn) :=
        ((stochQBellman_mono hM hγ0 μ).iterate (n - 1))
          ((qBellman_eq_max_stochQBellman hM.1 hγ0 _).1 π)
  · obtain ⟨π, hπ⟩ := (qBellman_eq_max_stochQBellman hM.1 hγ0
      (uncorrectedMaxValue hM hγ0 hγ1 μ hn)).2.2
    refine ⟨π, (ContractingWith.fixedPoint_unique (contracting hM hγ0 hγ1 μ π hn).1 ?_).symm⟩
    change (stochQBellman M γ μ)^[n - 1] (stochQBellman M γ π _) = _
    rw [hπ]
    exact ContractingWith.fixedPoint_isFixedPt hc

omit [Nonempty A] in
-- Distance from a fixed point of `U` to `Q` when `U Q` is an iterate of a `γ`-Lipschitz `T`.
private theorem dist_fixedPoint_le {T U : (S × A → ℝ) → (S × A → ℝ)} {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : LipschitzWith γ.toNNReal T)
    (hU : ContractingWith (γ ^ n).toNNReal U) {Q : S × A → ℝ} (hUQ : U Q = T^[n - 1] Q) :
    ‖ContractingWith.fixedPoint U hU - Q‖ ≤
      (1 - γ ^ (n - 1)) / ((1 - γ) * (1 - γ ^ n)) * ‖T Q - Q‖ := by
  set d := dist (T Q) Q with hd
  have hiter : ∀ k, dist (T^[k] Q) Q ≤ (∑ j ∈ Finset.range k, γ ^ j) * d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply, Finset.sum_range_succ, add_mul]
      have hk : dist (T^[k] (T Q)) (T^[k] Q) ≤ γ ^ k * d := by
        have := (hT.iterate k).dist_le_mul (T Q) Q
        rwa [NNReal.coe_pow, Real.coe_toNNReal _ hγ0] at this
      linarith [dist_triangle (T^[k] (T Q)) (T^[k] Q) Q, hd]
  set X := ContractingWith.fixedPoint U hU with hX
  have hfix : U X = X := ContractingWith.fixedPoint_isFixedPt hU
  have hUl : dist (U X) (U Q) ≤ γ ^ n * dist X Q := by
    have := hU.2.dist_le_mul X Q
    rwa [Real.coe_toNNReal _ (pow_nonneg hγ0 n)] at this
  have key : (1 - γ ^ n) * dist X Q ≤ (∑ j ∈ Finset.range (n - 1), γ ^ j) * d := by
    have h1 := dist_triangle (U X) (U Q) Q
    rw [hfix, hUQ] at h1
    rw [hfix, hUQ] at hUl
    linarith [hiter (n - 1)]
  have hS : (∑ j ∈ Finset.range (n - 1), γ ^ j) * (1 - γ) = 1 - γ ^ (n - 1) :=
    geom_sum_mul_neg γ (n - 1)
  have hpos1 : 0 < 1 - γ := by linarith
  have hposn : 0 < 1 - γ ^ n := by linarith [pow_lt_one₀ hγ0 hγ1 (show n ≠ 0 by omega)]
  rw [← dist_eq_norm, ← dist_eq_norm, ← hd, div_mul_eq_mul_div,
    le_div_iff₀ (mul_pos hpos1 hposn)]
  calc dist X Q * ((1 - γ) * (1 - γ ^ n)) = (1 - γ) * ((1 - γ ^ n) * dist X Q) := by ring
    _ ≤ (1 - γ) * ((∑ j ∈ Finset.range (n - 1), γ ^ j) * d) :=
        mul_le_mul_of_nonneg_left key hpos1.le
    _ = (1 - γ ^ (n - 1)) * d := by rw [← hS]; ring

/-- **For a finite process with transition probabilities, $0 \le \gamma < 1$, $n \ge 1$ and
stationary stochastic policies $\mu$ and $\pi$, the fixed point of the uncorrected operator lies
within $(1 - \gamma^{n-1}) / ((1 - \gamma)(1 - \gamma^n))$ times $\lVert T^\mu Q^\pi - Q^\pi \rVert$
of the action value $Q^\pi$ of $\pi$, and the fixed point of the uncorrected optimality operator
within the same factor times $\lVert T^\mu Q^* - Q^* \rVert$ of the optimal action value $Q^*$.**
Let $M$ be a Markov decision process with finite sets of states $S$ and actions $A$, the actions
nonempty, real rewards $r(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and
sum to $1$ over $s'$, let $0 \le \gamma < 1$ and let $\mu$ and $\pi$ be stationary stochastic
policies. Write $U_n = (T^\mu)^{n-1} T^\pi$ and $U^*_n = (T^\mu)^{n-1} T$ for the uncorrected
operators, $Q_n$ and $Q^*_n$ for their fixed points, $Q^\pi$ for the action value of $\pi$ and $Q^*$
for the optimal action value; norms are supremum norms over $S \times A$.

$$
\lVert Q_n - Q^\pi \rVert \le \frac{1 - \gamma^{n-1}}{(1 - \gamma)(1 - \gamma^n)}
  \lVert T^\mu Q^\pi - Q^\pi \rVert, \qquad
\lVert Q^*_n - Q^* \rVert \le \frac{1 - \gamma^{n-1}}{(1 - \gamma)(1 - \gamma^n)}
  \lVert T^\mu Q^* - Q^* \rVert.
$$

Source: derived here. -/
theorem distance_to_target [DecidableEq S] {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (μ π : StochasticPolicy S A) {n : ℕ} (hn : 1 ≤ n) :
    ‖uncorrectedValue hM hγ0 hγ1 μ π hn - Function.uncurry (stochQValue hM hγ0 hγ1 π)‖ ≤
      (1 - γ ^ (n - 1)) / ((1 - γ) * (1 - γ ^ n)) *
        ‖stochQBellman M γ μ (Function.uncurry (stochQValue hM hγ0 hγ1 π)) -
          Function.uncurry (stochQValue hM hγ0 hγ1 π)‖ ∧
    ‖uncorrectedMaxValue hM hγ0 hγ1 μ hn - optimalQ M γ hM hγ0 hγ1‖ ≤
      (1 - γ ^ (n - 1)) / ((1 - γ) * (1 - γ ^ n)) *
        ‖stochQBellman M γ μ (optimalQ M γ hM hγ0 hγ1) - optimalQ M γ hM hγ0 hγ1‖ := by
  have hfixπ : stochQBellman M γ π (Function.uncurry (stochQValue hM hγ0 hγ1 π)) =
      Function.uncurry (stochQValue hM hγ0 hγ1 π) :=
    (stochQBellman_eq_self_iff hM hγ0 hγ1 π _).2 rfl
  refine ⟨dist_fixedPoint_le hγ0 hγ1 hn (stochQBellman_lipschitz hM hγ0 μ)
      (contracting hM hγ0 hγ1 μ π hn).1 ?_,
    dist_fixedPoint_le hγ0 hγ1 hn (stochQBellman_lipschitz hM hγ0 μ)
      (contracting hM hγ0 hγ1 μ μ hn).2 ?_⟩
  · change (stochQBellman M γ μ)^[n - 1] (stochQBellman M γ π _) = _
    rw [hfixπ]
  · change (stochQBellman M γ μ)^[n - 1] (qBellman M γ _) = _
    rw [qBellman_optimalQ hM hγ0 hγ1]

/-- **For a finite process with transition probabilities, $0 \le \gamma < 1$ and stationary
stochastic policies $\mu$ and $\pi$, the one-step fixed points are the action value of $\pi$ and the
optimal action value, and for $\mu = \pi$ the fixed point is the action value of $\pi$ for every
$n \ge 1$.** Let $M$ be a Markov decision process with finite sets of states $S$ and actions $A$,
the actions nonempty, real rewards $r(s, a)$ and transition probabilities $P(s, a, s')$ that are
nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$ and let $\mu$ and $\pi$ be stationary
stochastic policies. Write $U_n = (T^\mu)^{n-1} T^\pi$ and $U^*_n = (T^\mu)^{n-1} T$ for the
uncorrected operators, $Q_n$ and $Q^*_n$ for their fixed points, $Q^\pi$ for the action value of
$\pi$ and $Q^*$ for the optimal action value; norms are supremum norms over $S \times A$.

1. $Q_1 = Q^\pi$.
2. $Q^*_1 = Q^*$.
3. If $\mu = \pi$, then $Q_n = Q^\pi$ for every $n \ge 1$.

Source: derived here, except that item 2 is a case of the definition of the optimal action values as
the unique fixed point of the Bellman optimality operator, Watkins and Dayan (1992), Section 2
($Q^* \equiv Q^{\pi^*}$) (not read; unverified); Tsitsiklis (1994), Theorem 4 (in cost form:
$c = -r$, with min for max) (not read; unverified); and of the uniqueness of that fixed point,
Agarwal, Jiang, Kakade and Sun, *Reinforcement Learning: Theory and Algorithms*, Theorem 1.8 (not
read; unverified). -/
theorem exact_cases [DecidableEq S] {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (μ π : StochasticPolicy S A) {n : ℕ} (hn : 1 ≤ n) :
    uncorrectedValue hM hγ0 hγ1 μ π le_rfl = Function.uncurry (stochQValue hM hγ0 hγ1 π) ∧
    uncorrectedMaxValue hM hγ0 hγ1 μ le_rfl = optimalQ M γ hM hγ0 hγ1 ∧
    uncorrectedValue hM hγ0 hγ1 π π hn = Function.uncurry (stochQValue hM hγ0 hγ1 π) := by
  have hfixπ : stochQBellman M γ π (Function.uncurry (stochQValue hM hγ0 hγ1 π)) =
      Function.uncurry (stochQValue hM hγ0 hγ1 π) :=
    (stochQBellman_eq_self_iff hM hγ0 hγ1 π _).2 rfl
  refine ⟨?_, ?_, ?_⟩
  · have h := ContractingWith.fixedPoint_isFixedPt (contracting hM hγ0 hγ1 μ π le_rfl).1
    exact (stochQBellman_eq_self_iff hM hγ0 hγ1 π _).1 h
  · have h := ContractingWith.fixedPoint_isFixedPt (contracting hM hγ0 hγ1 μ μ le_rfl).2
    exact eq_optimalQ_of_qBellman_eq hM hγ0 hγ1 h
  · refine (ContractingWith.fixedPoint_unique (contracting hM hγ0 hγ1 π π hn).1 ?_).symm
    change (stochQBellman M γ π)^[n - 1] (stochQBellman M γ π _) = _
    rw [hfixπ]
    exact Function.IsFixedPt.iterate hfixπ (n - 1)

/-- **For a finite process with transition probabilities, $0 \le \gamma < 1$, a stationary
stochastic policy $\mu$ and $n, m \ge 1$, the fixed point of the uncorrected optimality operator
lies below the optimal action value, and when $n$ divides $m$ choosing every $m$-th step is not
better than choosing every $n$-th step.** Let $M$ be a Markov decision process with finite sets of
states $S$ and actions $A$, the actions nonempty, real rewards $r(s, a)$ and transition
probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$
and let $\mu$ be a stationary stochastic policy. Write $Q^*_n$ for the fixed point of
$(T^\mu)^{n-1} T$ and $Q^*$ for the optimal action value.

1. $Q^*_n \le Q^*$ at every pair.
2. If $n$ divides $m$, then $Q^*_m \le Q^*_n$ at every pair.

Source: derived here. -/
theorem fewer_choices {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (μ : StochasticPolicy S A) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    uncorrectedMaxValue hM hγ0 hγ1 μ hn ≤ optimalQ M γ hM hγ0 hγ1 ∧
    (n ∣ m → uncorrectedMaxValue hM hγ0 hγ1 μ hm ≤ uncorrectedMaxValue hM hγ0 hγ1 μ hn) := by
  have hTmono := qBellman_mono hM hγ0 (M := M)
  have hμmono := stochQBellman_mono hM hγ0 μ
  have hμT : ∀ x, stochQBellman M γ μ x ≤ qBellman M γ x := fun x =>
    (qBellman_eq_max_stochQBellman hM.1 hγ0 x).1 μ
  refine ⟨?_, fun ⟨k, hk⟩ => ?_⟩
  · have hg := contracting_iterate (qBellman_contracting hM hγ0 hγ1) (k := n) (by omega)
    have hopt : optimalQ M γ hM hγ0 hγ1 = ContractingWith.fixedPoint _ hg :=
      ContractingWith.fixedPoint_unique hg
        (Function.IsFixedPt.iterate (qBellman_optimalQ hM hγ0 hγ1) n)
    rw [hopt]
    refine le_fixedPoint hg (hTmono.iterate n) ?_
    have hX := ContractingWith.fixedPoint_isFixedPt (contracting hM hγ0 hγ1 μ μ hn).2
    calc uncorrectedMaxValue hM hγ0 hγ1 μ hn
        = (stochQBellman M γ μ)^[n - 1] (qBellman M γ (uncorrectedMaxValue hM hγ0 hγ1 μ hn)) :=
          hX.symm
      _ ≤ (qBellman M γ)^[n - 1] (qBellman M γ (uncorrectedMaxValue hM hγ0 hγ1 μ hn)) :=
          iterate_le_iterate hμmono hμT _ _
      _ = (qBellman M γ)^[n] (uncorrectedMaxValue hM hγ0 hγ1 μ hn) := by
          rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  · subst hk
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; omega
      · exact h
    have hc := (contracting hM hγ0 hγ1 μ μ hn).2
    have hmonoU : Monotone (uncorrectedMax M γ μ n) := (hμmono.iterate (n - 1)).comp hTmono
    -- the operator with `m = n k` steps lies below the `k`-th iterate of the one with `n`
    have hcomp : ∀ j, 1 ≤ j → ∀ x, uncorrectedMax M γ μ (n * j) x ≤
        (uncorrectedMax M γ μ n)^[j] x := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => intro x; simp
      | succ j hj ih =>
        intro x
        rw [Function.iterate_succ_apply']
        have e : n * (j + 1) - 1 = (n - 1) + ((n * j - 1) + 1) := by
          have : 1 ≤ n * j := Nat.one_le_iff_ne_zero.2 (by positivity)
          rw [Nat.mul_succ]
          omega
        change (stochQBellman M γ μ)^[n * (j + 1) - 1] (qBellman M γ x) ≤
          (stochQBellman M γ μ)^[n - 1] (qBellman M γ _)
        rw [e, Function.iterate_add_apply, Function.iterate_succ_apply']
        refine (hμmono.iterate (n - 1)) ((hμT _).trans (hTmono ?_))
        exact ih x
    have hg := contracting_iterate hc (k := k) (by omega)
    have hfixn : uncorrectedMaxValue hM hγ0 hγ1 μ hn = ContractingWith.fixedPoint _ hg :=
      ContractingWith.fixedPoint_unique hg
        (Function.IsFixedPt.iterate (ContractingWith.fixedPoint_isFixedPt hc) k)
    rw [hfixn]
    refine le_fixedPoint hg (hmonoU.iterate k) ?_
    have hX := ContractingWith.fixedPoint_isFixedPt (contracting hM hγ0 hγ1 μ μ hm).2
    calc uncorrectedMaxValue hM hγ0 hγ1 μ hm
        = uncorrectedMax M γ μ (n * k) (uncorrectedMaxValue hM hγ0 hγ1 μ hm) := hX.symm
      _ ≤ _ := hcomp k hk1 _

/-- **A process with one state and two actions.** The process with one state, in which action $0$
pays $1$, action $1$ pays $0$, and the next state is the same state.

Source: introduced here. -/
def coin : MDP Unit (Fin 2) ℝ where
  reward _ a := if a = 0 then 1 else 0
  prob _ _ _ := 1

/-- **The one-state process has transition probabilities.** Its transition probabilities are
nonnegative and sum to $1$.

Source: derived here. -/
theorem coin_stochastic : coin.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [coin]⟩

/-- **The policy that picks each of two actions with probability $1/2$.** On the one-state process,
the stationary stochastic policy that picks each action with probability $1/2$.

Source: introduced here. -/
noncomputable def halfHalf : StochasticPolicy Unit (Fin 2) :=
  StochasticPolicy.mix (1 / 2) (by norm_num) (by norm_num)
    (StochasticPolicy.ofDet fun _ => 0) (StochasticPolicy.ofDet fun _ => 1)

-- The action values of the one-state example that differ from the reward by a constant `d`.
private def shifted (d : ℝ) : Unit × Fin 2 → ℝ := fun p => coin.reward () p.2 + d

-- A Bellman operator of the one-state example on action values.
private theorem coin_stochQBellman (γ : ℝ) (ν : StochasticPolicy Unit (Fin 2))
    (Q : Unit × Fin 2 → ℝ) (a : Fin 2) :
    stochQBellman coin γ ν Q ((), a) = coin.reward () a + γ * ∑ b, ν.prob () b * Q ((), b) := by
  rw [stochQBellman_apply]
  simp [qValue, coin, StochasticPolicy.expect]

-- The behaviour policy maps the shifted values by `d ↦ γ (1/2 + d)`.
private theorem halfHalf_shifted (γ d : ℝ) :
    stochQBellman coin γ halfHalf (shifted d) = shifted (γ * (1 / 2 + d)) := by
  funext p
  obtain ⟨⟨⟩, a⟩ := p
  rw [coin_stochQBellman]
  fin_cases a <;>
    simp [shifted, halfHalf, StochasticPolicy.mix_prob, StochasticPolicy.ofDet_prob,
      Fin.sum_univ_two, coin, -mul_eq_mul_left_iff] <;> ring

-- The first-action policy maps the shifted values by `d ↦ γ (1 + d)`.
private theorem first_shifted (γ d : ℝ) :
    stochQBellman coin γ (StochasticPolicy.ofDet fun _ => 0) (shifted d) =
      shifted (γ * (1 + d)) := by
  funext p
  obtain ⟨⟨⟩, a⟩ := p
  rw [coin_stochQBellman]
  simp only [shifted, StochasticPolicy.ofDet_prob, Fin.sum_univ_two]
  simp [coin]

-- The optimality operator maps the shifted values by `d ↦ γ (1 + d)`.
private theorem qBellman_shifted {γ : ℝ} (d : ℝ) :
    qBellman coin γ (shifted d) = shifted (γ * (1 + d)) := by
  have hmax : qMax (shifted d) () = 1 + d := by
    refine le_antisymm (Finset.sup'_le _ _ fun b _ => ?_) ?_
    · fin_cases b <;> simp [shifted, coin]
    · calc 1 + d = shifted d ((), 0) := by simp [shifted, coin]
        _ ≤ qMax (shifted d) () :=
          Finset.le_sup' (fun b => shifted d ((), b)) (Finset.mem_univ (0 : Fin 2))
  funext p
  obtain ⟨⟨⟩, a⟩ := p
  simp [qBellman, qValue, hmax, shifted, coin]

-- Iterates of the behaviour policy's operator on shifted values.
private theorem halfHalf_iterate (γ d : ℝ) (k : ℕ) :
    (stochQBellman coin γ halfHalf)^[k] (shifted d) =
      shifted (γ ^ k * d + γ / 2 * ∑ j ∈ Finset.range k, γ ^ j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, halfHalf_shifted, Finset.sum_range_succ', pow_succ]
    congr 1
    simp only [pow_succ, ← Finset.sum_mul]
    ring

/-- **In the process with one state and two actions paying $1$ and $0$, with the data policy that
picks each action with probability $1/2$ and the target policy that always picks the first action,
for $0 \le \gamma < 1$ and $n \ge 1$ both uncorrected fixed points are
$r(a) + \gamma / (2(1 - \gamma)) + \gamma^n / (2(1 - \gamma^n))$, they tend to the action value of
the data policy as $n \to \infty$, and the distance from the first to the action value $Q^\pi$ of
the target policy equals $(1 - \gamma^{n-1}) / ((1 - \gamma)(1 - \gamma^n))$ times
$\lVert T^\mu Q^\pi - Q^\pi \rVert$.** Write
$c_n = \gamma / (2(1 - \gamma)) + \gamma^n / (2(1 - \gamma^n))$, $\mu$ for the data policy, $\pi$
for the target policy, $r(a)$ for the reward of action $a$, $Q_n$ and $Q^*_n$ for the fixed points
of $(T^\mu)^{n-1} T^\pi$ and $(T^\mu)^{n-1} T$, and $Q^\nu$ for the action value of a policy $\nu$.

1. $Q_n(a) = r(a) + c_n$ for both actions.
2. $Q^*_n(a) = r(a) + c_n$ for both actions.
3. $Q^\pi(a) = r(a) + \gamma / (1 - \gamma)$ for both actions.
4. $Q^\mu(a) = r(a) + \gamma / (2(1 - \gamma))$ for both actions.
5. $c_n \to \gamma / (2(1 - \gamma))$ as $n \to \infty$.
6. $\lVert Q_n - Q^\pi \rVert$ equals $(1 - \gamma^{n-1}) / ((1 - \gamma)(1 - \gamma^n))$ times
   $\lVert T^\mu Q^\pi - Q^\pi \rVert$.

Source: derived here. -/
theorem one_state_example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {n : ℕ} (hn : 1 ≤ n) :
    let first : StochasticPolicy Unit (Fin 2) := StochasticPolicy.ofDet fun _ => 0
    let c : ℕ → ℝ := fun n => γ / (2 * (1 - γ)) + γ ^ n / (2 * (1 - γ ^ n))
    (∀ a, uncorrectedValue coin_stochastic hγ0 hγ1 halfHalf first hn ((), a) =
      coin.reward () a + c n) ∧
    (∀ a, uncorrectedMaxValue coin_stochastic hγ0 hγ1 halfHalf hn ((), a) =
      coin.reward () a + c n) ∧
    (∀ a, stochQValue coin_stochastic hγ0 hγ1 first () a = coin.reward () a + γ / (1 - γ)) ∧
    (∀ a, stochQValue coin_stochastic hγ0 hγ1 halfHalf () a =
      coin.reward () a + γ / (2 * (1 - γ))) ∧
    Tendsto c atTop (𝓝 (γ / (2 * (1 - γ)))) ∧
    ‖uncorrectedValue coin_stochastic hγ0 hγ1 halfHalf first hn -
        Function.uncurry (stochQValue coin_stochastic hγ0 hγ1 first)‖ =
      (1 - γ ^ (n - 1)) / ((1 - γ) * (1 - γ ^ n)) *
        ‖stochQBellman coin γ halfHalf
            (Function.uncurry (stochQValue coin_stochastic hγ0 hγ1 first)) -
          Function.uncurry (stochQValue coin_stochastic hγ0 hγ1 first)‖ := by
  intro first c
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpos1 : 0 < 1 - γ := by linarith
  have hqle : γ ^ m ≤ 1 := pow_le_one₀ hγ0 hγ1.le
  have hposn : 0 < 1 - γ ^ m * γ := by nlinarith [pow_nonneg hγ0 m]
  have hne1 : 1 - γ ≠ 0 := hpos1.ne'
  have hnen : 1 - γ ^ m * γ ≠ 0 := hposn.ne'
  have hnen' : 1 - γ * γ ^ m ≠ 0 := by rw [mul_comm]; exact hnen
  have hS : (∑ j ∈ Finset.range m, γ ^ j) = (1 - γ ^ m) / (1 - γ) := by
    rw [eq_div_iff hpos1.ne', geom_sum_mul_neg]
  -- the shifted values with constant `c n` are fixed by both uncorrected operators
  have hcfix : (stochQBellman coin γ halfHalf)^[m] (shifted (γ * (1 + c (m + 1)))) =
      shifted (c (m + 1)) := by
    rw [halfHalf_iterate, hS]
    congr 1
    simp only [c, pow_succ]
    field_simp
    ring
  have hval : uncorrectedValue coin_stochastic hγ0 hγ1 halfHalf first hn =
      shifted (c (m + 1)) := by
    refine (ContractingWith.fixedPoint_unique _ ?_).symm
    change (stochQBellman coin γ halfHalf)^[m + 1 - 1] (stochQBellman coin γ first _) = _
    rw [Nat.add_sub_cancel, first_shifted, hcfix]
  have hmax : uncorrectedMaxValue coin_stochastic hγ0 hγ1 halfHalf hn = shifted (c (m + 1)) := by
    refine (ContractingWith.fixedPoint_unique _ ?_).symm
    change (stochQBellman coin γ halfHalf)^[m + 1 - 1] (qBellman coin γ _) = _
    rw [Nat.add_sub_cancel, qBellman_shifted, hcfix]
  have hfirst : Function.uncurry (stochQValue coin_stochastic hγ0 hγ1 first) =
      shifted (γ / (1 - γ)) := by
    refine ((stochQBellman_eq_self_iff coin_stochastic hγ0 hγ1 first _).1 ?_).symm
    rw [first_shifted]
    congr 1
    field_simp
    ring
  have hhalf : Function.uncurry (stochQValue coin_stochastic hγ0 hγ1 halfHalf) =
      shifted (γ / (2 * (1 - γ))) := by
    refine ((stochQBellman_eq_self_iff coin_stochastic hγ0 hγ1 halfHalf _).1 ?_).symm
    rw [halfHalf_shifted]
    congr 1
    field_simp
    ring
  refine ⟨fun a => by rw [hval]; rfl, fun a => by rw [hmax]; rfl,
    fun a => congrFun hfirst ((), a), fun a => congrFun hhalf ((), a), ?_, ?_⟩
  · have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1
    have h := tendsto_const_nhds (x := γ / (2 * (1 - γ))) |>.add
      (hp.div ((tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hp)) (by norm_num))
    simpa using h
  · rw [hval, hfirst, halfHalf_shifted]
    have hconst : ∀ x y : ℝ, shifted x - shifted y = fun _ => x - y := fun x y => by
      funext p
      simp [shifted]
    rw [hconst, hconst, pi_norm_const, pi_norm_const, Real.norm_eq_abs, Real.norm_eq_abs,
      Nat.add_sub_cancel]
    have e1 : c (m + 1) - γ / (1 - γ) =
        -((1 - γ ^ m) / ((1 - γ) * (1 - γ ^ (m + 1))) * (γ / 2)) := by
      simp only [c, pow_succ]
      field_simp
      ring
    have e2 : γ * (1 / 2 + γ / (1 - γ)) - γ / (1 - γ) = -(γ / 2) := by
      field_simp
      ring
    have hnn : 0 ≤ (1 - γ ^ m) / ((1 - γ) * (1 - γ ^ (m + 1))) * (γ / 2) := by
      rw [pow_succ]
      exact mul_nonneg (div_nonneg (by linarith) (mul_pos hpos1 hposn).le) (by linarith)
    rw [e1, e2, abs_neg, abs_neg, abs_of_nonneg hnn, abs_of_nonneg (by linarith)]

end Cslib.Algorithms.Lean.MarkovDecision.UncorrectedReturns
