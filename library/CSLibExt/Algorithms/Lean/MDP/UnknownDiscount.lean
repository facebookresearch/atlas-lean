/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyOptimality
public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import CSLibExt.Algorithms.Lean.MDP.StochasticPolicy
import CSLibExt.Algorithms.Lean.MDP.AverageCost
import CSLibExt.Algorithms.Lean.MDP.KnownStateMDP
import MathlibExt.Probability.FiniteProbability

/-!
# An agent that does not know its discount factor

The discount factor of a decision problem often stands for the chance that the task goes on for one
more step. If this chance is unknown, the agent has weights `w i` on several possible factors `γ i`,
and a reward after `t` steps weighs `d(t) = ∑ i, w i γ i ^ t` (`mixtureDiscount`, with `0 ^ 0 = 1`).
In both examples each factor has weight `1/2`. This module asks how such an agent values policies,
and which facts on problems with one discount factor survive. The process is a finite Markov
decision process with stochastic transitions, and the policies are history-dependent and randomized;
the value of a policy is `∑ t, d(t) E_t` (`mixtureValue`), where `E_t` is its expected reward at
step `t`.

* `summable_and_mixtureValue_eq`: for factors in `[0, 1)` and any real weights, the series
  converges and the value of a policy is `∑ i, w i V_i^π`, where `V_i^π` is its discounted value
  with the factor `γ i`: for a fixed policy nothing changes.
* `mixtureValue_le_sum_optimalValue`: for factors in `[0, 1)`, nonnegative weights and at least one
  action, no policy does better than `∑ i, w i V_i^*`, with `V_i^*` the optimal value for the factor
  `γ i` of a policy that may take every action.
* `mixtureValue_choiceProblem`: this bound can be out of reach. With one choice, `1` now
  or `3/2` one step later, and the factors `1/2` and `9/10` with equal weights, the best value is
  `21/20` and the bound `47/40`: the best choice depends on the factor, and the agent must make
  one choice for both.
* `mixtureDiscount_patience`: for positive weights, nonnegative factors and a positive factor, the
  factor `d(t + 1) / d(t)` of the next step is the mean of the factors under the weights `w i γ i ^
  t / d(t)`; it never decreases with `t`, increases strictly when two positive factors differ, and
  tends to the largest factor, as does `d(t) ^ (1 / t)`. The weights `w i γ i ^ t / d(t)` sum to
  `1`.
* `mixtureValue_waitProblem`: the fact that, for one factor, some stationary policy is optimal
  fails. With a recurring choice, `1` now or `5/2` one step later, and the factors `1/10` and `9/10`
  with equal weights, the plan that takes `1` once and then always waits beats every stationary
  policy, deterministic or randomized. Since the factor of the next step grows with time, the agent
  is impatient early and patient later, and a plan that changes its action with time does better
  than any rule that reads only the state.

Not treated: learning the factor from data, and comparisons that change with time for general
weights.

## Proof outline

* The weight `d(t)` is a finite sum of geometric weights, so the value series splits into the
  discounted series of the factors, each absolutely convergent for bounded rewards; the bound then
  follows from the optimality of `V_i^*` for each factor.
* `d(t + 1)^2 ≤ d(t) d(t + 2)` is the Cauchy–Schwarz inequality, and
  `2 (d(t) d(t + 2) - d(t + 1)^2)` is the sum of `w i w j γ i ^ t γ j ^ t (γ i - γ j)^2`, which is
  positive when two positive factors differ. With `M` the largest factor and `W`
  its total weight, `W M^t ≤ d(t) ≤ (∑ w) M^t` and `d(t) / M^t → W`, which gives both limits.
* In the examples, the expected rewards of a policy are read off the laws of its histories. In the
  first choice the start is never visited again, so only the first action matters. In the
  recurring choice a stationary policy, randomized or not, makes the state a Markov chain whose
  value with one factor solves a linear equation; the plan that takes `1` once earns `1` and then
  the value of always waiting, one step later.

## References

* A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, June 27, 2026 draft, Theorem 1.7 (§1.1.3) (not read; unverified): for one discount
  factor, no policy beats the optimal value.
* W. Fedus, C. Gelada, Y. Bengio, M. G. Bellemare and H. Larochelle, *Hyperbolic Discounting and
  Learning over Multiple Horizons*, 2019, arXiv version 3, Lemma 5.1, p. 9 (not read; unverified):
  hyperbolic discounting as a mixture of geometric discounts, and the value as a mixture of
  discounted values.
* M. L. Weitzman, *Why the Far-Distant Future Should Be Discounted at Its Lowest Possible Rate*,
  Journal of Environmental Economics and Management 36(3), 1998, 201–208, Proposition, p. 204,
  equation (9), its proof, pp. 204–205, and p. 206, equation (23) (not read; unverified): the
  certainty-equivalent discount rate of an uncertain rate decreases with time to the lowest possible
  rate.
* MA-ProofBench (L. Pu et al., arXiv:2606.13782), functional analysis, linear function spaces and
  their duals (not read; unverified): the $L^p$ norms of an essentially bounded function for a
  finite measure tend to its essential supremum.
-/

@[expose] public section

open Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision.UnknownDiscount

open HistoryPolicy
open MathlibExt.Probability.FiniteProbability (sum_toReal_eq_one)

universe u

variable {ι : Type*} [Fintype ι]

/-- **Discount of a reward after $t$ steps for a mixture of discount factors.** For finitely many
factors $\gamma_i$ and real weights $w_i$, $d(t) = \sum_i w_i \gamma_i^t$, with $0^0 = 1$.

Source: introduced here as notation. -/
def mixtureDiscount (w γ : ι → ℝ) (t : ℕ) : ℝ := ∑ i, w i * γ i ^ t

section Value

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {available : S → Set A}
  (M : MDP S A ℝ) (hM : M.Stochastic) (π : HistoryPolicy available) (s₀ : S)

/-- **Value of a policy for a mixture of discount factors.** Let a finite Markov decision process
have rewards $r(s, a)$ and transition probabilities $P(s, a, s')$, nonnegative and summing to $1$
over $s'$, let a history-dependent policy have the expected reward $E_t$ at step $t$ from the
initial state $s_0$, and let $d(t) = \sum_i w_i \gamma_i^t$ for finitely many factors $\gamma_i$ and
real weights $w_i$. The value is $\sum_{t \ge 0} d(t) E_t$, read as $0$ when the series is not
summable.

Source: introduced here as notation for a finite mixture with arbitrary real weights. -/
noncomputable def mixtureValue (w γ : ι → ℝ) : ℝ :=
  ∑' t, mixtureDiscount w γ t * expectedReward M hM π s₀ t

/-- **When a reward after $t$ steps weighs $d(t) = \sum_i w_i \gamma_i^t$ with
$0 \le \gamma_i < 1$, the value of a policy is $\sum_i w_i V_i^\pi$, the weighted sum of its values
with the discount factors $\gamma_i$.** Let a finite Markov decision process have rewards $r(s, a)$
and transition probabilities $P(s, a, s')$, nonnegative and summing to $1$ over $s'$, and let a
policy choose the law of each action, among the actions available in the current state, from the
whole history, the earlier states and actions and the current state; let $E_t$ be its expected
reward at step $t$ from an initial state $s_0$. For finitely many factors $\gamma_i$ and weights
$w_i$, a reward after $t$ steps weighs $d(t) = \sum_i w_i \gamma_i^t$, with $0^0 = 1$, and the
value of the policy is $\sum_{t \ge 0} d(t) E_t$. Let $V_i^\pi$ be its discounted value
$\sum_{t \ge 0} \gamma_i^t E_t$ with the factor $\gamma_i$ alone. If $0 \le \gamma_i < 1$ for every
$i$, and for any real weights $w_i$, then:

1. the series $\sum_t d(t) E_t$ converges;
2. its sum is $\sum_i w_i V_i^\pi$.

When the weights form a probability law, this is the average of the values $V_i^\pi$.

Source: for a discount that is a mixture of geometric discounts with a density of the factors, as a
hyperbolic discount, the value of a policy as the mixture of its discounted values is W. Fedus, C.
Gelada, Y. Bengio, M. G. Bellemare and H. Larochelle, *Hyperbolic Discounting and Learning over
Multiple Horizons*, 2019, arXiv version 3, Lemma 5.1, p. 9 (not read; unverified). Derived here:
finitely many factors in $[0, 1)$ with any real weights, and the convergence of the series, with
their proofs. -/
theorem summable_and_mixtureValue_eq (w γ : ι → ℝ) (hγ0 : ∀ i, 0 ≤ γ i) (hγ1 : ∀ i, γ i < 1) :
    Summable (fun t => mixtureDiscount w γ t * expectedReward M hM π s₀ t) ∧
      mixtureValue M hM π s₀ w γ = ∑ i, w i * discountedValue M hM π s₀ (γ i) := by
  have hsum : ∀ i, Summable fun t => γ i ^ t * expectedReward M hM π s₀ t := fun i =>
    (summable_abs_discountedReward M hM π s₀ (hγ0 i) (hγ1 i) (abs_reward_le_sum M)).of_abs
  have heq : (fun t => mixtureDiscount w γ t * expectedReward M hM π s₀ t) =
      fun t => ∑ i, w i * (γ i ^ t * expectedReward M hM π s₀ t) := by
    funext t
    rw [mixtureDiscount, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsum' : Summable fun t => mixtureDiscount w γ t * expectedReward M hM π s₀ t := by
    rw [heq]
    exact summable_sum fun i _ => (hsum i).mul_left (w i)
  refine ⟨hsum', ?_⟩
  rw [mixtureValue, heq, Summable.tsum_finsetSum fun i _ => (hsum i).mul_left (w i)]
  exact Finset.sum_congr rfl fun i _ => by rw [tsum_mul_left, discountedValue]

/-- **With at least one action, factors $0 \le \gamma_i < 1$ and weights $w_i \ge 0$, no policy
beats $\sum_i w_i V_i^*$, where $V_i^*$ is the optimal value with factor $\gamma_i$ and all actions
available.** Let a finite Markov decision process have rewards $r(s, a)$ and transition
probabilities $P(s, a, s')$, nonnegative and summing to $1$ over $s'$, and let a policy choose the
law of each action, among the actions available in the current state, from the whole history, the
earlier states and actions and the current state; let $E_t$ be its expected reward at step $t$ from
an initial state $s_0$. For finitely many factors $\gamma_i$ and weights $w_i$, a reward after $t$
steps weighs $d(t) = \sum_i w_i \gamma_i^t$, with $0^0 = 1$, and the value of the policy is $\sum_{t
\ge 0} d(t) E_t$. Let $V_i^\pi$ be its discounted value $\sum_{t \ge 0} \gamma_i^t E_t$ with the
factor $\gamma_i$ alone. Suppose that there is at least one action, that $0 \le \gamma_i < 1$ and
$w_i \ge 0$ for every $i$, and let $V_i^*(s_0)$ be the optimal value from $s_0$ with the factor
$\gamma_i$, the largest discounted value of a policy that may take every action in every state. Then

$$\sum_{t \ge 0} d(t) E_t \le \sum_i w_i V_i^*(s_0).$$

Source: derived here, except the case of one factor of weight $1$, that no policy beats the optimal
value: A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory
and Algorithms*, June 27, 2026 draft, Theorem 1.7 (§1.1.3) (not read; unverified). -/
theorem mixtureValue_le_sum_optimalValue [Nonempty A] {w γ : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hγ0 : ∀ i, 0 ≤ γ i) (hγ1 : ∀ i, γ i < 1) :
    mixtureValue M hM π s₀ w γ ≤ ∑ i, w i * optimalValue M (γ i) hM (hγ0 i) (hγ1 i) s₀ := by
  rw [(summable_and_mixtureValue_eq M hM π s₀ w γ hγ0 hγ1).2]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (discountedValue_le_optimalValue M hM π s₀ (hγ0 i) (hγ1 i)) (hw i)

end Value

/-! ### Policies that read only the time and the current state -/

section Markov

open Matrix

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {available : S → Set A}
  (M : MDP S A ℝ) (hM : M.Stochastic) (π : HistoryPolicy available) (s₀ : S)

-- The transition matrix of the states when the action is drawn from `ν s` in every state `s`.
private noncomputable abbrev kernelMatrix (ν : S → PMF A) : Matrix S S ℝ :=
  Matrix.of (stateKernel M (ofPMF ν))

include hM in
-- The transition matrix of the states under the action laws `ν s` is row-stochastic.
private theorem kernelMatrix_mem (ν : S → PMF A) : kernelMatrix M ν ∈ rowStochastic ℝ S :=
  mem_rowStochastic_iff_sum.2 (isRowStochastic_stateKernel hM (isRowStochastic_ofPMF ν))

-- At time `0` the history is the initial state: `stateMean_zero`, with the mean written out.
private theorem sum_law_zero (f : S → ℝ) :
    ∑ h : History S A 0, (law M hM π s₀ 0 h).toReal * f (History.last 0 h) = f s₀ :=
  stateMean_zero M hM π s₀ f

-- One more step: the mean of `f` at the last state is the mean, one step earlier, of the
-- transition matrix applied to `f`, when the action law reads only the time and the state.
private theorem sum_law_succ_last (μ : ℕ → S → PMF A)
    (hμ : ∀ t h, π.actionLaw t h = μ t (History.last t h)) (t : ℕ) (f : S → ℝ) :
    ∑ h : History S A (t + 1), (law M hM π s₀ (t + 1) h).toReal * f (History.last (t + 1) h) =
      ∑ h : History S A t, (law M hM π s₀ t h).toReal *
        (kernelMatrix M (μ t) *ᵥ f) (History.last t h) := by
  change ∑ p : History S A t × (A × S), (law M hM π s₀ (t + 1) p).toReal * f p.2.2 = _
  rw [sum_law_succ_mul M hM π s₀ t fun _ _ s => f s]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  simp only [hμ, mulVec, dotProduct, kernelMatrix, Matrix.of_apply, stateKernel, ofPMF,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => by ring

-- The expected reward at time `t` is the mean of the mean reward of the action law at time `t`.
private theorem expectedReward_eq_sum (μ : ℕ → S → PMF A)
    (hμ : ∀ t h, π.actionLaw t h = μ t (History.last t h)) (t : ℕ) :
    expectedReward M hM π s₀ t =
      ∑ h : History S A t, (law M hM π s₀ t h).toReal *
        policyReward M (ofPMF (μ t)) (History.last t h) := by
  rw [HistoryPolicy.expectedReward_eq_sum]
  simp only [hμ, policyReward, ofPMF]

-- For a stationary action law `ν`, the mean of `f` at the last state after `t` steps is entry
-- `s₀` of the `t`-th power of the transition matrix applied to `f`.
private theorem sum_law_stationary (ν : S → PMF A)
    (hν : ∀ t h, π.actionLaw t h = ν (History.last t h)) :
    ∀ (t : ℕ) (f : S → ℝ), ∑ h : History S A t, (law M hM π s₀ t h).toReal *
      f (History.last t h) = (kernelMatrix M ν ^ t *ᵥ f) s₀
  | 0, f => by rw [sum_law_zero, pow_zero, one_mulVec]
  | t + 1, f => by
    rw [sum_law_succ_last M hM π s₀ (fun _ => ν) hν, sum_law_stationary ν hν t, pow_succ,
      ← mulVec_mulVec]

-- For a stationary action law `ν`, the discounted value is the value of the Markov reward process
-- of `ν`.
private theorem discountedValue_eq_mrpValue (ν : S → PMF A)
    (hν : ∀ t h, π.actionLaw t h = ν (History.last t h)) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    discountedValue M hM π s₀ γ =
      Simplex.mrpValue (kernelMatrix M ν) (kernelMatrix_mem M hM ν) hγ0 hγ1
        (policyReward M (ofPMF ν)) s₀ := by
  have hsum := (summable_abs_discountedReward M hM π s₀ hγ0 hγ1 (abs_reward_le_sum M)).of_abs
  have hE : ∀ t, expectedReward M hM π s₀ t =
      (kernelMatrix M ν ^ t *ᵥ policyReward M (ofPMF ν)) s₀ := fun t => by
    rw [expectedReward_eq_sum M hM π s₀ (fun _ => ν) hν, sum_law_stationary M hM π s₀ ν hν]
  have ht := tendsto_pi_nhds.1
    (Simplex.tendsto_mrpValue (kernelMatrix_mem M hM ν) hγ0 hγ1 (policyReward M (ofPMF ν))) s₀
  refine tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat ?_
  refine ht.congr fun n => ?_
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hE]

end Markov

/-! ### The best values do not average -/

/-- **A process with one choice.** For a real number $R$, the Markov decision process with three
states, a start $0$, a waiting state $1$ and an end $2$, and two actions $0$ and $1$: at the start,
the action $0$ gives the reward $1$ and leads to the end, and the action $1$ gives $0$ and leads to
the waiting state, which gives $R$ and leads to the end; the end gives $0$ and stays.

Source: introduced here. -/
def choiceProblem (R : ℝ) : MDP (Fin 3) (Fin 2) ℝ where
  reward s a := if s = 0 then (if a = 0 then 1 else 0) else if s = 1 then R else 0
  prob s a s' := if s = 0 ∧ a = 1 then (if s' = 1 then 1 else 0) else (if s' = 2 then 1 else 0)

/-- **The transitions of the process with one choice are probabilities.** For every real number $R$,
the transition weights of the process with one choice are nonnegative and sum to $1$ over the next
state.

Source: derived here. -/
theorem choiceProblem_stochastic (R : ℝ) : (choiceProblem R).Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · simp only [choiceProblem]
    split_ifs <;> norm_num
  · fin_cases s <;> fin_cases a <;> simp [choiceProblem]

section Choice

variable (π : HistoryPolicy (fun _ : Fin 3 => (Set.univ : Set (Fin 2))))

-- No transition of the first choice leads back to the start, so after one step the histories
-- that end at the start have mass `0`.
private theorem choice_law_last_zero (R : ℝ) (t : ℕ) (x : History (Fin 3) (Fin 2) (t + 1))
    (hx : History.last (t + 1) x = 0) :
    (law (choiceProblem R) (choiceProblem_stochastic R) π 0 (t + 1) x).toReal = 0 := by
  obtain ⟨h, a, s⟩ := x
  change s = 0 at hx
  subst hx
  rw [law_toReal_apply_succ]
  simp [choiceProblem]

-- The expected rewards of the first choice: `q` at time `0`, `(1 - q) R` at time `1` and `0`
-- afterwards, where `q` is the probability of the action `0` at the start.
private theorem choice_expectedReward (R : ℝ) :
    expectedReward (choiceProblem R) (choiceProblem_stochastic R) π 0 0 =
        (π.actionLaw 0 (0 : Fin 3) 0).toReal ∧
    expectedReward (choiceProblem R) (choiceProblem_stochastic R) π 0 1 =
        (π.actionLaw 0 (0 : Fin 3) 1).toReal * R ∧
    ∀ t, expectedReward (choiceProblem R) (choiceProblem_stochastic R) π 0 (t + 2) = 0 := by
  set M := choiceProblem R
  have hM := choiceProblem_stochastic R
  -- after one step, the mean of `f` at the last state is `f 2` times the mass, plus the mass
  -- sent to `1`
  have hlast : ∀ t (f : Fin 3 → ℝ), ∑ h : History (Fin 3) (Fin 2) (t + 2),
      (law M hM π 0 (t + 2) h).toReal * f (History.last (t + 2) h) = f 2 := by
    intro t f
    change ∑ p : History (Fin 3) (Fin 2) (t + 1) × (Fin 2 × Fin 3),
      (law M hM π 0 (t + 2) p).toReal * f p.2.2 = _
    rw [sum_law_succ_mul M hM π 0 (t + 1) fun _ _ s => f s]
    have : ∀ x : History (Fin 3) (Fin 2) (t + 1), (law M hM π 0 (t + 1) x).toReal *
        ∑ a, (π.actionLaw (t + 1) x a).toReal * ∑ s, M.prob (History.last (t + 1) x) a s * f s =
        (law M hM π 0 (t + 1) x).toReal * f 2 := by
      intro x
      by_cases hx : History.last (t + 1) x = 0
      · rw [choice_law_last_zero π R t x hx, zero_mul, zero_mul]
      · congr 1
        have hP : ∀ a, ∑ s, M.prob (History.last (t + 1) x) a s * f s = f 2 := fun a => by
          simp [M, choiceProblem, hx]
        simp only [hP, ← Finset.sum_mul, sum_toReal_eq_one, one_mul]
    rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.sum_mul, sum_toReal_eq_one, one_mul]
  -- after one step, the reward depends only on the state: `R` at `1` and `0` at `2`
  have hrew : ∀ t, ∑ x : History (Fin 3) (Fin 2) (t + 1), (law M hM π 0 (t + 1) x).toReal *
      ∑ a, (π.actionLaw (t + 1) x a).toReal * M.reward (History.last (t + 1) x) a =
      ∑ x : History (Fin 3) (Fin 2) (t + 1), (law M hM π 0 (t + 1) x).toReal *
        (if History.last (t + 1) x = 1 then R else 0) := by
    intro t
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : History.last (t + 1) x = 0
    · rw [choice_law_last_zero π R t x hx, zero_mul, zero_mul]
    · congr 1
      have hr : ∀ a, M.reward (History.last (t + 1) x) a =
          if History.last (t + 1) x = 1 then R else 0 := fun a => by
        simp only [M, choiceProblem, hx, ite_false]
      simp only [hr, ← Finset.sum_mul, sum_toReal_eq_one, one_mul]
  have h0 := sum_law_zero M hM π 0 (fun x => ∑ a, (π.actionLaw 0 x a).toReal * M.reward x a)
  refine ⟨?_, ?_, fun t => ?_⟩
  · rw [HistoryPolicy.expectedReward_eq_sum]
    refine h0.trans ?_
    simp [M, choiceProblem]
  · rw [HistoryPolicy.expectedReward_eq_sum, hrew 0]
    refine (sum_law_succ_mul M hM π 0 0 fun _ _ s => if s = 1 then R else 0).trans ?_
    have h1 := sum_law_zero M hM π 0 (fun x => ∑ a, (π.actionLaw 0 x a).toReal *
      ∑ s, M.prob x a s * (if s = 1 then R else 0))
    refine h1.trans ?_
    simp [M, choiceProblem]
  · rw [HistoryPolicy.expectedReward_eq_sum, hrew (t + 1),
      hlast t (fun s => if s = 1 then R else 0)]
    simp

-- The value of the first choice with the factors `1/2` and `9/10` and equal weights:
-- `q + (21/20) (1 - q)`, where `q` is the probability of the action `0` at the start.
private theorem choice_mixtureValue :
    mixtureValue (choiceProblem (3 / 2)) (choiceProblem_stochastic _) π 0
      (fun _ : Fin 2 => 1 / 2) ![1 / 2, 9 / 10] =
        (π.actionLaw 0 (0 : Fin 3) 0).toReal + 21 / 20 * (π.actionLaw 0 (0 : Fin 3) 1).toReal := by
  obtain ⟨h0, h1, h2⟩ := choice_expectedReward π (3 / 2)
  rw [mixtureValue, tsum_eq_sum (s := Finset.range 2) fun t ht => by
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by simp at ht; omega⟩
    rw [h2, mul_zero]]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, mixtureDiscount,
    Fin.sum_univ_two]
  simp
  ring

end Choice

-- The largest of two numbers indexed by `Fin 2`.
private theorem sup'_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (Finset.sup'_le _ _ fun b _ => by fin_cases b <;> simp)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))

-- The optimal values of the first choice: `max 1 (R γ)` at the start.
private theorem choice_optimalValue (R : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optimalValue (choiceProblem R) γ (choiceProblem_stochastic R) hγ0 hγ1 0 = max 1 (R * γ) := by
  have h := eq_optimalValue_of_bellman_eq (choiceProblem_stochastic R) hγ0 hγ1
    (V := ![max 1 (R * γ), R, 0]) (funext fun s => by
      simp only [bellman, sup'_fin_two, qValue]
      fin_cases s <;> simp [choiceProblem, mul_comm])
  rw [← h]
  rfl

/-- **The weighted sum of the optimal values can be out of reach: a process with one choice, $1$ now
or $3/2$ one step later, and the factors $1/2$ and $9/10$ of weight $1/2$ each, has the best value
$21/20$ and the weighted sum $47/40$.** Consider the Markov decision process with three states, a
start, a waiting state and an end, and two actions: at the start, the first action gives the reward
$1$ and ends the task, and the second gives nothing and leads to the waiting state, which gives the
reward $3/2$ and ends the task; the end gives nothing and stays. A policy chooses the law of each
action from the whole history, and the value of a policy from the start is $\sum_{t \ge 0} d(t) E_t$
with $E_t$ its expected reward at step $t$ and $d(t) = \frac12 (1/2)^t + \frac12 (9/10)^t$. Then:

1. every policy has a value at most $21/20$;
2. the policy that always takes the second action has the value $21/20$;
3. the optimal values from the start with the factors $1/2$ and $9/10$ are $1$ and $27/20$, so that
   their average is $47/40$.

Source: derived here. -/
theorem mixtureValue_choiceProblem :
    (∀ π : HistoryPolicy (fun _ : Fin 3 => (Set.univ : Set (Fin 2))),
      mixtureValue (choiceProblem (3 / 2)) (choiceProblem_stochastic _) π 0
        (fun _ : Fin 2 => 1 / 2) ![1 / 2, 9 / 10] ≤ 21 / 20) ∧
    mixtureValue (choiceProblem (3 / 2)) (choiceProblem_stochastic _)
        (ofStationary fun _ => 1) 0 (fun _ : Fin 2 => 1 / 2) ![1 / 2, 9 / 10] = 21 / 20 ∧
    optimalValue (choiceProblem (3 / 2)) (1 / 2) (choiceProblem_stochastic _) (by norm_num)
        (by norm_num) 0 = 1 ∧
      optimalValue (choiceProblem (3 / 2)) (9 / 10) (choiceProblem_stochastic _) (by norm_num)
        (by norm_num) 0 = 27 / 20 := by
  have hq : ∀ π : HistoryPolicy (fun _ : Fin 3 => (Set.univ : Set (Fin 2))),
      (π.actionLaw 0 (0 : Fin 3) 0).toReal + (π.actionLaw 0 (0 : Fin 3) 1).toReal = 1 :=
    fun π => by rw [← Fin.sum_univ_two (fun a => (π.actionLaw 0 (0 : Fin 3) a).toReal),
      sum_toReal_eq_one]
  refine ⟨fun π => ?_, ?_, ?_, ?_⟩
  · rw [choice_mixtureValue]
    have := hq π
    have h0 : 0 ≤ (π.actionLaw 0 (0 : Fin 3) 0).toReal := ENNReal.toReal_nonneg
    linarith
  · rw [choice_mixtureValue]
    simp [ofStationary]
  · rw [choice_optimalValue]
    norm_num
  · rw [choice_optimalValue]
    norm_num

/-! ### Patience grows -/

section Patience

variable [Nonempty ι] {w γ : ι → ℝ}

omit [Nonempty ι] in
-- With positive weights, nonnegative factors and a positive factor, every weight `d(t)` is
-- positive.
private theorem mixtureDiscount_pos (hw : ∀ i, 0 < w i) (hγ : ∀ i, 0 ≤ γ i)
    (hpos : ∃ i, 0 < γ i) (t : ℕ) : 0 < mixtureDiscount w γ t := by
  obtain ⟨i, hi⟩ := hpos
  exact (mul_pos (hw i) (pow_pos hi t)).trans_le (Finset.single_le_sum
    (f := fun j => w j * γ j ^ t) (fun j _ => mul_nonneg (hw j).le (pow_nonneg (hγ j) t))
    (Finset.mem_univ i))

omit [Nonempty ι] in
-- `2 (d(t) d(t + 2) - d(t + 1)^2)` is the sum of `w_i w_j γ_i^t γ_j^t (γ_i - γ_j)^2`.
private theorem two_mul_sub_eq (w γ : ι → ℝ) (t : ℕ) :
    2 * (mixtureDiscount w γ t * mixtureDiscount w γ (t + 2) - mixtureDiscount w γ (t + 1) ^ 2) =
      ∑ i, ∑ j, w i * w j * γ i ^ t * γ j ^ t * (γ i - γ j) ^ 2 := by
  set a : ι → ℝ := fun i => w i * γ i ^ t
  set b : ι → ℝ := fun i => w i * γ i ^ (t + 2)
  set c : ι → ℝ := fun i => w i * γ i ^ (t + 1)
  have h : ∀ i j, w i * w j * γ i ^ t * γ j ^ t * (γ i - γ j) ^ 2 =
      a i * b j + a j * b i - 2 * (c i * c j) := fun i j => by
    simp only [a, b, c]
    ring
  have k1 : ∑ i, ∑ j, a i * b j = (∑ i, a i) * ∑ j, b j := (Finset.sum_mul_sum _ _ _ _).symm
  have k2 : ∑ i, ∑ j, a j * b i = (∑ i, a i) * ∑ j, b j := by rw [Finset.sum_comm]; exact k1
  have k3 : ∑ i, ∑ j, 2 * (c i * c j) = 2 * (∑ i, c i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  calc 2 * (mixtureDiscount w γ t * mixtureDiscount w γ (t + 2) -
        mixtureDiscount w γ (t + 1) ^ 2)
      = (∑ i, ∑ j, a i * b j) + (∑ i, ∑ j, a j * b i) - ∑ i, ∑ j, 2 * (c i * c j) := by
        rw [k1, k2, k3]
        simp only [mixtureDiscount, a, b, c]
        ring
    _ = ∑ i, ∑ j, w i * w j * γ i ^ t * γ j ^ t * (γ i - γ j) ^ 2 := by
        simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]

-- The largest factor.
private noncomputable abbrev maxFactor (γ : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty γ

-- The total weight of the largest factor, positive with positive weights.
private noncomputable abbrev topWeight (w γ : ι → ℝ) : ℝ :=
  ∑ i, if γ i = maxFactor γ then w i else 0

private theorem topWeight_pos (hw : ∀ i, 0 < w i) : 0 < topWeight w γ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty γ
  refine (show 0 < (if γ i = maxFactor γ then w i else 0) by
      rw [ite_eq_left_iff.2 fun h => absurd hi.symm h]; exact hw i)
    |>.trans_le (Finset.single_le_sum (f := fun j => if γ j = maxFactor γ then w j else 0)
      (fun j _ => by split_ifs <;> simp [(hw j).le]) (Finset.mem_univ i))

-- The weight `d(t)` lies between `W M^t` and `(∑ w) M^t`, with `M` the largest factor and `W`
-- its total weight.
private theorem topWeight_mul_le (hw : ∀ i, 0 < w i) (hγ : ∀ i, 0 ≤ γ i) (t : ℕ) :
    topWeight w γ * maxFactor γ ^ t ≤ mixtureDiscount w γ t ∧
      mixtureDiscount w γ t ≤ (∑ i, w i) * maxFactor γ ^ t := by
  refine ⟨?_, ?_⟩
  · rw [topWeight, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · rw [h]
    · rw [zero_mul]
      exact mul_nonneg (hw i).le (pow_nonneg (hγ i) t)
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hγ i) (Finset.le_sup' γ (Finset.mem_univ i)) t) (hw i).le

/-- **For a finite sum $d(t) = \sum_i w_i \gamma_i^t$ with positive weights and nonnegative factors,
at least one positive, $d(t+1)/d(t)$ never decreases, increases strictly when two positive factors
differ, and tends to the largest factor, as does $d(t)^{1/t}$.** Let finitely many factors $\gamma_i
\ge 0$, at least one of them positive, have weights $w_i > 0$, and let $d(t) = \sum_i w_i
\gamma_i^t$, with $0^0 = 1$, which is positive for every $t$. Let $M = \max_i \gamma_i$. Then:

1. for every $t$, $d(t + 1)/d(t) = \sum_i q_i(t) \gamma_i$ with $q_i(t) = w_i \gamma_i^t / d(t)$,
   and $\sum_i q_i(t) = 1$;
2. $d(t + 1)^2 \le d(t)\, d(t + 2)$ for every $t$;
3. $d(t + 1)/d(t)$ never decreases with $t$;
4. if two positive factors differ, $d(t + 1)/d(t)$ strictly increases with $t$;
5. $d(t + 1)/d(t)$ tends to $M$;
6. $d(t)^{1/t}$ tends to $M$ (its value at $t = 0$, where $1/t$ is read as $0$, does not matter).

Source: in continuous time, for a law $p_j$ of the discount rates $r_j$, that is the factors
$\gamma_j = e^{-r_j}$ in $(0, 1]$, items 1, 3 and 5 are known, and items 4 and 6 essentially: the
certainty-equivalent rate $R(t) = \sum_j w_j(t)\, r_j$, with weights $w_j(t)$ proportional to $p_j
e^{-r_j t}$ and summing to $1$, tends to the lowest rate, Proposition, p. 204, equation (9), with
its proof, pp. 204–205, equations (12)–(19), and $R$ decreases, $R'(t) = -\sum_j w_j(t)\,(r_j -
R(t))^2$, p. 206, equation (23), in M. L. Weitzman, *Why the Far-Distant Future Should Be Discounted
at Its Lowest Possible Rate*, Journal of Environmental Economics and Management 36(3), 1998, 201–208
(not read; unverified). Item 6 is also the finite case of the convergence of $L^p$ norms to the
essential supremum for a finite measure, MA-ProofBench (L. Pu et al., arXiv:2606.13782), functional
analysis, linear function spaces and their duals (not read; unverified). Derived here: the
discrete-time form of items 1 and 3 to 6, for factors $0$ or above $1$ and weights that need not sum
to $1$, item 2, and a direct proof of item 6, with their proofs. -/
theorem mixtureDiscount_patience (hw : ∀ i, 0 < w i) (hγ : ∀ i, 0 ≤ γ i)
    (hpos : ∃ i, 0 < γ i) :
    (∀ t, mixtureDiscount w γ (t + 1) / mixtureDiscount w γ t =
        ∑ i, w i * γ i ^ t / mixtureDiscount w γ t * γ i ∧
      ∑ i, w i * γ i ^ t / mixtureDiscount w γ t = 1) ∧
    (∀ t, mixtureDiscount w γ (t + 1) ^ 2 ≤ mixtureDiscount w γ t * mixtureDiscount w γ (t + 2)) ∧
    Monotone (fun t => mixtureDiscount w γ (t + 1) / mixtureDiscount w γ t) ∧
    ((∃ i j, 0 < γ i ∧ 0 < γ j ∧ γ i ≠ γ j) →
      StrictMono (fun t => mixtureDiscount w γ (t + 1) / mixtureDiscount w γ t)) ∧
    Tendsto (fun t => mixtureDiscount w γ (t + 1) / mixtureDiscount w γ t) atTop
      (𝓝 (Finset.univ.sup' Finset.univ_nonempty γ)) ∧
    Tendsto (fun t : ℕ => mixtureDiscount w γ t ^ (1 / (t : ℝ))) atTop
      (𝓝 (Finset.univ.sup' Finset.univ_nonempty γ)) := by
  have hd := mixtureDiscount_pos hw hγ hpos
  have hterm : ∀ t i j, 0 ≤ w i * w j * γ i ^ t * γ j ^ t * (γ i - γ j) ^ 2 := fun t i j => by
    have := hγ i
    have := hγ j
    have := hw i
    have := hw j
    positivity
  have hcs : ∀ t, mixtureDiscount w γ (t + 1) ^ 2 ≤
      mixtureDiscount w γ t * mixtureDiscount w γ (t + 2) := fun t =>
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := fun i => w i * γ i ^ (t + 1))
      (fun i _ => mul_nonneg (hw i).le (pow_nonneg (hγ i) t))
      (fun i _ => mul_nonneg (hw i).le (pow_nonneg (hγ i) (t + 2))) (fun i _ => le_of_eq (by ring))
  -- the ratio increases from `t` to `t + 1` when the inequality holds
  have hstep : ∀ t, mixtureDiscount w γ (t + 1) ^ 2 ≤
      mixtureDiscount w γ t * mixtureDiscount w γ (t + 2) →
      mixtureDiscount w γ (t + 1) / mixtureDiscount w γ t ≤
        mixtureDiscount w γ (t + 2) / mixtureDiscount w γ (t + 1) := fun t h => by
    rw [div_le_div_iff₀ (hd t) (hd (t + 1))]
    nlinarith
  refine ⟨fun t => ⟨?_, ?_⟩, hcs, monotone_nat_of_le_succ fun t => hstep t (hcs t),
    fun ⟨i, j, hi, hj, hij⟩ => strictMono_nat_of_lt_succ fun t => ?_, ?_, ?_⟩
  · rw [mixtureDiscount, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]
    ring
  · rw [← Finset.sum_div, ← mixtureDiscount, div_self (hd t).ne']
  · -- a positive term of the sum makes the inequality strict
    have hlt : 0 < ∑ i, ∑ j, w i * w j * γ i ^ t * γ j ^ t * (γ i - γ j) ^ 2 := by
      refine (show 0 < ∑ j', w i * w j' * γ i ^ t * γ j' ^ t * (γ i - γ j') ^ 2 from
        (show 0 < w i * w j * γ i ^ t * γ j ^ t * (γ i - γ j) ^ 2 by
          have := hw i
          have := hw j
          have : 0 < (γ i - γ j) ^ 2 := by positivity
          positivity).trans_le (Finset.single_le_sum (fun j' _ => hterm t i j')
            (Finset.mem_univ j))).trans_le (Finset.single_le_sum (fun i' _ =>
              Finset.sum_nonneg fun j' _ => hterm t i' j') (Finset.mem_univ i))
    have h := two_mul_sub_eq w γ t
    change mixtureDiscount w γ (t + 1) / mixtureDiscount w γ t <
      mixtureDiscount w γ (t + 2) / mixtureDiscount w γ (t + 1)
    rw [div_lt_div_iff₀ (hd t) (hd (t + 1))]
    nlinarith
  all_goals
    obtain ⟨i₀, hi₀⟩ := hpos
    have hM : 0 < maxFactor γ := hi₀.trans_le (Finset.le_sup' γ (Finset.mem_univ i₀))
    have hW := topWeight_pos (γ := γ) hw
    have hb := topWeight_mul_le hw hγ
  · -- `d(t) / M^t` tends to the weight of the largest factor
    have hlim : Tendsto (fun t => mixtureDiscount w γ t / maxFactor γ ^ t) atTop
        (𝓝 (topWeight w γ)) := by
      have heq : (fun t => mixtureDiscount w γ t / maxFactor γ ^ t) =
          fun t => ∑ i, w i * (γ i / maxFactor γ) ^ t := by
        funext t
        rw [mixtureDiscount, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [div_pow]
        ring
      rw [heq, topWeight]
      refine tendsto_finsetSum _ fun i _ => ?_
      by_cases hi : γ i = maxFactor γ
      · rw [ite_eq_left hi, hi, div_self hM.ne', show w i = w i * 1 by ring]
        simp
      · rw [ite_eq_right hi]
        have hlt : γ i / maxFactor γ < 1 := by
          rw [div_lt_one hM]
          exact lt_of_le_of_ne (Finset.le_sup' γ (Finset.mem_univ i)) hi
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (div_nonneg (hγ i) hM.le) hlt).const_mul (w i)
    have hlow : Tendsto (fun t => maxFactor γ * (topWeight w γ /
        (mixtureDiscount w γ t / maxFactor γ ^ t))) atTop (𝓝 (maxFactor γ)) := by
      have := (tendsto_const_nhds (x := topWeight w γ)).div hlim hW.ne'
      rw [div_self hW.ne'] at this
      simpa using this.const_mul (maxFactor γ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun t => ?_)
      (fun t => ?_)
    · -- `d(t + 1) ≥ W M^(t + 1)`
      have h1 := (hb (t + 1)).1
      have hMt : 0 < maxFactor γ ^ t := pow_pos hM t
      change maxFactor γ * (topWeight w γ / (mixtureDiscount w γ t / maxFactor γ ^ t)) ≤
        mixtureDiscount w γ (t + 1) / mixtureDiscount w γ t
      rw [div_div_eq_mul_div, le_div_iff₀ (hd t)]
      have : maxFactor γ * (topWeight w γ * maxFactor γ ^ t / mixtureDiscount w γ t) *
          mixtureDiscount w γ t = topWeight w γ * maxFactor γ ^ (t + 1) := by
        have := (hd t).ne'
        field_simp
        ring
      rw [this]
      exact h1
    · -- `d(t + 1) ≤ M d(t)`
      change mixtureDiscount w γ (t + 1) / mixtureDiscount w γ t ≤ maxFactor γ
      rw [div_le_iff₀ (hd t), mixtureDiscount, mixtureDiscount, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [pow_succ]
      have := mul_nonneg (hw i).le (pow_nonneg (hγ i) t)
      nlinarith [Finset.le_sup' γ (Finset.mem_univ i)]
  · -- squeeze between `W^(1/t) M` and `(∑ w)^(1/t) M`
    have hS : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
    have hroot : ∀ {c : ℝ}, 0 < c →
        Tendsto (fun t : ℕ => c ^ (1 / (t : ℝ)) * maxFactor γ) atTop (𝓝 (maxFactor γ)) := by
      intro c hc
      have := (tendsto_const_nhds (x := c)).rpow tendsto_one_div_atTop_nhds_zero_nat
        (Or.inl hc.ne')
      rw [Real.rpow_zero] at this
      simpa using this.mul_const (maxFactor γ)
    have hrpow : ∀ {c : ℝ}, 0 ≤ c → ∀ t : ℕ, t ≠ 0 →
        (c * maxFactor γ ^ t) ^ (1 / (t : ℝ)) = c ^ (1 / (t : ℝ)) * maxFactor γ := by
      intro c hc t ht
      rw [Real.mul_rpow hc (pow_nonneg hM.le t), one_div, Real.pow_rpow_inv_natCast hM.le ht]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hroot hW) (hroot hS) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with t ht
      rw [← hrpow hW.le t (by omega)]
      exact Real.rpow_le_rpow (by positivity) (hb t).1 (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 1] with t ht
      rw [← hrpow hS.le t (by omega)]
      exact Real.rpow_le_rpow (hd t).le (hb t).2 (by positivity)

end Patience

/-! ### A stationary policy is not enough -/

/-- **A process with a recurring choice.** For a real number $R$, the Markov decision process with
two states, a ready state $0$ and a waiting state $1$, and two actions $0$ and $1$: in the ready
state, the action $0$ gives the reward $1$ and stays, and the action $1$ gives $0$ and leads to the
waiting state, which gives $R$ and leads back to the ready state, whatever the action.

Source: introduced here. -/
def waitProblem (R : ℝ) : MDP (Fin 2) (Fin 2) ℝ where
  reward s a := if s = 0 then (if a = 0 then 1 else 0) else R
  prob s a s' := if s = 0 ∧ a = 1 then (if s' = 1 then 1 else 0) else (if s' = 0 then 1 else 0)

/-- **The transitions of the process with a recurring choice are probabilities.** For every real
number $R$, the transition weights of the process with a recurring choice are nonnegative and sum to
$1$ over the next state.

Source: derived here. -/
theorem waitProblem_stochastic (R : ℝ) : (waitProblem R).Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · simp only [waitProblem]
    split_ifs <;> norm_num
  · fin_cases s <;> fin_cases a <;> simp [waitProblem]

/-- **The plan that takes the immediate reward once and then waits.** In the process with a
recurring choice, the history-dependent policy that takes the action $0$ at the first step and the
action $1$ at every later step, whatever the history.

Source: introduced here. -/
noncomputable def smallThenLarge : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set (Fin 2))) where
  actionLaw t _ := PMF.pure (if t = 0 then 0 else 1)
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

-- The value, with one factor `γ`, of the policy that waits with probability `p` in the state `0`:
-- `((1 - p) + p γ R) / ((1 - γ) (1 + p γ))` from the state `0`.
private theorem wait_mrpValue (R : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ν : Fin 2 → PMF (Fin 2)) :
    Simplex.mrpValue (kernelMatrix (waitProblem R) ν)
        (kernelMatrix_mem (waitProblem R) (waitProblem_stochastic R) ν) hγ0 hγ1
        (policyReward (waitProblem R) (ofPMF ν)) 0 =
      ((1 - (ν 0 1).toReal) + (ν 0 1).toReal * γ * R) /
        ((1 - γ) * (1 + (ν 0 1).toReal * γ)) := by
  set p := (ν 0 1).toReal with hp
  have hν0 : (ν 0 0).toReal = 1 - p := by
    have := sum_toReal_eq_one (ν 0)
    rw [Fin.sum_univ_two] at this
    linarith
  have hν1 : (ν 1 0).toReal + (ν 1 1).toReal = 1 := by
    have := sum_toReal_eq_one (ν 1)
    rwa [Fin.sum_univ_two] at this
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hD : 0 < (1 - γ) * (1 + p * γ) := mul_pos (by linarith) (by positivity)
  set V0 := ((1 - p) + p * γ * R) / ((1 - γ) * (1 + p * γ))
  have h := Simplex.eq_mrpValue (kernelMatrix_mem (waitProblem R) (waitProblem_stochastic R) ν)
    hγ0 hγ1 (c := policyReward (waitProblem R) (ofPMF ν)) (V := ![V0, R + γ * V0]) (fun s => by
      fin_cases s
      · simp only [kernelMatrix, Matrix.of_apply, stateKernel, policyReward, ofPMF, waitProblem,
          Fin.sum_univ_two]
        simp only [Fin.zero_eta, Fin.isValue, true_and, Fin.reduceEq, ite_false, ite_true,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add, hν0,
          ← hp]
        simp only [V0]
        field_simp
        ring
      · simp only [kernelMatrix, Matrix.of_apply, stateKernel, policyReward, ofPMF, waitProblem,
          Fin.sum_univ_two]
        simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, false_and, ite_false, ite_true,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
        linear_combination (-(R + γ * V0)) * hν1)
  rw [← h]
  rfl

-- For a policy that waits with probability `p` in the state `0`, at every time, the value with one
-- factor `γ` is `((1 - p) + p γ R) / ((1 - γ) (1 + p γ))`.
private theorem wait_discountedValue (R : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ν : Fin 2 → PMF (Fin 2)) (π : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set (Fin 2))))
    (hν : ∀ t h, π.actionLaw t h = ν (History.last t h)) :
    discountedValue (waitProblem R) (waitProblem_stochastic R) π 0 γ =
      ((1 - (ν 0 1).toReal) + (ν 0 1).toReal * γ * R) /
        ((1 - γ) * (1 + (ν 0 1).toReal * γ)) := by
  rw [discountedValue_eq_mrpValue _ _ π 0 ν hν hγ0 hγ1, wait_mrpValue]

open Matrix in
-- The plan that takes the action `0` first: after one step its mean of `f` at the last state is
-- that of the policy that always takes the action `1`, one step earlier.
private theorem smallThenLarge_sum (R : ℝ) :
    ∀ (t : ℕ) (f : Fin 2 → ℝ), ∑ h : History (Fin 2) (Fin 2) (t + 1),
      (law (waitProblem R) (waitProblem_stochastic R) smallThenLarge 0 (t + 1) h).toReal *
        f (History.last (t + 1) h) =
      (kernelMatrix (waitProblem R) (fun _ => PMF.pure 1) ^ t *ᵥ f) 0
  | 0, f => by
    rw [sum_law_succ_last _ _ smallThenLarge 0 (fun t _ => PMF.pure (if t = 0 then 0 else 1))
      (fun _ _ => rfl), sum_law_zero, pow_zero, Matrix.one_mulVec]
    simp [Matrix.mulVec, dotProduct, kernelMatrix, Matrix.of_apply, stateKernel, ofPMF, waitProblem]
  | t + 1, f => by
    rw [sum_law_succ_last _ _ smallThenLarge 0 (fun t _ => PMF.pure (if t = 0 then 0 else 1))
      (fun _ _ => rfl)]
    simp only [Nat.add_one_ne_zero, ite_false]
    rw [smallThenLarge_sum R t, pow_succ, ← Matrix.mulVec_mulVec]

-- The plan that takes the action `0` first earns `1` and then what the policy that always takes
-- the action `1` earns, one step later.
private theorem discountedValue_smallThenLarge (R : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    discountedValue (waitProblem R) (waitProblem_stochastic R) smallThenLarge 0 γ =
      1 + γ * discountedValue (waitProblem R) (waitProblem_stochastic R)
        (ofStationary fun _ => 1) 0 γ := by
  set M := waitProblem R
  have hM := waitProblem_stochastic R
  have hsum :=
    (summable_abs_discountedReward M hM smallThenLarge 0 hγ0 hγ1 (abs_reward_le_sum M)).of_abs
  have h0 : expectedReward M hM smallThenLarge 0 0 = 1 := by
    rw [expectedReward_eq_sum M hM smallThenLarge 0
      (fun t _ => PMF.pure (if t = 0 then 0 else 1)) (fun _ _ => rfl), sum_law_zero]
    simp [policyReward, ofPMF, M, waitProblem]
  have hs : ∀ t, expectedReward M hM smallThenLarge 0 (t + 1) =
      expectedReward M hM (ofStationary fun _ => 1) 0 t := fun t => by
    rw [expectedReward_eq_sum M hM smallThenLarge 0
      (fun t _ => PMF.pure (if t = 0 then 0 else 1)) (fun _ _ => rfl),
      expectedReward_eq_sum M hM (ofStationary fun _ => 1) 0 (fun _ _ => PMF.pure 1)
        (fun _ _ => rfl),
      sum_law_stationary M hM (ofStationary fun _ => 1) 0 (fun _ => PMF.pure 1) (fun _ _ => rfl)]
    simp only [Nat.add_one_ne_zero, ite_false]
    exact smallThenLarge_sum R t _
  rw [discountedValue, hsum.tsum_eq_zero_add, discountedValue, pow_zero, one_mul, h0,
    ← tsum_mul_left]
  congr 1
  refine tsum_congr fun t => ?_
  rw [hs, pow_succ]
  ring

/-- **A stationary policy is not enough: with a recurring choice, $1$ now or $5/2$ one step later,
and the factors $1/10$ and $9/10$ of weight $1/2$ each, the plan that takes $1$ once and then always
waits beats every stationary policy, deterministic or randomized.** Consider the Markov decision
process with two states, a ready state and a waiting state, and two actions: in the ready state, the
first action gives the reward $1$ and stays, and the second gives nothing and leads to the waiting
state, which gives the reward $5/2$ and leads back to the ready state, whatever the action. A policy
chooses the law of each action from the whole history; it is stationary when this law depends only
on the current state, and deterministic when the law gives all its mass to one action. The value of
a policy from the ready state is $\sum_{t \ge 0} d(t) E_t$, with $E_t$ its expected reward at step
$t$ and $d(t) = \frac12 (1/10)^t + \frac12 (9/10)^t$. Then:

1. the stationary deterministic policies that take the first action in the ready state have the
   value $50/9$;
2. those that take the second action there have the value $11375/1881$;
3. the plan that takes the first action at the first step and the second action afterwards has the
   value $23857/3762$;
4. every stationary policy, deterministic or randomized, has a value at most $11375/1881$, and so
   below the value $23857/3762$ of that plan.

Source: derived here. -/
theorem mixtureValue_waitProblem :
    (∀ σ : Fin 2 → Fin 2, σ 0 = 0 → mixtureValue (waitProblem (5 / 2)) (waitProblem_stochastic _)
      (ofStationary σ) 0 (fun _ : Fin 2 => 1 / 2) ![1 / 10, 9 / 10] = 50 / 9) ∧
    (∀ σ : Fin 2 → Fin 2, σ 0 = 1 → mixtureValue (waitProblem (5 / 2)) (waitProblem_stochastic _)
      (ofStationary σ) 0 (fun _ : Fin 2 => 1 / 2) ![1 / 10, 9 / 10] = 11375 / 1881) ∧
    mixtureValue (waitProblem (5 / 2)) (waitProblem_stochastic _) smallThenLarge 0
      (fun _ : Fin 2 => 1 / 2) ![1 / 10, 9 / 10] = 23857 / 3762 ∧
    ∀ (ν : Fin 2 → PMF (Fin 2)) (π : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set (Fin 2)))),
      (∀ t h, π.actionLaw t h = ν (History.last t h)) →
      mixtureValue (waitProblem (5 / 2)) (waitProblem_stochastic _) π 0
          (fun _ : Fin 2 => 1 / 2) ![1 / 10, 9 / 10] ≤ 11375 / 1881 ∧
        mixtureValue (waitProblem (5 / 2)) (waitProblem_stochastic _) π 0
          (fun _ : Fin 2 => 1 / 2) ![1 / 10, 9 / 10] <
        mixtureValue (waitProblem (5 / 2)) (waitProblem_stochastic _) smallThenLarge 0
          (fun _ : Fin 2 => 1 / 2) ![1 / 10, 9 / 10] := by
  set M := waitProblem (5 / 2)
  have hM := waitProblem_stochastic (5 / 2 : ℝ)
  have hγ0 : ∀ i, 0 ≤ (![1 / 10, 9 / 10] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> norm_num
  have hγ1 : ∀ i, (![1 / 10, 9 / 10] : Fin 2 → ℝ) i < 1 := fun i => by fin_cases i <;> norm_num
  -- the value of a policy that waits with probability `p` in the state `0`
  have hstat : ∀ (ν : Fin 2 → PMF (Fin 2))
      (π : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set (Fin 2)))),
      (∀ t h, π.actionLaw t h = ν (History.last t h)) →
      mixtureValue M hM π 0 (fun _ : Fin 2 => 1 / 2) ![1 / 10, 9 / 10] =
        1 / 2 * (((1 - (ν 0 1).toReal) + (ν 0 1).toReal * (1 / 10) * (5 / 2)) /
          ((1 - 1 / 10) * (1 + (ν 0 1).toReal * (1 / 10)))) +
        1 / 2 * (((1 - (ν 0 1).toReal) + (ν 0 1).toReal * (9 / 10) * (5 / 2)) /
          ((1 - 9 / 10) * (1 + (ν 0 1).toReal * (9 / 10)))) := by
    intro ν π hν
    rw [(summable_and_mixtureValue_eq M hM π 0 _ _ hγ0 hγ1).2, Fin.sum_univ_two,
      wait_discountedValue _ (hγ0 0) (hγ1 0) ν π hν, wait_discountedValue _ (hγ0 1) (hγ1 1) ν π hν]
    rfl
  have hdet : ∀ σ : Fin 2 → Fin 2, ∀ t h,
      (ofStationary σ).actionLaw t h = (fun s => PMF.pure (σ s)) (History.last t h) :=
    fun _ _ _ => rfl
  have hlarge : mixtureValue M hM (ofStationary fun _ => 1) 0 (fun _ : Fin 2 => 1 / 2)
      ![1 / 10, 9 / 10] = 11375 / 1881 := by
    rw [hstat (fun s => PMF.pure 1) _ (hdet _)]
    simp
    norm_num
  have hstl : mixtureValue M hM smallThenLarge 0 (fun _ : Fin 2 => 1 / 2) ![1 / 10, 9 / 10] =
      23857 / 3762 := by
    rw [(summable_and_mixtureValue_eq M hM smallThenLarge 0 _ _ hγ0 hγ1).2, Fin.sum_univ_two,
      discountedValue_smallThenLarge _ (hγ0 0) (hγ1 0),
      discountedValue_smallThenLarge _ (hγ0 1) (hγ1 1),
      wait_discountedValue _ (hγ0 0) (hγ1 0) (fun s => PMF.pure 1) _ (hdet _),
      wait_discountedValue _ (hγ0 1) (hγ1 1) (fun s => PMF.pure 1) _ (hdet _)]
    simp
    norm_num
  have hbound : ∀ (ν : Fin 2 → PMF (Fin 2))
      (π : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set (Fin 2)))),
      (∀ t h, π.actionLaw t h = ν (History.last t h)) →
      mixtureValue M hM π 0 (fun _ : Fin 2 => 1 / 2) ![1 / 10, 9 / 10] ≤ 11375 / 1881 := by
    intro ν π hν
    rw [hstat ν π hν]
    have hp0 : 0 ≤ (ν 0 1).toReal := ENNReal.toReal_nonneg
    have hp1 : (ν 0 1).toReal ≤ 1 := by
      have := sum_toReal_eq_one (ν 0)
      rw [Fin.sum_univ_two] at this
      linarith [(ENNReal.toReal_nonneg : 0 ≤ (ν 0 0).toReal)]
    set p := (ν 0 1).toReal
    have hD1 : 0 < (1 - 1 / 10 : ℝ) * (1 + p * (1 / 10)) := by positivity
    have hD2 : 0 < (1 - 9 / 10 : ℝ) * (1 + p * (9 / 10)) := by positivity
    have key : 1 / 2 * ((1 - p + p * (1 / 10) * (5 / 2)) / ((1 - 1 / 10) * (1 + p * (1 / 10)))) +
        1 / 2 * ((1 - p + p * (9 / 10) * (5 / 2)) / ((1 - 9 / 10) * (1 + p * (9 / 10)))) =
        ((1 - p + p * (1 / 10) * (5 / 2)) * ((1 - 9 / 10) * (1 + p * (9 / 10))) +
          (1 - p + p * (9 / 10) * (5 / 2)) * ((1 - 1 / 10) * (1 + p * (1 / 10)))) /
          (2 * ((1 - 1 / 10) * (1 + p * (1 / 10))) * ((1 - 9 / 10) * (1 + p * (9 / 10)))) := by
      field_simp
    rw [key, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hp1) (by linarith : (0 : ℝ) ≤ 1850 - 1107 * p)]
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_, hstl, fun ν π hν => ⟨hbound ν π hν, ?_⟩⟩
  · rw [hstat (fun s => PMF.pure (σ s)) _ (hdet σ)]
    simp [hσ]
    norm_num
  · rw [hstat (fun s => PMF.pure (σ s)) _ (hdet σ)]
    simp [hσ]
    norm_num
  · rw [hstl]
    exact (hbound ν π hν).trans_lt (by norm_num)

end Cslib.Algorithms.Lean.MarkovDecision.UnknownDiscount
