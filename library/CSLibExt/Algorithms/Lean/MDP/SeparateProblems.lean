/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Two problems that share nothing can be planned separately

An agent has two tasks at the same time, each with its own states and its own actions, and the
rewards add up. Can they be planned separately? What if only one task can be worked on at each step,
or if a reward counts only when both succeed? Here the two tasks are finite discounted Markov
decision processes with the same discount $0 \le \gamma < 1$, and their product has the pairs of
states and actions, the sum of the rewards and the product of the transition probabilities.

* `product`, `product_stochastic`: the product of two processes.
* `values_add`: the optimal value of the product is the sum of the two optimal values, the value of
  a pair of policies is the sum of their values, a pair of policies optimal at every state is
  optimal at every state, and no deterministic stationary policy of the product, even one whose
  action in one problem depends on the state of the other, does better than the sum.
* `job`, `job_stochastic`: a job that pays $1$ once.
* `one_must_wait`: for two jobs that each pay $1$ once, if only one can be worked on at a time, the
  best value from the start is $1 + \gamma$, not $2$.
* `jointSuccess`, `jointSuccess_stochastic`: two problems coupled by a reward paid only when both
  are in their good state, minus a cost for moving.
* `joint_success`: for that process with discount $1/2$, the optimal values are computed, and no
  single policy that treats the problems separately is optimal at every state.

**Reading.** When every pair of actions is available, the transition probabilities are products of
the transition probabilities of the two problems, the rewards add and the discount is the same, the
two problems can be planned separately without loss: letting a deterministic stationary policy of
the product choose the action in one problem from the states of both cannot improve on the sum of
the separate optimal values. For the two jobs, a limited deterministic stationary policy never works
on both jobs at once, in any state; from the state where neither job is done, the best limited value
is $1 + \gamma$, below the unrestricted value $2$. In the example with a reward for joint success,
no single separate policy is optimal at every state. Not claimed: more than two problems,
approximate independence, or learning.

## References

* S. P. Singh and D. Cohn, *How to Dynamically Merge Markov Decision Processes*, NIPS 10 (1998),
  1057–1063, Sections 1.3 and 2.1 (not read; unverified).
* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley
  (1994), Section 6.2, pp. 146–157 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.SeparateProblems

open Cslib.Algorithms.Lean.MarkovDecision

variable {S₁ A₁ S₂ A₂ : Type*} [Fintype S₁] [Fintype A₁] [Nonempty A₁] [Fintype S₂]
  [Fintype A₂] [Nonempty A₂]

/-- **The process of two problems that share nothing.** For Markov decision processes $M_1$ and
$M_2$, the process on the pairs of states $(s_1, s_2)$ with the pairs of actions $(a_1, a_2)$, the
reward $r_1(s_1, a_1) + r_2(s_2, a_2)$ and the transition probability
$P_1(s_1, a_1, s_1') \, P_2(s_2, a_2, s_2')$.

Source: the composite process of S. P. Singh and D. Cohn, *How to Dynamically Merge Markov Decision
Processes*, NIPS 10 (1998), 1057–1063, Section 1.3, pp. 1058–1059 (not read; unverified), with the
pairs of states and actions, the sum of the rewards, the product of the transition probabilities and
the same discount. -/
def product (M₁ : MDP S₁ A₁ ℝ) (M₂ : MDP S₂ A₂ ℝ) : MDP (S₁ × S₂) (A₁ × A₂) ℝ where
  reward s a := M₁.reward s.1 a.1 + M₂.reward s.2 a.2
  prob s a s' := M₁.prob s.1 a.1 s'.1 * M₂.prob s.2 a.2 s'.2

omit [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂] in
/-- **The process of two problems has transition probabilities.** If the transition probabilities of
$M_1$ and $M_2$ are nonnegative and sum to $1$, so are those of their product.

Source: derived here. -/
theorem product_stochastic {M₁ : MDP S₁ A₁ ℝ} {M₂ : MDP S₂ A₂ ℝ} (hM₁ : M₁.Stochastic)
    (hM₂ : M₂.Stochastic) : (product M₁ M₂).Stochastic := by
  refine ⟨fun s a s' => mul_nonneg (hM₁.1 _ _ _) (hM₂.1 _ _ _), fun s a => ?_⟩
  change ∑ s' : S₁ × S₂, M₁.prob s.1 a.1 s'.1 * M₂.prob s.2 a.2 s'.2 = 1
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hM₂.2, mul_one, hM₁.2]

omit [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂] in
-- The action value of the product at a sum of values is the sum of the action values.
private theorem qValue_product {M₁ : MDP S₁ A₁ ℝ} {M₂ : MDP S₂ A₂ ℝ} (hM₁ : M₁.Stochastic)
    (hM₂ : M₂.Stochastic) (γ : ℝ) (V₁ : S₁ → ℝ) (V₂ : S₂ → ℝ) (s : S₁ × S₂) (a : A₁ × A₂) :
    qValue (product M₁ M₂) γ (fun s => V₁ s.1 + V₂ s.2) s a =
      qValue M₁ γ V₁ s.1 a.1 + qValue M₂ γ V₂ s.2 a.2 := by
  change M₁.reward s.1 a.1 + M₂.reward s.2 a.2 +
      γ * ∑ s' : S₁ × S₂, M₁.prob s.1 a.1 s'.1 * M₂.prob s.2 a.2 s'.2 * (V₁ s'.1 + V₂ s'.2) =
    M₁.reward s.1 a.1 + γ * ∑ x, M₁.prob s.1 a.1 x * V₁ x +
      (M₂.reward s.2 a.2 + γ * ∑ y, M₂.prob s.2 a.2 y * V₂ y)
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x, ∑ y, M₁.prob s.1 a.1 x * M₂.prob s.2 a.2 y * V₁ x = M₁.prob s.1 a.1 x * V₁ x :=
    fun x => by
      rw [show ∑ y, M₁.prob s.1 a.1 x * M₂.prob s.2 a.2 y * V₁ x =
          M₁.prob s.1 a.1 x * V₁ x * ∑ y, M₂.prob s.2 a.2 y by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring, hM₂.2, mul_one]
  have h2 : ∀ y, ∑ x, M₁.prob s.1 a.1 x * M₂.prob s.2 a.2 y * V₂ y = M₂.prob s.2 a.2 y * V₂ y :=
    fun y => by
      rw [show ∑ x, M₁.prob s.1 a.1 x * M₂.prob s.2 a.2 y * V₂ y =
          M₂.prob s.2 a.2 y * V₂ y * ∑ x, M₁.prob s.1 a.1 x by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring, hM₁.2, mul_one]
  have hsum : ∑ x, ∑ y, M₁.prob s.1 a.1 x * M₂.prob s.2 a.2 y * (V₁ x + V₂ y) =
      ∑ x, M₁.prob s.1 a.1 x * V₁ x + ∑ y, M₂.prob s.2 a.2 y * V₂ y := by
    simp only [mul_add, Finset.sum_add_distrib, h1]
    rw [Finset.sum_comm]
    simp only [h2]
  rw [hsum]
  ring

-- The Bellman operator of the product at a sum of values is the sum of the Bellman operators.
private theorem bellman_product {M₁ : MDP S₁ A₁ ℝ} {M₂ : MDP S₂ A₂ ℝ} (hM₁ : M₁.Stochastic)
    (hM₂ : M₂.Stochastic) (γ : ℝ) (V₁ : S₁ → ℝ) (V₂ : S₂ → ℝ) :
    bellman (product M₁ M₂) γ (fun s => V₁ s.1 + V₂ s.2) =
      fun s => bellman M₁ γ V₁ s.1 + bellman M₂ γ V₂ s.2 := by
  funext s
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun a _ => ?_
    rw [qValue_product hM₁ hM₂]
    exact add_le_add (policyBellman_le_bellman (fun _ => a.1) V₁ s.1)
      (policyBellman_le_bellman (fun _ => a.2) V₂ s.2)
  · refine le_trans ?_
      (Finset.le_sup' _ (Finset.mem_univ (greedy M₁ γ V₁ s.1, greedy M₂ γ V₂ s.2)))
    rw [qValue_product hM₁ hM₂, qValue_greedy, qValue_greedy]

-- A function above its image under the Bellman operator of a policy lies above the policy value.
private theorem policyValue_le_of_policyBellman_le {S A : Type*} [Fintype S] [Finite A]
    {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → A) {W : S → ℝ} (h : policyBellman M γ π W ≤ W) :
    policyValue M γ hM hγ0 hγ1 π ≤ W := by
  cases nonempty_fintype A
  classical
  rw [← Simplex.stochValue_ofDet hM hγ0 hγ1 π]
  refine Simplex.mrpValue_le _ hγ0 hγ1 fun s => ?_
  rw [← Simplex.sum_prob_mul_qValue]
  have hs : qValue M γ W s (π s) ≤ W s := h s
  simpa [Simplex.StochasticPolicy.ofDet_prob] using hs

-- A function that dominates every action value and equals one of them is a Bellman fixed point.
private theorem bellman_eq_of {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {M : MDP S A ℝ} {γ : ℝ} {W : S → ℝ} (hle : ∀ s a, qValue M γ W s a ≤ W s)
    (hex : ∀ s, ∃ a, qValue M γ W s a = W s) : bellman M γ W = W := by
  funext s
  apply le_antisymm (Finset.sup'_le _ _ fun a _ => hle s a)
  obtain ⟨a, ha⟩ := hex s
  rw [← ha]
  exact Finset.le_sup' _ (Finset.mem_univ a)

/-- **For two finite processes with the same discount, separate states and actions and added
rewards, the optimal value of the product is the sum of the two optimal values, the value of a pair
of policies is the sum of their values, a pair of policies optimal at every state is optimal at
every state, and no deterministic stationary policy of the product, even one whose action in one
problem depends on the state of the other, does better than the sum.** Let $M_1$ and $M_2$ be Markov
decision processes with finite sets of states $S_i$, finite nonempty sets of actions $A_i$, real
rewards $r_i$ and transition probabilities $P_i$ that are nonnegative and sum to $1$, and let
$0 \le \gamma < 1$ be their common discount. Write $V_i^*$ for the optimal values, $V^\pi$ for the
values of deterministic stationary policies, and $M$ for the product of $M_1$ and $M_2$.

1. $V^*_M(s_1, s_2) = V_1^*(s_1) + V_2^*(s_2)$ for all states.
2. For policies $\pi_1$ of $M_1$ and $\pi_2$ of $M_2$, the policy that plays
   $(\pi_1(s_1), \pi_2(s_2))$ has value $V^{\pi_1}(s_1) + V^{\pi_2}(s_2)$.
3. If $V^{\pi_1} = V_1^*$ and $V^{\pi_2} = V_2^*$, then that policy has value $V^*_M$.
4. Every deterministic stationary policy $\pi$ of $M$ has value
   $V^\pi(s_1, s_2) \le V_1^*(s_1) + V_2^*(s_2)$.

Source: items 1 to 3 are in S. P. Singh and D. Cohn, *How to Dynamically Merge Markov Decision
Processes*, NIPS 10 (1998), 1057–1063 (not read; unverified): Section 1.3, pp. 1058–1059, defines
the composite process and says that with independent actions one does what is optimal in each
process; Section 2.1, p. 1061, states that the optimal value of the composite process is the sum of
the optimal values when the actions are not constrained. Item 4 combines item 1 with the fact that
no deterministic stationary policy has a value above the optimal value: M. L. Puterman, *Markov
Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley (1994), Section 6.2, pp. 146–157
(not read; unverified). Derived here: the proofs. -/
theorem values_add (M₁ : MDP S₁ A₁ ℝ) (M₂ : MDP S₂ A₂ ℝ) {γ : ℝ} (hM₁ : M₁.Stochastic)
    (hM₂ : M₂.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optimalValue (product M₁ M₂) γ (product_stochastic hM₁ hM₂) hγ0 hγ1 =
      (fun s => optimalValue M₁ γ hM₁ hγ0 hγ1 s.1 + optimalValue M₂ γ hM₂ hγ0 hγ1 s.2) ∧
    (∀ (π₁ : S₁ → A₁) (π₂ : S₂ → A₂),
      policyValue (product M₁ M₂) γ (product_stochastic hM₁ hM₂) hγ0 hγ1
          (fun s => (π₁ s.1, π₂ s.2)) =
        fun s => policyValue M₁ γ hM₁ hγ0 hγ1 π₁ s.1 + policyValue M₂ γ hM₂ hγ0 hγ1 π₂ s.2) ∧
    (∀ (π₁ : S₁ → A₁) (π₂ : S₂ → A₂),
      policyValue M₁ γ hM₁ hγ0 hγ1 π₁ = optimalValue M₁ γ hM₁ hγ0 hγ1 →
      policyValue M₂ γ hM₂ hγ0 hγ1 π₂ = optimalValue M₂ γ hM₂ hγ0 hγ1 →
      policyValue (product M₁ M₂) γ (product_stochastic hM₁ hM₂) hγ0 hγ1
          (fun s => (π₁ s.1, π₂ s.2)) =
        optimalValue (product M₁ M₂) γ (product_stochastic hM₁ hM₂) hγ0 hγ1) ∧
    ∀ π : S₁ × S₂ → A₁ × A₂, ∀ s,
      policyValue (product M₁ M₂) γ (product_stochastic hM₁ hM₂) hγ0 hγ1 π s ≤
        optimalValue M₁ γ hM₁ hγ0 hγ1 s.1 + optimalValue M₂ γ hM₂ hγ0 hγ1 s.2 := by
  have hM := product_stochastic hM₁ hM₂
  have hV : (fun s : S₁ × S₂ => optimalValue M₁ γ hM₁ hγ0 hγ1 s.1 +
      optimalValue M₂ γ hM₂ hγ0 hγ1 s.2) =
      optimalValue (product M₁ M₂) γ (product_stochastic hM₁ hM₂) hγ0 hγ1 := by
    apply eq_optimalValue_of_bellman_eq hM hγ0 hγ1
    rw [bellman_product hM₁ hM₂, bellman_optimalValue hM₁ hγ0 hγ1,
      bellman_optimalValue hM₂ hγ0 hγ1]
  have hpol : ∀ (π₁ : S₁ → A₁) (π₂ : S₂ → A₂),
      policyValue (product M₁ M₂) γ (product_stochastic hM₁ hM₂) hγ0 hγ1
          (fun s => (π₁ s.1, π₂ s.2)) =
        fun s => policyValue M₁ γ hM₁ hγ0 hγ1 π₁ s.1 + policyValue M₂ γ hM₂ hγ0 hγ1 π₂ s.2 := by
    intro π₁ π₂
    symm
    apply eq_policyValue_of_policyBellman_eq hM hγ0 hγ1
    funext s
    have h1 := congrFun (policyBellman_policyValue hM₁ hγ0 hγ1 π₁) s.1
    have h2 := congrFun (policyBellman_policyValue hM₂ hγ0 hγ1 π₂) s.2
    simp only [policyBellman] at h1 h2 ⊢
    rw [qValue_product hM₁ hM₂, h1, h2]
  refine ⟨hV.symm, hpol, fun π₁ π₂ h1 h2 => ?_, fun π s => ?_⟩
  · rw [hpol, h1, h2]
    exact hV
  · have h := policyValue_le_optimalValue hM hγ0 hγ1 π s
    rw [← hV] at h
    exact h

/-- **A job that pays $1$ once.** The process with the states $0$ (not done) and $1$ (done) and the
actions $0$ (wait) and $1$ (work): working moves to the state $1$ and pays $1$ if the job is not
done, and pays $0$ otherwise; waiting keeps the state and pays $0$.

Source: introduced here. -/
def job : MDP (Fin 2) (Fin 2) ℝ where
  reward s a := if s = 0 ∧ a = 1 then 1 else 0
  prob s a s' := if s' = (if a = 1 then 1 else s) then 1 else 0

/-- **The job has transition probabilities.** The transition probabilities of the job are
nonnegative and sum to $1$.

Source: derived here. -/
theorem job_stochastic : job.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · change 0 ≤ (if s' = (if a = 1 then 1 else s) then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  · change ∑ s', (if s' = (if a = 1 then 1 else s) then (1 : ℝ) else 0) = 1
    rw [Finset.sum_ite_eq']
    simp

/-- **Two jobs that each pay $1$ once, with a discount $0 \le \gamma < 1$: if only one of them can
be worked on at a time, the best value from the start is $1 + \gamma$, while the sum of the two
separate optimal values is $2$.** Let $M$ be the product of two copies of the job. A limited policy
is a deterministic stationary policy of $M$ that never works on both jobs at once.

1. The optimal value of one job from the state not done is $1$.
2. Every limited policy has value at most $1 + \gamma$ from the state where neither job is done.
3. The limited policy that works on the first job while it is not done and then on the second has
   value $1 + \gamma$ there.
4. $1 + \gamma$ is smaller than $2$, the sum of the two separate optimal values.

Every limited policy is a policy of $M$, so the sum of the separate values is an upper bound for it;
here the bound is not attained.

Source: that the optimal value of the composite process under constraints on the pairs of actions is
at most the sum of the separate optimal values, the bound of the last paragraph, is stated in S. P.
Singh and D. Cohn, *How to Dynamically Merge Markov Decision Processes*, NIPS 10 (1998), 1057–1063,
Section 2.1, p. 1061 (not read; unverified). Derived here: items 1 to 4, with their proofs. -/
theorem one_must_wait {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optimalValue job γ job_stochastic hγ0 hγ1 0 = 1 ∧
    (∀ π : Fin 2 × Fin 2 → Fin 2 × Fin 2, (∀ s, π s ≠ (1, 1)) →
      policyValue (product job job) γ (product_stochastic job_stochastic job_stochastic) hγ0 hγ1
        π (0, 0) ≤ 1 + γ) ∧
    policyValue (product job job) γ (product_stochastic job_stochastic job_stochastic) hγ0 hγ1
      (fun s => if s.1 = 0 then (1, 0) else (0, 1)) (0, 0) = 1 + γ ∧
    1 + γ < optimalValue job γ job_stochastic hγ0 hγ1 0 +
      optimalValue job γ job_stochastic hγ0 hγ1 0 := by
  have hjob : optimalValue job γ job_stochastic hγ0 hγ1 = fun s => if s = 0 then 1 else 0 := by
    symm
    apply eq_optimalValue_of_bellman_eq job_stochastic hγ0 hγ1
    apply bellman_eq_of
    · intro s a
      fin_cases s <;> fin_cases a <;> simp [qValue, job]
      linarith
    · intro s
      fin_cases s
      · exact ⟨1, by simp [qValue, job]⟩
      · exact ⟨0, by simp [qValue, job]⟩
  have hM := product_stochastic job_stochastic job_stochastic
  set W : Fin 2 × Fin 2 → ℝ := fun s =>
    if s = (0, 0) then 1 + γ else if s = (1, 1) then 0 else 1 with hW
  have hqW : ∀ s a, a ≠ (1, 1) → qValue (product job job) γ W s a ≤ W s := by
    intro s a ha
    obtain ⟨s1, s2⟩ := s
    obtain ⟨a1, a2⟩ := a
    fin_cases s1 <;> fin_cases s2 <;> fin_cases a1 <;> fin_cases a2 <;>
      simp [qValue, product, job, Fintype.sum_prod_type, Fin.sum_univ_two, hW] at ha ⊢ <;>
      nlinarith
  have hσ : policyBellman (product job job) γ (fun s => if s.1 = 0 then (1, 0) else (0, 1)) W =
      W := by
    funext s
    obtain ⟨s1, s2⟩ := s
    fin_cases s1 <;> fin_cases s2 <;>
      simp [policyBellman, qValue, product, job, Fintype.sum_prod_type, Fin.sum_univ_two, hW]
  refine ⟨by rw [hjob]; simp, fun π hπ => ?_, ?_, ?_⟩
  · have h := policyValue_le_of_policyBellman_le hM hγ0 hγ1 π (W := W)
      (fun s => hqW s (π s) (hπ s)) (0, 0)
    simpa [hW] using h
  · rw [← eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 _ hσ]
    simp [hW]
  · rw [hjob]
    simp only [ite_true]
    linarith

/-- **Two problems coupled by a reward for joint success.** The process on the pairs $(s_1, s_2)$ of
states in $\{0, 1\}$, with actions $(a_1, ())$: the first problem stays for $a_1 = 0$ and moves to
its other state for $a_1 = 1$, and the second problem keeps its state. The reward is $1$ when both
problems are in the state $1$, minus $1/2$ for moving.

Source: introduced here. -/
noncomputable def jointSuccess : MDP (Fin 2 × Fin 2) (Fin 2 × Unit) ℝ where
  reward s a := (if s = (1, 1) then 1 else 0) - (if a.1 = 1 then 1 / 2 else 0)
  prob s a s' := (if s'.1 = (if a.1 = 1 then (if s.1 = 0 then 1 else 0) else s.1) then 1 else 0) *
    (if s'.2 = s.2 then 1 else 0)

/-- **The jointly rewarded process has transition probabilities.** Its transition probabilities are
nonnegative and sum to $1$.

Source: derived here. -/
theorem jointSuccess_stochastic : jointSuccess.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · change 0 ≤ (if s'.1 = (if a.1 = 1 then (if s.1 = 0 then 1 else 0) else s.1) then (1 : ℝ)
      else 0) * (if s'.2 = s.2 then 1 else 0)
    split_ifs <;> norm_num
  · change ∑ s' : Fin 2 × Fin 2, (if s'.1 = (if a.1 = 1 then (if s.1 = 0 then 1 else 0) else s.1)
      then (1 : ℝ) else 0) * (if s'.2 = s.2 then 1 else 0) = 1
    obtain ⟨s1, s2⟩ := s
    obtain ⟨a1, a2⟩ := a
    rw [Fintype.sum_prod_type]
    fin_cases s1 <;> fin_cases s2 <;> fin_cases a1 <;> simp

/-- **In an example of two problems coupled by a reward paid only when both are in their good state,
minus $1/2$ for moving the first, with discount $1/2$, no single policy that treats the problems
separately is optimal at every state.** For the jointly rewarded process with discount $1/2$, write
$V^*$ for its optimal value.

1. $V^*(0, 0) = 0$, $V^*(1, 0) = 0$, $V^*(0, 1) = 1/2$ and $V^*(1, 1) = 2$.
2. The policy that moves only in the state $(0, 1)$ has value $V^*$.
3. For every policy $\pi_1$ of the first problem and $\pi_2$ of the second, there is a state at
   which the policy that plays $(\pi_1(s_1), \pi_2(s_2))$ does not have the value $V^*$.

Source: derived here. -/
theorem joint_success :
    let V := optimalValue jointSuccess (1 / 2) jointSuccess_stochastic (by norm_num) (by norm_num)
    V (0, 0) = 0 ∧ V (1, 0) = 0 ∧ V (0, 1) = 1 / 2 ∧ V (1, 1) = 2 ∧
    policyValue jointSuccess (1 / 2) jointSuccess_stochastic (by norm_num) (by norm_num)
      (fun s => (if s = (0, 1) then 1 else 0, ())) = V ∧
    ∀ (π₁ : Fin 2 → Fin 2) (π₂ : Fin 2 → Unit),
      policyValue jointSuccess (1 / 2) jointSuccess_stochastic (by norm_num) (by norm_num)
        (fun s => (π₁ s.1, π₂ s.2)) ≠ V := by
  intro V
  have hγ0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ1 : (1 : ℝ) / 2 < 1 := by norm_num
  set W : Fin 2 × Fin 2 → ℝ := fun s =>
    if s = (0, 1) then 1 / 2 else if s = (1, 1) then 2 else 0 with hW
  have hVW : V = W := by
    symm
    apply eq_optimalValue_of_bellman_eq jointSuccess_stochastic hγ0 hγ1
    apply bellman_eq_of
    · intro s a
      obtain ⟨s1, s2⟩ := s
      obtain ⟨a1, a2⟩ := a
      fin_cases s1 <;> fin_cases s2 <;> fin_cases a1 <;>
        simp [qValue, jointSuccess, Fintype.sum_prod_type, Fin.sum_univ_two, hW] <;> norm_num
    · intro s
      obtain ⟨s1, s2⟩ := s
      fin_cases s1 <;> fin_cases s2
      · exact ⟨(0, ()), by simp [qValue, jointSuccess, Fintype.sum_prod_type, Fin.sum_univ_two, hW]⟩
      · exact ⟨(1, ()), by
          simp [qValue, jointSuccess, Fintype.sum_prod_type, Fin.sum_univ_two, hW]; norm_num⟩
      · exact ⟨(0, ()), by simp [qValue, jointSuccess, Fintype.sum_prod_type, Fin.sum_univ_two, hW]⟩
      · exact ⟨(0, ()), by
          simp [qValue, jointSuccess, Fintype.sum_prod_type, Fin.sum_univ_two, hW]; norm_num⟩
  have hσ : policyBellman jointSuccess (1 / 2) (fun s => (if s = (0, 1) then 1 else 0, ())) W =
      W := by
    funext s
    obtain ⟨s1, s2⟩ := s
    fin_cases s1 <;> fin_cases s2 <;>
      simp [policyBellman, qValue, jointSuccess, Fintype.sum_prod_type, Fin.sum_univ_two, hW] <;>
      norm_num
  refine ⟨by rw [hVW]; simp [hW], by rw [hVW]; simp [hW], by rw [hVW]; simp [hW],
    by rw [hVW]; simp [hW], ?_, fun π₁ π₂ h => ?_⟩
  · rw [hVW]
    exact (eq_policyValue_of_policyBellman_eq jointSuccess_stochastic hγ0 hγ1 _ hσ).symm
  · have hb := policyBellman_policyValue jointSuccess_stochastic hγ0 hγ1
      (fun s => (π₁ s.1, π₂ s.2))
    rw [h, hVW] at hb
    have h00 := congrFun hb (0, 0)
    have h01 := congrFun hb (0, 1)
    dsimp only [policyBellman] at h00 h01
    generalize π₁ 0 = p at h00 h01
    fin_cases p
    · simp [qValue, jointSuccess, Fintype.sum_prod_type, Fin.sum_univ_two, hW] at h01
    · simp [qValue, jointSuccess, Fintype.sum_prod_type, Fin.sum_univ_two, hW] at h00

end Cslib.Algorithms.Lean.MarkovDecision.SeparateProblems
