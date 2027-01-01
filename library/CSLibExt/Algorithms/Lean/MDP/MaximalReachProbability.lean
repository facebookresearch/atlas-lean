/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyOptimality
import Mathlib.Tactic

/-!
# The largest probability of reaching a goal is the least fixed point of its Bellman equation

For a stochastic Markov decision process with finitely many states and actions, at least one action,
transition probabilities $P(s, a, s')$ and a finite set $G$ of goal states, the limit $V^*$ of value
iteration from the indicator of $G$, in the process stopped at the goal, is the least nonnegative
solution of the equation of reaching, $V^* = 1$ on $G$ and
$V^*(s) = \max_a \sum_{s'} P(s, a, s') V^*(s')$ off $G$. No deterministic stationary policy reaches
$G$ with a larger probability, nor is a history-dependent randomized policy in $G$ after $N$
transitions of the stopped process with a larger probability, and one deterministic stationary
policy attains $V^*$ from every state. Unlike the discounted case, a policy that attains the maximum
of the equation need not reach the goal, and the equation has other solutions with values in
$[0, 1]$ (tests).

* `stopped`, `maxReach`, `reach`: the process stopped at the goal, the largest probability of
  reaching the goal, and the probability of a deterministic stationary policy.
* `stopped_stochastic`, `maxReach_spec`, `maxReach_le`: the stopped process is stochastic, and the
  largest probability is the least solution of the equation of reaching.
* `reach_le_maxReach`, `sum_law_le_maxReach`, `exists_reach_eq_maxReach`: no policy does better,
  and one deterministic stationary policy attains it.

## References

* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley
  (1994), Section 7.2.
* C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press (2008), Section 10.6.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.MaximalReach

open Filter Topology Finset

universe u

variable {S A : Type u} [DecidableEq S]

/-- **The process stopped at the goal.** For a Markov decision process $M$ with states $S$, actions
$A$ and transition probabilities $P(s, a, s')$, and a finite set $G$ of goal states: the process
with the same states and actions, rewards $0$, the transition probabilities $P(s, a, s')$ at every
state $s \notin G$, and, at every goal state $s$, every action staying at $s$ with probability $1$.

Source: in substance, Baier and Katoen (2008), Section 10.6, and Puterman (1994), Section 7.2. -/
def stopped (M : MDP S A ℝ) (G : Finset S) : MDP S A ℝ where
  reward _ _ := 0
  prob s a y := if s ∈ G then (if y = s then 1 else 0) else M.prob s a y

/-- **The largest probability of reaching the goal.** For a model $M$ with finitely many states and
actions, at least one action, and a finite set $G$ of goal states: the limit
$V^*(s) = \sup_k (T^k 1_G)(s)$ of value iteration from the indicator $1_G$ of $G$ in the process
stopped at the goal, where $(T V)(s) = V(s)$ for $s \in G$ and
$(T V)(s) = \max_a \sum_{s'} P(s, a, s') V(s')$ otherwise. For a stochastic model the theorems below
make it the largest probability of reaching $G$ over the deterministic stationary policies. For an
unbounded sequence Lean's supremum is $0$.

Source: in substance, Baier and Katoen (2008), Section 10.6, and Puterman (1994), Section 7.2. -/
noncomputable def maxReach [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A ℝ) (G : Finset S)
    (s : S) : ℝ :=
  ⨆ k : ℕ, valueIteration (stopped M G) 1 k (fun x => if x ∈ G then 1 else 0) s

/-- **The probability that a deterministic stationary policy reaches the goal.** For a model $M$
with finitely many states, a finite set $G$ of goal states and a deterministic stationary policy
$\pi$: the supremum $\sup_k (T_\pi^k 1_G)(s)$, where $(T_\pi V)(s) = V(s)$ for $s \in G$ and
$(T_\pi V)(s) = \sum_{s'} P(s, \pi(s), s') V(s')$ otherwise, so that the iterates follow the
first-step recursion of the probability of reaching $G$ within $k$ steps under $\pi$. For an
unbounded sequence Lean's supremum is $0$.

Source: in substance, Baier and Katoen (2008), Section 10.6, and Puterman (1994), Section 7.2. -/
noncomputable def reach [Fintype S] (M : MDP S A ℝ) (G : Finset S) (π : S → A) (s : S) : ℝ :=
  ⨆ k : ℕ, (policyBellman (stopped M G) 1 π)^[k] (fun x => if x ∈ G then 1 else 0) s

variable [Fintype S] {M : MDP S A ℝ} {G : Finset S}

/-- **The process stopped at the goal is stochastic.** For a stochastic model with finitely many
states and a finite set $G$ of goal states, the process stopped at the goal has nonnegative
transition probabilities of sum $1$ from every state and action.

Source: in substance, Baier and Katoen (2008), Section 10.6. -/
theorem stopped_stochastic (hM : M.Stochastic) : (stopped M G).Stochastic := by
  refine ⟨fun s a y => ?_, fun s a => ?_⟩
  · simp only [stopped]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact hM.1 s a y
  · simp only [stopped]
    split_ifs with hs
    · simp
    · exact hM.2 s a

-- An action value in the stopped process: the value itself at a goal state, the mean of the next
-- value elsewhere.
private theorem qValue_stopped (V : S → ℝ) (s : S) (a : A) :
    qValue (stopped M G) 1 V s a = if s ∈ G then V s else ∑ y, M.prob s a y * V y := by
  simp only [qValue, stopped, zero_add, one_mul]
  split_ifs with hs
  · simp
  · rfl

-- The Bellman operator of the stopped process.
private theorem bellman_stopped [Fintype A] [Nonempty A] (V : S → ℝ) (s : S) :
    bellman (stopped M G) 1 V s =
      if s ∈ G then V s else univ.sup' univ_nonempty fun a => ∑ y, M.prob s a y * V y := by
  simp only [bellman, qValue_stopped]
  split_ifs with hs
  · exact sup'_const _ _
  · rfl

omit [DecidableEq S] in
-- A mean of values in `[0, 1]` lies in `[0, 1]`.
private theorem sum_mem (hM : M.Stochastic) {V : S → ℝ} (hV : ∀ y, 0 ≤ V y ∧ V y ≤ 1) (s : S)
    (a : A) : 0 ≤ ∑ y, M.prob s a y * V y ∧ ∑ y, M.prob s a y * V y ≤ 1 := by
  refine ⟨sum_nonneg fun y _ => mul_nonneg (hM.1 s a y) (hV y).1, ?_⟩
  calc ∑ y, M.prob s a y * V y ≤ ∑ y, M.prob s a y * 1 :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hV y).2 (hM.1 s a y)
    _ = 1 := by rw [← sum_mul, hM.2 s a, one_mul]

omit [Fintype S] in
-- An operator on values that is monotone, keeps the values at the goal and keeps `[0, 1]`.
private def Good (G : Finset S) (T : (S → ℝ) → S → ℝ) : Prop :=
  (∀ V W, V ≤ W → T V ≤ T W) ∧ (∀ V, ∀ s ∈ G, T V s = V s) ∧
    ∀ V, (∀ y, 0 ≤ V y ∧ V y ≤ 1) → ∀ s, 0 ≤ T V s ∧ T V s ≤ 1

omit [Fintype S] in
-- The iterates of such an operator from the indicator of the goal: in `[0, 1]`, equal to `1` at
-- the goal, nondecreasing, and convergent to their supremum.
private theorem iterate_spec {T : (S → ℝ) → S → ℝ} (hT : Good G T) :
    (∀ k s, 0 ≤ T^[k] (fun x => if x ∈ G then 1 else 0) s ∧
      T^[k] (fun x => if x ∈ G then 1 else 0) s ≤ 1) ∧
    (∀ k, ∀ s ∈ G, T^[k] (fun x => if x ∈ G then 1 else 0) s = 1) ∧
    (∀ s, BddAbove (Set.range fun k => T^[k] (fun x => if x ∈ G then 1 else 0) s)) ∧
    ∀ s, Tendsto (fun k => T^[k] (fun x => if x ∈ G then 1 else 0) s) atTop
      (𝓝 (⨆ k, T^[k] (fun x => if x ∈ G then 1 else 0) s)) := by
  obtain ⟨hmono, hG, hunit⟩ := hT
  set g : S → ℝ := fun x => if x ∈ G then 1 else 0 with hg
  have hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => by simp only [hg]; split_ifs <;> norm_num
  have h01 : ∀ k s, 0 ≤ T^[k] g s ∧ T^[k] g s ≤ 1 := by
    intro k
    induction k with
    | zero => exact hg01
    | succ k ih => rw [Function.iterate_succ_apply']; exact hunit _ ih
  have hle : ∀ k, T^[k] g ≤ T^[k + 1] g := by
    intro k
    induction k with
    | zero =>
      intro s
      change g s ≤ T g s
      by_cases hs : s ∈ G
      · rw [hG _ s hs]
      · simp only [hg, hs, ↓reduceIte]
        exact (hunit g hg01 s).1
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' T (k + 1)]
      exact hmono _ _ ih
  have hbdd : ∀ s, BddAbove (Set.range fun k => T^[k] g s) :=
    fun s => ⟨1, by rintro _ ⟨k, rfl⟩; exact (h01 k s).2⟩
  refine ⟨h01, fun k => ?_, hbdd,
    fun s => tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k => hle k s) (hbdd s)⟩
  induction k with
  | zero => intro s hs; simp [hg, hs]
  | succ k ih => intro s hs; rw [Function.iterate_succ_apply', hG _ s hs, ih s hs]

-- The Bellman operator of the stopped process is such an operator.
private theorem good_bellman [Fintype A] [Nonempty A] (hM : M.Stochastic) :
    Good G (bellman (stopped M G) 1) :=
  ⟨fun _ _ h => bellman_mono (stopped_stochastic hM) zero_le_one h,
    fun V s hs => by rw [bellman_stopped, ite_eq_left hs],
    fun V hV s => by
      rw [bellman_stopped]
      split_ifs with hs
      · exact hV s
      · obtain ⟨a⟩ := (inferInstance : Nonempty A)
        exact ⟨(sum_mem hM hV s a).1.trans (le_sup' (fun a => ∑ y, M.prob s a y * V y)
          (mem_univ a)), sup'_le _ _ fun b _ => (sum_mem hM hV s b).2⟩⟩

-- So is the operator of every deterministic stationary policy of the stopped process.
private theorem good_policy (hM : M.Stochastic) (π : S → A) :
    Good G (policyBellman (stopped M G) 1 π) :=
  ⟨fun _ _ h => policyBellman_mono (stopped_stochastic hM) zero_le_one π h,
    fun V s hs => by simp only [policyBellman, qValue_stopped, ite_eq_left hs],
    fun V hV s => by
      simp only [policyBellman, qValue_stopped]
      split_ifs with hs
      · exact hV s
      · exact sum_mem hM hV s (π s)⟩

-- Every iterate of value iteration lies below the largest probability.
private theorem le_maxReach [Fintype A] [Nonempty A] (hM : M.Stochastic) (k : ℕ) (s : S) :
    valueIteration (stopped M G) 1 k (fun x => if x ∈ G then 1 else 0) s ≤ maxReach M G s :=
  le_ciSup ((iterate_spec (good_bellman hM)).2.2.1 s) k

/-- **The largest probability of reaching the goal lies in $[0, 1]$, is $1$ on the goal and solves
the Bellman equation of reaching.** For a stochastic model with finitely many states and actions, at
least one action, and a finite set $G$ of goal states, with $V^*$ the largest probability of
reaching $G$, $0 \le V^*(s) \le 1$ for every state $s$, $V^*(s) = 1$ for $s \in G$, and
$V^*(s) = \max_a \sum_{s'} P(s, a, s') V^*(s')$ for $s \notin G$.

Source: in substance, Baier and Katoen (2008), Section 10.6, and Puterman (1994), Section 7.2. -/
theorem maxReach_spec [Fintype A] [Nonempty A] (hM : M.Stochastic) :
    (∀ s, 0 ≤ maxReach M G s ∧ maxReach M G s ≤ 1) ∧ (∀ s ∈ G, maxReach M G s = 1) ∧
      ∀ s ∉ G, maxReach M G s =
        Finset.univ.sup' Finset.univ_nonempty fun a => ∑ y, M.prob s a y * maxReach M G y := by
  have h01 : ∀ s, 0 ≤ maxReach M G s ∧ maxReach M G s ≤ 1 := fun s =>
    ⟨((iterate_spec (good_bellman hM)).1 0 s).1.trans (le_maxReach hM 0 s),
      ciSup_le fun k => ((iterate_spec (good_bellman hM)).1 k s).2⟩
  refine ⟨h01, fun s hs => ?_, fun s hs => ?_⟩
  · have h1 : ∀ k, valueIteration (stopped M G) 1 k (fun x => if x ∈ G then 1 else 0) s = 1 :=
      fun k => (iterate_spec (good_bellman hM)).2.1 k s hs
    simp only [maxReach, h1, ciSup_const]
  · apply le_antisymm
    · refine ciSup_le fun k => ?_
      cases k with
      | zero =>
        simp only [valueIteration, Function.iterate_zero, id, ite_eq_right hs]
        obtain ⟨a⟩ := (inferInstance : Nonempty A)
        exact (sum_nonneg fun y _ => mul_nonneg (hM.1 s a y) (h01 y).1).trans
          (le_sup' (fun a => ∑ y, M.prob s a y * maxReach M G y) (mem_univ a))
      | succ k =>
        simp only [valueIteration, Function.iterate_succ_apply']
        rw [bellman_stopped, ite_eq_right hs]
        exact sup'_le _ _ fun a _ => (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (le_maxReach hM k y) (hM.1 s a y)).trans
            (le_sup' (fun a => ∑ y, M.prob s a y * maxReach M G y) (mem_univ a))
    · refine sup'_le _ _ fun a _ => ?_
      have hlim : Tendsto (fun k => ∑ y, M.prob s a y *
          valueIteration (stopped M G) 1 k (fun x => if x ∈ G then 1 else 0) y) atTop
            (𝓝 (∑ y, M.prob s a y * maxReach M G y)) :=
        tendsto_finsetSum _ fun y _ => ((iterate_spec (good_bellman hM)).2.2.2 y).const_mul _
      refine le_of_tendsto' hlim fun k => ?_
      refine le_trans ?_ (le_maxReach hM (k + 1) s)
      simp only [valueIteration, Function.iterate_succ_apply']
      rw [bellman_stopped, ite_eq_right hs]
      exact le_sup' (fun a => ∑ y, M.prob s a y *
        (bellman (stopped M G) 1)^[k] (fun x => if x ∈ G then 1 else 0) y) (mem_univ a)

/-- **The largest probability of reaching the goal is the least nonnegative solution of the
inequalities of reaching.** For a stochastic model with finitely many states and actions, at least
one action, and a finite set $G$ of goal states, with $V^*$ the largest probability of reaching $G$,
every function $V \ge 0$ with $V \ge 1$ on $G$ and $\sum_{s'} P(s, a, s') V(s') \le V(s)$ for every
state $s \notin G$ and every action $a$ satisfies $V^* \le V$.

Source: in substance, Baier and Katoen (2008), Section 10.6, and Puterman (1994), Section 7.2. -/
theorem maxReach_le [Fintype A] [Nonempty A] (hM : M.Stochastic) {V : S → ℝ} (h0 : ∀ s, 0 ≤ V s)
    (hG : ∀ s ∈ G, 1 ≤ V s)
    (hV : ∀ s ∉ G, ∀ a, ∑ y, M.prob s a y * V y ≤ V s) (s : S) : maxReach M G s ≤ V s := by
  have key : ∀ k s, valueIteration (stopped M G) 1 k (fun x => if x ∈ G then 1 else 0) s ≤ V s := by
    intro k
    induction k with
    | zero =>
      intro s
      simp only [valueIteration, Function.iterate_zero, id]
      split_ifs with hs
      · exact hG s hs
      · exact h0 s
    | succ k ih =>
      intro s
      simp only [valueIteration, Function.iterate_succ_apply'] at ih ⊢
      rw [bellman_stopped]
      split_ifs with hs
      · exact ih s
      · exact sup'_le _ _ fun a _ => (sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (ih y) (hM.1 s a y)).trans (hV s hs a)
  exact ciSup_le fun k => key k s

/-- **No deterministic stationary policy reaches the goal with a larger probability.** For a
stochastic model with finitely many states and actions, at least one action, and a finite set $G$ of
goal states, with $V^*$ the largest probability of reaching $G$, every deterministic stationary
policy $\pi$ and every state $s$, the probability that $\pi$ reaches $G$ from $s$ is at most
$V^*(s)$.

Source: in substance, Baier and Katoen (2008), Section 10.6, and Puterman (1994), Section 7.2. -/
theorem reach_le_maxReach [Fintype A] [Nonempty A] (hM : M.Stochastic) (π : S → A) (s : S) :
    reach M G π s ≤ maxReach M G s := by
  have key : ∀ k, (policyBellman (stopped M G) 1 π)^[k] (fun x => if x ∈ G then 1 else 0) ≤
      valueIteration (stopped M G) 1 k (fun x => if x ∈ G then 1 else 0) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      simp only [valueIteration, Function.iterate_succ_apply'] at ih ⊢
      exact (policyBellman_mono (stopped_stochastic hM) zero_le_one π ih).trans
        (policyBellman_le_bellman π _)
  exact ciSup_le fun k => (key k s).trans (le_maxReach hM k s)

/-- **In the process stopped at the goal, no history-dependent randomized policy is at the goal
after $N$ transitions with a larger probability.** For a stochastic model with finitely many states
and actions, at least one action, and a finite set $G$ of goal states, with $V^*$ the largest
probability of reaching $G$, every history-dependent randomized policy $\pi$ with nonempty sets of
available actions, every state $s$ and every $N$, the probability under $\pi$ from $s$, in the
process stopped at the goal, that the state after $N$ transitions lies in $G$ is at most $V^*(s)$.

Source: in substance, Baier and Katoen (2008), Section 10.6, and Puterman (1994), Section 7.2. -/
theorem sum_law_le_maxReach [Fintype A] [Nonempty A] (hM : M.Stochastic) {available : S → Set A}
    (π : HistoryPolicy available) (s : S) (N : ℕ) :
    ∑ h : History S A N, (HistoryPolicy.law (stopped M G) (stopped_stochastic hM) π s N h).toReal *
      (if History.last N h ∈ G then 1 else 0) ≤ maxReach M G s := by
  have h := HistoryPolicy.sum_range_discountedReward_add_le_valueIteration (stopped M G)
    (stopped_stochastic hM) π s zero_le_one N (fun x => if x ∈ G then 1 else 0)
  have hzero : ∀ t, HistoryPolicy.expectedReward (stopped M G) (stopped_stochastic hM) π s t = 0 :=
    fun t => by simp [HistoryPolicy.expectedReward, stopped]
  simp only [hzero, mul_zero, sum_const_zero, zero_add, one_pow, one_mul] at h
  exact h.trans (le_maxReach hM N s)

-- The layers of the states that reach the goal: layer `0` is the goal, and layer `k + 1` adds the
-- states of positive largest probability with an action that attains the largest probability and
-- moves to layer `k` with positive probability.
private def layer [Fintype A] [Nonempty A] (M : MDP S A ℝ) (G : Finset S) : ℕ → Set S
  | 0 => G
  | k + 1 => layer M G k ∪ {s | 0 < maxReach M G s ∧ ∃ a,
      ∑ y, M.prob s a y * maxReach M G y = maxReach M G s ∧ ∃ y ∈ layer M G k, 0 < M.prob s a y}

-- The layers increase.
private theorem layer_mono [Fintype A] [Nonempty A] {k k' : ℕ} (h : k ≤ k') :
    layer M G k ⊆ layer M G k' :=
  monotone_nat_of_le_succ (fun _ => Set.subset_union_left) h

-- Every state of positive largest probability lies in some layer.
private theorem exists_layer [Fintype A] [Nonempty A] (hM : M.Stochastic) (s : S)
    (hs : 0 < maxReach M G s) : ∃ k, s ∈ layer M G k := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨h01, hGone, hfix⟩ := maxReach_spec (M := M) (G := G) hM
  set V := maxReach M G with hVdef
  set U : Finset S := univ.filter fun z => ∀ k, z ∉ layer M G k with hU
  have hsU : s ∈ U := by simp [hU, hne]
  obtain ⟨z₀, hz₀U, hmax⟩ := U.exists_max_image V ⟨s, hsU⟩
  set m := V z₀ with hm
  have hmpos : 0 < m := lt_of_lt_of_le hs (hmax s hsU)
  have hUG : ∀ z ∈ U, z ∉ G := fun z hz hzG => (mem_filter.1 hz).2 0 hzG
  -- under an action that attains the largest probability at a state of `U` of value `m`, every
  -- next state lies in `U` and has value `m`
  have hstay : ∀ z ∈ U, V z = m → ∀ a, ∑ y, M.prob z a y * V y = m →
      ∀ y, 0 < M.prob z a y → y ∈ U ∧ V y = m := by
    intro z hz hzm a ha
    have hinU : ∀ y, 0 < M.prob z a y → y ∈ U := fun y hy => mem_filter.2 ⟨mem_univ y,
      fun k hyk => (mem_filter.1 hz).2 (k + 1) (Or.inr ⟨by rw [← hVdef, hzm]; exact hmpos, a,
        by rw [← hVdef, ha, hzm], y, hyk, hy⟩)⟩
    have hterm : ∀ y ∈ univ, 0 ≤ M.prob z a y * (m - V y) := by
      intro y _
      rcases (hM.1 z a y).lt_or_eq with hy | hy
      · exact mul_nonneg hy.le (sub_nonneg.2 (hmax y (hinU y hy)))
      · rw [← hy, zero_mul]
    have hsum : ∑ y, M.prob z a y * (m - V y) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hM.2 z a, one_mul, ha, sub_self]
    intro y hy
    refine ⟨hinU y hy, ?_⟩
    have := (sum_eq_zero_iff_of_nonneg hterm).1 hsum y (mem_univ y)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hy.ne'
    · linarith
  -- a gap below `m` for the actions that do not attain the largest probability
  obtain ⟨ε, hε0, hεm, hgap⟩ : ∃ ε, 0 < ε ∧ ε ≤ m ∧ ∀ z ∈ U, V z = m → ∀ a,
      ∑ y, M.prob z a y * V y < m → ∑ y, M.prob z a y * V y ≤ m - ε := by
    set T : Finset (S × A) := (univ ×ˢ univ).filter fun p =>
      p.1 ∈ U ∧ V p.1 = m ∧ ∑ y, M.prob p.1 p.2 y * V y < m with hT
    by_cases hTn : T.Nonempty
    · obtain ⟨p₀, hp₀, hp₀max⟩ := T.exists_max_image (fun p => ∑ y, M.prob p.1 p.2 y * V y) hTn
      have hp₀lt : ∑ y, M.prob p₀.1 p₀.2 y * V y < m := by
        simp only [hT, mem_filter] at hp₀; exact hp₀.2.2.2
      refine ⟨min m (m - ∑ y, M.prob p₀.1 p₀.2 y * V y), lt_min hmpos (by linarith),
        min_le_left _ _, fun z hz hzm a ha => ?_⟩
      have := hp₀max (z, a) (by simp [hT, hz, hzm, ha])
      have := min_le_right m (m - ∑ y, M.prob p₀.1 p₀.2 y * V y)
      simp only at *
      linarith
    · refine ⟨m, hmpos, le_rfl, fun z hz hzm a ha => absurd ⟨(z, a), ?_⟩ hTn⟩
      simp [hT, hz, hzm, ha]
  -- value iteration stays `ε` below `m` on the states of `U` of value `m`
  have key : ∀ k, ∀ z ∈ U, V z = m →
      valueIteration (stopped M G) 1 k (fun x => if x ∈ G then 1 else 0) z ≤ m - ε := by
    intro k
    induction k with
    | zero =>
      intro z hz _
      simp only [valueIteration, Function.iterate_zero, id, hUG z hz, ↓reduceIte]
      linarith
    | succ k ih =>
      intro z hz hzm
      simp only [valueIteration, Function.iterate_succ_apply'] at ih ⊢
      rw [bellman_stopped, ite_eq_right (hUG z hz)]
      refine sup'_le _ _ fun a _ => ?_
      have hle : ∑ y, M.prob z a y * V y ≤ m := by
        rw [← hzm, hfix z (hUG z hz)]
        exact le_sup' (fun a => ∑ y, M.prob z a y * V y) (mem_univ a)
      rcases hle.lt_or_eq with hlt | heq
      · refine le_trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hM.1 z a y))
          (hgap z hz hzm a hlt)
        exact le_maxReach hM k y
      · calc ∑ y, M.prob z a y *
              (bellman (stopped M G) 1)^[k] (fun x => if x ∈ G then 1 else 0) y
            ≤ ∑ y, M.prob z a y * (m - ε) := sum_le_sum fun y _ => by
              rcases (hM.1 z a y).lt_or_eq with hy | hy
              · obtain ⟨hyU, hym⟩ := hstay z hz hzm a heq y hy
                exact mul_le_mul_of_nonneg_left (ih y hyU hym) hy.le
              · rw [← hy, zero_mul, zero_mul]
          _ = m - ε := by rw [← sum_mul, hM.2 z a, one_mul]
  have : V z₀ ≤ m - ε := ciSup_le fun k => key k z₀ hz₀U rfl
  linarith

-- At every state outside the goal some action attains the largest probability and, if the state
-- enters the layers at layer `k + 1`, moves to layer `k` with positive probability.
private theorem exists_action [Fintype A] [Nonempty A] (hM : M.Stochastic) (s : S) (hs : s ∉ G) :
    ∃ a, ∑ y, M.prob s a y * maxReach M G y = maxReach M G s ∧
      ∀ k, s ∈ layer M G (k + 1) → s ∉ layer M G k → ∃ y ∈ layer M G k, 0 < M.prob s a y := by
  by_cases h : ∃ k, s ∈ layer M G (k + 1) ∧ s ∉ layer M G k
  · obtain ⟨k, hk1, hk0⟩ := h
    have hk1' := hk1
    rcases hk1 with hk | ⟨_, a, ha, y, hy, hP⟩
    · exact absurd hk hk0
    refine ⟨a, ha, fun k' hk'1 hk'0 => ?_⟩
    have hkk : k' = k := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact hk0 (layer_mono (show k' + 1 ≤ k by omega) hk'1)
      · exact hk'0 (layer_mono (show k + 1 ≤ k' by omega) hk1')
    subst hkk
    exact ⟨y, hy, hP⟩
  · push Not at h
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := A))
      (fun a => ∑ y, M.prob s a y * maxReach M G y)
    refine ⟨a, ?_, fun k hk1 hk0 => absurd (h k hk1) hk0⟩
    rw [((maxReach_spec hM).2.2 s hs), ha]

/-- **One deterministic stationary policy reaches the goal with the largest probability from every
state.** For a stochastic model with finitely many states and actions, at least one action, and a
finite set $G$ of goal states, with $V^*$ the largest probability of reaching $G$, there is a
deterministic stationary policy $\pi$ whose probability of reaching $G$ is $V^*(s)$ from every state
$s$.

Source: in substance, Baier and Katoen (2008), Section 10.6, and Puterman (1994), Section 7.2. -/
theorem exists_reach_eq_maxReach [Fintype A] [Nonempty A] (hM : M.Stochastic) :
    ∃ π : S → A, ∀ s, reach M G π s = maxReach M G s := by
  classical
  choose! π hπ using fun s (hs : s ∉ G) => exists_action (M := M) hM s hs
  refine ⟨π, fun s => ?_⟩
  obtain ⟨-, hGone, -⟩ := maxReach_spec (M := M) (G := G) hM
  have hpi := iterate_spec (good_policy (M := M) (G := G) hM π)
  set V := maxReach M G with hV
  set R := reach M G π with hR
  have hR0 : ∀ z, 0 ≤ R z := fun z => (hpi.1 0 z).1.trans (le_ciSup (hpi.2.2.1 z) 0)
  have hRG : ∀ z ∈ G, R z = 1 := fun z hz => by simp only [hR, reach, hpi.2.1 _ z hz, ciSup_const]
  have hRle : ∀ z, R z ≤ V z := fun z => reach_le_maxReach hM π z
  -- the probability of reaching the goal is a fixed point of the policy's equation
  have hRfix : ∀ z ∉ G, R z = ∑ y, M.prob z (π z) y * R y := by
    intro z hz
    refine tendsto_nhds_unique ((hpi.2.2.2 z).comp (tendsto_add_atTop_nat 1)) ?_
    simp only [Function.comp_def, Function.iterate_succ_apply', policyBellman, qValue_stopped, hz,
      ↓reduceIte]
    exact tendsto_finsetSum _ fun y _ => (hpi.2.2.2 y).const_mul _
  set D : S → ℝ := fun z => V z - R z with hD
  have hD0 : ∀ z, 0 ≤ D z := fun z => sub_nonneg.2 (hRle z)
  have hDfix : ∀ z ∉ G, D z = ∑ y, M.prob z (π z) y * D y := by
    intro z hz
    simp only [hD, mul_sub, sum_sub_distrib, (hπ z hz).1, ← hRfix z hz]
  obtain ⟨z₀, -, hz₀⟩ := univ.exists_max_image D ⟨s, mem_univ s⟩
  by_contra hne
  have hmpos : 0 < D z₀ := lt_of_lt_of_le (lt_of_le_of_ne (hD0 s) (by
    intro h; exact hne (by simp only [hD] at h; linarith))) (hz₀ s (mem_univ s))
  -- on every layer the difference is below its largest value
  have hlayer : ∀ k, ∀ z ∈ layer M G k, D z < D z₀ := by
    intro k
    induction k with
    | zero =>
      intro z hz
      have : D z = 0 := by simp only [hD, hGone z hz, hRG z hz, sub_self]
      rw [this]; exact hmpos
    | succ k ih =>
      intro z hz
      by_cases hzk : z ∈ layer M G k
      · exact ih z hzk
      have hzG : z ∉ G := fun h => hzk (layer_mono (Nat.zero_le k) h)
      obtain ⟨y, hy, hP⟩ := (hπ z hzG).2 k hz hzk
      have hDy := ih y hy
      have hle : M.prob z (π z) y * (D z₀ - D y) ≤ ∑ w, M.prob z (π z) w * (D z₀ - D w) :=
        single_le_sum (f := fun w => M.prob z (π z) w * (D z₀ - D w))
          (fun w _ => mul_nonneg (hM.1 z (π z) w) (sub_nonneg.2 (hz₀ w (mem_univ w))))
          (mem_univ y)
      have hsum : ∑ w, M.prob z (π z) w * (D z₀ - D w) = D z₀ - D z := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hM.2 z (π z), one_mul, ← hDfix z hzG]
      have : 0 < M.prob z (π z) y * (D z₀ - D y) := mul_pos hP (by linarith)
      linarith
  have hVpos : 0 < V z₀ := lt_of_lt_of_le hmpos (by simp only [hD]; linarith [hR0 z₀])
  obtain ⟨k, hk⟩ := exists_layer hM z₀ hVpos
  exact lt_irrefl _ (hlayer k z₀ hk)

end Cslib.Algorithms.Lean.MarkovDecision.MaximalReach
