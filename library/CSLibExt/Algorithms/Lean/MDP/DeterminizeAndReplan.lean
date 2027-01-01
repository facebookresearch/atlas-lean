/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.FiniteHorizonTerminal
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Determinize and replan in finite stochastic processes: goal after d steps with probability ≥ p^d

In a Markov decision process with finitely many states, stochastic transition probabilities
$p(s, a, s')$ and an absorbing set $G$ of goal states, determinize and replan works as follows: the
planner computes, from the current state, a shortest path to the goal set in the all-outcomes
determinization, takes its first action, and replans after every step from the state actually
reached. The all-outcomes determinization turns every outcome $s'$ of positive probability of every
action $a$ at $s$ into a deterministic move $s \to s'$. Time is discrete: a step is one action. From
a state at distance at most $d$ from $G$ in the determinization, the planner is in $G$ after $d$
steps with probability at least $p^d$, for every $p \ge 0$ at most every positive transition
probability of the actions it takes; when the determinization reaches $G$ within some number $D$ of
steps from every state, the probability of being in $G$ after $k$ steps tends to $1$. On a road with
flat tires with $n \ge 1$ risky moves, $n + 1$ safe ones and the probability $0 < q < 1$ of a flat
tire at each risky move, every replanning policy is in the goal after $k \ge n$ steps from the fork
with probability exactly $(1 - q)^n$, while the policy that takes the safe road is there after
$k \ge n + 1$ steps with probability $1$: $(9/10)^{10} < 0.35$ for $n = 10$ and $q = 1/10$.

**Setting.** For stochastic transitions, the probability of being in $G$ after $k$ steps of a
stationary policy is its $k$-step value with no reward, discount $1$ and terminal value $1$ on $G$
and $0$ elsewhere.

* `detReach`, `IsReplanningPolicy`: the states from which the determinization reaches $G$ within $k$
  steps, and the policies of a planner that takes the first action of a shortest path to $G$ in the
  determinization at every step, with a choice among shortest paths that depends only on the
  current state.
* `le_goalProb_of_mem_detReach`: for every finite Markov decision process with stochastic
  transitions and an absorbing goal set $G$, and every replanning policy, the probability of being
  in $G$ after $k$ steps is at least $p^k$ from every state from which the determinization reaches
  $G$ within $k$ steps, for every $p \ge 0$ at most every positive transition probability of the
  actions of the policy.
* `goalProb_tendsto_one`: if moreover the determinization reaches $G$ within $D$ steps from every
  state, the probability of being in $G$ after $nD$ steps is at least $1 - (1 - p^D)^n$, and the
  probability of being in $G$ after $k$ steps tends to $1$.
* `TireState`, `riskyNext`, `safeNext`, `tireChain`: a road with flat tires, with a fork, a risky
  road of $n$ moves, a safe road of $n + 1$ moves, a goal and a dead end.
* `tireChain_replanning`: for $n \ge 1$ and $0 < q < 1$, every replanning policy on the road with
  flat tires is in the goal after $k \ge n$ steps with probability exactly $(1 - q)^n$ from the
  fork, while the policy that takes the safe road is in the goal after $k \ge n + 1$ steps with
  probability $1$.

**Reading.** The determinization forgets the probabilities: on the road with flat tires it reaches
the goal from the fork within $n$ steps but not within $n - 1$, and every replanning policy is in
the goal after $k \ge n$ steps with probability $(1 - q)^n$, which falls geometrically with $n$,
while the safe road, one step longer, is there with probability $1$. Planners that keep a plan until
an unexpected outcome, other determinizations and costs other than the number of steps are outside
the statements.

## References

* S. Yoon, A. Fern and R. Givan, *FF-Replan: a baseline for probabilistic planning*, Proceedings of
  the 17th International Conference on Automated Planning and Scheduling (ICAPS), 2007.
* I. Little and S. Thiébaux, *Probabilistic planning vs. replanning*, ICAPS Workshop on the
  International Planning Competition: Past, Present and Future, 2007.
-/

@[expose] public section

open Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision.DeterminizeAndReplan

open Cslib.Algorithms.Lean.MarkovDecision.FiniteHorizon

variable {S A : Type*}

/-- **The states from which the determinization reaches the goal set within $k$ steps.** For a
Markov decision process $M$ with real transition weights $p(s, a, s')$, probabilities when $M$ is
stochastic, a set $G$ of goal states and a natural number $k$, the states $s$ with a sequence
$s = s_0, s_1, \dots, s_m$, $m \le k$, ending in $G$, such that each step has
$p(s_i, a, s_{i+1}) > 0$ for some action $a$. These are the states at distance at most $k$ from $G$
in the all-outcomes determinization, which turns every outcome of positive weight of every action
into a deterministic move.

Source: introduced here, for the all-outcomes determinization of S. Yoon, A. Fern and R. Givan,
*FF-Replan: a baseline for probabilistic planning*, Proceedings of the 17th International Conference
on Automated Planning and Scheduling (ICAPS), 2007. -/
def detReach (M : MDP S A ℝ) (G : Set S) : ℕ → Set S
  | 0 => G
  | k + 1 => G ∪ {s | ∃ a s', 0 < M.prob s a s' ∧ s' ∈ detReach M G k}

/-- **Determinize and replan: at every state outside the goal set from which the determinization
reaches it, the action of the policy is the first action of a shortest path.** For a Markov decision
process $M$ with real transition weights $p(s, a, s')$, probabilities when $M$ is stochastic, and a
set $G$ of goal states, a stationary deterministic policy $\pi$ is a replanning policy when, for
every natural number $k$, at every state $s$ outside $G$ from which the determinization reaches $G$
within $k + 1$ steps, the action $\pi(s)$ has an outcome $s'$ with $p(s, \pi(s), s') > 0$ from which
the determinization reaches $G$ within $k$ steps. These are the policies of a planner that, at every
step, computes a shortest path from the current state to $G$ in the all-outcomes determinization,
takes its first action, and replans after the step from the state actually reached. Shortest paths
may be chosen in any way that depends only on the current state, and states from which the
determinization does not reach $G$ may get any action.

Source: introduced here, for the method of S. Yoon, A. Fern and R. Givan, *FF-Replan: a baseline for
probabilistic planning*, Proceedings of the 17th International Conference on Automated Planning and
Scheduling (ICAPS), 2007, which replans when the outcome reached is not the one planned. -/
def IsReplanningPolicy (M : MDP S A ℝ) (G : Set S) (π : S → A) : Prop :=
  ∀ k s, s ∈ detReach M G (k + 1) → s ∉ G → ∃ s' ∈ detReach M G k, 0 < M.prob s (π s) s'

section Value

variable [Fintype S] (M : MDP S A ℝ) (π : S → A)

-- The value after `j` steps of `π` from terminal values `h`, with no reward and no discount.
private noncomputable abbrev U (h : S → ℝ) (j : ℕ) : S → ℝ :=
  finiteHorizonPolicyValueTerminal ⟨fun _ _ => 0, M.prob⟩ 1 h (fun _ => π) j

-- One more step averages over the next state.
private theorem U_succ (h : S → ℝ) (j : ℕ) (s : S) :
    U M π h (j + 1) s = ∑ s', M.prob s (π s) s' * U M π h j s' := by
  simp [U, finiteHorizonPolicyValueTerminal_succ, qValue]

-- The values are monotone in the terminal values.
private theorem U_mono (hM : M.Stochastic) {f g : S → ℝ} (hfg : ∀ s, f s ≤ g s) :
    ∀ j s, U M π f j s ≤ U M π g j s := by
  intro j
  induction j with
  | zero => exact hfg
  | succ j ih =>
    intro s
    rw [U_succ, U_succ]
    exact Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (ih s') (hM.1 _ _ _)

-- The values are affine in the terminal values.
private theorem U_affine (hM : M.Stochastic) (f : S → ℝ) (a b : ℝ) :
    ∀ j s, U M π (fun s => a * f s + b) j s = a * U M π f j s + b := by
  intro j
  induction j with
  | zero => intro s; rfl
  | succ j ih =>
    intro s
    rw [U_succ, U_succ]
    simp only [ih]
    have h1 := hM.2 s (π s)
    calc ∑ s', M.prob s (π s) s' * (a * U M π f j s' + b)
        = a * ∑ s', M.prob s (π s) s' * U M π f j s' + b * ∑ s', M.prob s (π s) s' := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s' _ => by ring
      _ = _ := by rw [h1, mul_one]

-- Running `j` steps after `k` steps is running `j + k` steps.
private theorem U_add (h : S → ℝ) (k : ℕ) :
    ∀ j s, U M π h (j + k) s = U M π (U M π h k) j s := by
  intro j
  induction j with
  | zero => intro s; rw [Nat.zero_add]; rfl
  | succ j ih =>
    intro s
    rw [show j + 1 + k = (j + k) + 1 by omega, U_succ, U_succ]
    simp only [ih]


-- Values from terminal values in `[0, 1]` stay in `[0, 1]`.
private theorem U_mem_Icc (hM : M.Stochastic) {h : S → ℝ} (h0 : ∀ s, 0 ≤ h s)
    (h1 : ∀ s, h s ≤ 1) (j : ℕ) (s : S) : 0 ≤ U M π h j s ∧ U M π h j s ≤ 1 := by
  have hz := U_affine M π hM h 0 0 j s
  have ho := U_affine M π hM h 0 1 j s
  simp only [zero_mul, zero_add, add_zero] at hz ho
  constructor
  · calc (0 : ℝ) = U M π (fun _ => 0) j s := hz.symm
      _ ≤ U M π h j s := U_mono M π hM h0 j s
  · calc U M π h j s ≤ U M π (fun _ => 1) j s := U_mono M π hM h1 j s
      _ = 1 := ho

-- From a goal state, the goal indicator keeps value `1` when the goal set is absorbing.
private theorem U_goal (hM : M.Stochastic) (G : Set S)
    (hG : ∀ s ∈ G, ∀ a s', s' ∉ G → M.prob s a s' = 0) :
    ∀ j, ∀ s ∈ G, U M π (G.indicator fun _ => 1) j s = 1 := by
  intro j
  induction j with
  | zero => intro s hs; exact Set.indicator_of_mem hs _
  | succ j ih =>
    intro s hs
    rw [U_succ]
    calc ∑ s', M.prob s (π s) s' * U M π (G.indicator fun _ => 1) j s'
        = ∑ s', M.prob s (π s) s' := by
          refine Finset.sum_congr rfl fun s' _ => ?_
          by_cases hs' : s' ∈ G
          · rw [ih s' hs', mul_one]
          · rw [hG s hs (π s) s' hs', zero_mul]
      _ = 1 := hM.2 s (π s)

-- A lower bound on the positive transition probabilities of `π` is at most `1`.
private theorem le_one_of_le_prob (hM : M.Stochastic) {p : ℝ}
    (hp : ∀ s s', 0 < M.prob s (π s) s' → p ≤ M.prob s (π s) s') (s : S) : p ≤ 1 := by
  obtain ⟨s', -, hs'⟩ : ∃ s' ∈ Finset.univ, 0 < M.prob s (π s) s' := by
    by_contra hcon
    push Not at hcon
    have : ∑ s', M.prob s (π s) s' ≤ 0 := Finset.sum_nonpos fun s' _ => hcon s' (Finset.mem_univ _)
    rw [hM.2] at this
    norm_num at this
  calc p ≤ M.prob s (π s) s' := hp s s' hs'
    _ ≤ ∑ t, M.prob s (π s) t :=
      Finset.single_le_sum (f := fun t => M.prob s (π s) t) (fun t _ => hM.1 _ _ _)
        (Finset.mem_univ s')
    _ = 1 := hM.2 s (π s)

/-- **In a finite Markov decision process with stochastic transitions and an absorbing goal set,
determinize and replan is in the goal set after $k$ steps with probability at least $p^k$ from every
state at determinization distance at most $k$, for every $p \ge 0$ at most every positive transition
probability of its actions.** Let $M$ be a Markov decision process with finitely many states and
stochastic transition probabilities $p(s, a, s')$, and $G$ a set of goal states that no action
leaves. Let $\pi$ be a replanning policy, the policy of a planner that takes at every step the first
action of a shortest path to $G$ in the all-outcomes determinization. Let $p \ge 0$ be at most every
positive $p(s, \pi(s), s')$. Then from every state from which the determinization reaches $G$ within
$k$ steps, the probability of being in $G$ after $k$ steps of $\pi$ is at least $p^k$.

Source: derived here, for the method of S. Yoon, A. Fern and R. Givan, *FF-Replan: a baseline for
probabilistic planning*, Proceedings of the 17th International Conference on Automated Planning and
Scheduling (ICAPS), 2007. -/
theorem le_goalProb_of_mem_detReach (M : MDP S A ℝ) (hM : M.Stochastic) (G : Set S)
    (hG : ∀ s ∈ G, ∀ a s', s' ∉ G → M.prob s a s' = 0) (π : S → A)
    (hπ : IsReplanningPolicy M G π) (p : ℝ) (hp0 : 0 ≤ p)
    (hp : ∀ s s', 0 < M.prob s (π s) s' → p ≤ M.prob s (π s) s') (k : ℕ) (s : S)
    (hs : s ∈ detReach M G k) :
    p ^ k ≤ finiteHorizonPolicyValueTerminal ⟨fun _ _ => 0, M.prob⟩ 1
      (G.indicator fun _ => 1) (fun _ => π) k s := by
  have hind0 : ∀ s, 0 ≤ G.indicator (fun _ => (1 : ℝ)) s := fun s => by
    by_cases h : s ∈ G
    · rw [Set.indicator_of_mem h]; exact zero_le_one
    · rw [Set.indicator_of_notMem h]
  have hind1 : ∀ s, G.indicator (fun _ => (1 : ℝ)) s ≤ 1 := fun s => by
    by_cases h : s ∈ G
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]; exact zero_le_one
  change p ^ k ≤ U M π (G.indicator fun _ => 1) k s
  induction k generalizing s with
  | zero =>
    rw [pow_zero]
    exact le_of_eq (U_goal M π hM G hG 0 s hs).symm
  | succ k ih =>
    by_cases hsG : s ∈ G
    · rw [U_goal M π hM G hG (k + 1) s hsG]
      exact pow_le_one₀ hp0 (le_one_of_le_prob M π hM hp s)
    · obtain ⟨s', hs', hpos⟩ := hπ k s hs hsG
      rw [U_succ]
      calc p ^ (k + 1) = p * p ^ k := by ring
        _ ≤ M.prob s (π s) s' * U M π (G.indicator fun _ => 1) k s' :=
          mul_le_mul (hp s s' hpos) (ih s' hs') (pow_nonneg hp0 k) hpos.le
        _ ≤ ∑ t, M.prob s (π s) t * U M π (G.indicator fun _ => 1) k t :=
          Finset.single_le_sum (f := fun t => M.prob s (π s) t * U M π _ k t)
            (fun t _ => mul_nonneg (hM.1 _ _ _) (U_mem_Icc M π hM hind0 hind1 k t).1)
            (Finset.mem_univ s')


omit [Fintype S] in
-- The goal indicator takes values in `[0, 1]`.
private theorem indicator_mem_Icc (G : Set S) (s : S) :
    0 ≤ G.indicator (fun _ => (1 : ℝ)) s ∧ G.indicator (fun _ => (1 : ℝ)) s ≤ 1 := by
  by_cases h : s ∈ G
  · rw [Set.indicator_of_mem h]; exact ⟨zero_le_one, le_rfl⟩
  · rw [Set.indicator_of_notMem h]; exact ⟨le_rfl, zero_le_one⟩

-- The probability of being in the goal set does not decrease with the horizon.
private theorem U_goal_mono (hM : M.Stochastic) (G : Set S)
    (hG : ∀ s ∈ G, ∀ a s', s' ∉ G → M.prob s a s' = 0) (k : ℕ) (s : S) :
    U M π (G.indicator fun _ => 1) k s ≤ U M π (G.indicator fun _ => 1) (k + 1) s := by
  rw [U_add M π _ 1 k s]
  refine U_mono M π hM (fun t => ?_) k s
  by_cases ht : t ∈ G
  · rw [Set.indicator_of_mem ht, U_goal M π hM G hG 1 t ht]
  · rw [Set.indicator_of_notMem ht]
    exact (U_mem_Icc M π hM (fun t => (indicator_mem_Icc G t).1)
      (fun t => (indicator_mem_Icc G t).2) 1 t).1

omit [Fintype S] in
-- Some positive number bounds the positive transition probabilities of `π` from below.
private theorem exists_pos_le_prob [Finite S] :
    ∃ p : ℝ, 0 < p ∧ ∀ s s', 0 < M.prob s (π s) s' → p ≤ M.prob s (π s) s' := by
  let _ : Fintype S := Fintype.ofFinite S
  by_cases hT : (Finset.univ.filter fun x : S × S => 0 < M.prob x.1 (π x.1) x.2).Nonempty
  · obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image _ (fun x : S × S => M.prob x.1 (π x.1) x.2) hT
    refine ⟨M.prob y.1 (π y.1) y.2, (Finset.mem_filter.1 hy).2, fun s s' hss' => ?_⟩
    exact hmin (s, s') (Finset.mem_filter.2 ⟨Finset.mem_univ _, hss'⟩)
  · refine ⟨1, one_pos, fun s s' hss' => absurd ⟨(s, s'), ?_⟩ hT⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hss'⟩

/-- **In a finite Markov decision process with stochastic transitions and an absorbing goal set that
the determinization reaches within $D$ steps from every state, the probability that determinize and
replan is in the goal set after $nD$ steps is at least $1 - (1 - p^D)^n$, and after $k$ steps it
tends to $1$.** Let $M$ be a Markov decision process with finitely many states and stochastic
transition probabilities $p(s, a, s')$, and $G$ a set of goal states that no action leaves, such
that the determinization reaches $G$ within $D$ steps from every state. Let $\pi$ be a replanning
policy, the policy of a planner that takes at every step the first action of a shortest path to $G$
in the all-outcomes determinization. Then:

1. for every $p \ge 0$ at most every positive $p(s, \pi(s), s')$ and every $n$, the probability of
   being in $G$ after $nD$ steps of $\pi$ is at least $1 - (1 - p^D)^n$ from every state;
2. from every state, the probability of being in $G$ after $k$ steps of $\pi$ tends to $1$ as $k$
   tends to infinity.

Source: derived here, for the method of S. Yoon, A. Fern and R. Givan, *FF-Replan: a baseline for
probabilistic planning*, Proceedings of the 17th International Conference on Automated Planning and
Scheduling (ICAPS), 2007. -/
theorem goalProb_tendsto_one (M : MDP S A ℝ) (hM : M.Stochastic) (G : Set S)
    (hG : ∀ s ∈ G, ∀ a s', s' ∉ G → M.prob s a s' = 0) (π : S → A)
    (hπ : IsReplanningPolicy M G π) (D : ℕ) (hD : ∀ s, s ∈ detReach M G D) :
    (∀ p : ℝ, 0 ≤ p → (∀ s s', 0 < M.prob s (π s) s' → p ≤ M.prob s (π s) s') →
      ∀ n s, 1 - (1 - p ^ D) ^ n ≤ finiteHorizonPolicyValueTerminal ⟨fun _ _ => 0, M.prob⟩ 1
        (G.indicator fun _ => 1) (fun _ => π) (n * D) s) ∧
    ∀ s, Tendsto (fun k => finiteHorizonPolicyValueTerminal ⟨fun _ _ => 0, M.prob⟩ 1
      (G.indicator fun _ => 1) (fun _ => π) k s) atTop (𝓝 1) := by
  set g : S → ℝ := G.indicator fun _ => 1 with hg
  have hg0 : ∀ s, 0 ≤ g s := fun s => (indicator_mem_Icc G s).1
  have hg1 : ∀ s, g s ≤ 1 := fun s => (indicator_mem_Icc G s).2
  -- the bound at multiples of `D`
  have hbound : ∀ p : ℝ, 0 ≤ p → (∀ s s', 0 < M.prob s (π s) s' → p ≤ M.prob s (π s) s') →
      ∀ n s, 1 - (1 - p ^ D) ^ n ≤ U M π g (n * D) s := by
    intro p hp0 hp n
    induction n with
    | zero =>
      intro s
      simp only [pow_zero, sub_self, zero_mul]
      exact hg0 s
    | succ n ih =>
      intro s
      have hpD : p ^ D ≤ U M π g D s :=
        le_goalProb_of_mem_detReach M hM G hG π hπ p hp0 hp D s (hD s)
      have hc : 0 ≤ (1 - p ^ D) ^ n :=
        pow_nonneg (by linarith [pow_le_one₀ (n := D) hp0 (le_one_of_le_prob M π hM hp s)]) n
      -- after `n * D` steps the failure is at most `c` off the goal and `0` on it
      have hfail : ∀ t, (1 - p ^ D) ^ n * g t + (1 - (1 - p ^ D) ^ n) ≤ U M π g (n * D) t := by
        intro t
        by_cases ht : t ∈ G
        · rw [U_goal M π hM G hG _ t ht, hg, Set.indicator_of_mem ht]
          linarith
        · rw [hg, Set.indicator_of_notMem ht]
          linarith [ih t]
      have hmono := U_mono M π hM hfail D s
      rw [U_affine M π hM g _ _ D s] at hmono
      rw [show (n + 1) * D = D + n * D by ring, U_add M π g (n * D) D s, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hpD hc]
  refine ⟨hbound, fun s => ?_⟩
  change Tendsto (fun k => U M π g k s) atTop (𝓝 1)
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · have hsG : s ∈ G := by
      have := hD s
      rw [hD0] at this
      exact this
    have hconst : (fun k => U M π g k s) = fun _ => 1 := funext fun k => U_goal M π hM G hG k s hsG
    rw [hconst]
    exact tendsto_const_nhds
  · obtain ⟨p, hp, hpb⟩ := exists_pos_le_prob M π
    have hp1 : p ≤ 1 := le_one_of_le_prob M π hM hpb s
    have hpD : 0 < p ^ D := pow_pos hp D
    have hpD1 : p ^ D ≤ 1 := pow_le_one₀ hp.le hp1
    have hmon : Monotone fun k => U M π g k s :=
      monotone_nat_of_le_succ fun k => U_goal_mono M π hM G hG k s
    have hlow : ∀ k, 1 - (1 - p ^ D) ^ (k / D) ≤ U M π g k s := fun k =>
      (hbound p hp.le hpb (k / D) s).trans (hmon (Nat.div_mul_le_self k D))
    have hup : ∀ k, U M π g k s ≤ 1 := fun k => (U_mem_Icc M π hM hg0 hg1 k s).2
    have hlim : Tendsto (fun k => 1 - (1 - p ^ D) ^ (k / D)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ => (1 - p ^ D) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
      have h2 : Tendsto (fun k : ℕ => k / D) atTop atTop := Nat.tendsto_div_const_atTop hDpos.ne'
      have h3 := (h1.comp h2).const_sub 1
      simp only [sub_zero] at h3
      exact h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlow hup

end Value

/-! ### A road with flat tires -/

/-- **The states of the road with flat tires.** For a natural number $n$, the positions
$0, \dots, n - 1$ of the risky road, where $0$ is the fork; the positions $1, \dots, n$ of the safe
road, indexed by $0, \dots, n - 1$; the goal, indexed by the value true; and the dead end, indexed
by the value false.

Source: introduced here as notation. -/
abbrev TireState (n : ℕ) := Fin n ⊕ Fin n ⊕ Bool

/-- **The next state on the risky road.** For a position $i < n$ of the risky road, the position
$i + 1$ if $i + 1 < n$, and the goal otherwise.

Source: introduced here as notation. -/
def riskyNext {n : ℕ} (idx : Fin n) : TireState n :=
  if h : idx.1 + 1 < n then Sum.inl ⟨idx.1 + 1, h⟩ else Sum.inr (Sum.inr true)

/-- **The next state on the safe road.** For a position $j + 1$, $j < n$, of the safe road, the
position $j + 2$ if $j + 1 < n$, and the goal otherwise.

Source: introduced here as notation. -/
def safeNext {n : ℕ} (j : Fin n) : TireState n :=
  if h : j.1 + 1 < n then Sum.inr (Sum.inl ⟨j.1 + 1, h⟩) else Sum.inr (Sum.inr true)

/-- **The road with flat tires: a risky road of $n$ moves, each to a dead end with weight $q$, and a
safe road of $n + 1$ moves.** For a natural number $n$ and a real number $q$, the Markov decision
process with no reward on the states of the road with flat tires and the actions false and true,
with transition weights that are probabilities for $0 \le q \le 1$. At the fork, the action false
enters the safe road at its position $1$ with weight $1$. On the risky road, with the action true at
the fork and every action elsewhere on it, the car moves to the next state of the risky road with
weight $1 - q$, and gets a flat tire and moves to the dead end with weight $q$. On the safe road the
car moves to the next state with weight $1$, and the goal and the dead end move to themselves with
weight $1$. The risky road reaches the goal in $n$ moves from the fork, the safe road in $n + 1$.

Source: introduced here, for the tireworld and the failure of determinize and replan described in I.
Little and S. Thiébaux, *Probabilistic planning vs. replanning*, ICAPS Workshop on the International
Planning Competition: Past, Present and Future, 2007. -/
noncomputable def tireChain (n : ℕ) (q : ℝ) : MDP (TireState n) Bool ℝ where
  reward _ _ := 0
  prob s a s' := match s with
    | Sum.inl idx =>
      if idx.1 = 0 ∧ a = false then
        (if s' = Sum.inr (Sum.inl ⟨0, Nat.zero_lt_of_lt idx.2⟩) then 1 else 0)
      else (if s' = riskyNext idx then 1 - q else 0) +
        (if s' = Sum.inr (Sum.inr false) then q else 0)
    | Sum.inr (Sum.inl j) => if s' = safeNext j then 1 else 0
    | Sum.inr (Sum.inr b) => if s' = Sum.inr (Sum.inr b) then 1 else 0

-- The transition probabilities of the tire chain, state by state.
private theorem tire_prob_inl (n : ℕ) (q : ℝ) (idx : Fin n) (a : Bool) (s' : TireState n) :
    (tireChain n q).prob (Sum.inl idx) a s' =
      if idx.1 = 0 ∧ a = false then
        (if s' = Sum.inr (Sum.inl ⟨0, Nat.zero_lt_of_lt idx.2⟩) then 1 else 0)
      else (if s' = riskyNext idx then 1 - q else 0) +
        (if s' = Sum.inr (Sum.inr false) then q else 0) := rfl

private theorem tire_prob_safe (n : ℕ) (q : ℝ) (j : Fin n) (a : Bool) (s' : TireState n) :
    (tireChain n q).prob (Sum.inr (Sum.inl j)) a s' = if s' = safeNext j then 1 else 0 := rfl

private theorem tire_prob_end (n : ℕ) (q : ℝ) (b a : Bool) (s' : TireState n) :
    (tireChain n q).prob (Sum.inr (Sum.inr b)) a s' =
      if s' = Sum.inr (Sum.inr b) then 1 else 0 := rfl

private theorem riskyNext_ne_dead {n : ℕ} (idx : Fin n) :
    riskyNext idx ≠ Sum.inr (Sum.inr false) := by
  unfold riskyNext
  split_ifs <;> simp

private theorem tireChain_stochastic (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (tireChain n q).Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · rcases s with idx | j | b
    · rw [tire_prob_inl]
      split_ifs <;> linarith
    · rw [tire_prob_safe]
      split_ifs <;> norm_num
    · rw [tire_prob_end]
      split_ifs <;> norm_num
  · rcases s with idx | j | b
    · simp only [tire_prob_inl]
      split_ifs with h
      · simp
      · rw [Finset.sum_add_distrib]
        simp
    · simp [tire_prob_safe]
    · simp [tire_prob_end]


-- The goal of the tire chain is reached within any number of steps.
private theorem goal_mem_detReach {S A : Type*} (M : MDP S A ℝ) (G : Set S) {s : S} (hs : s ∈ G) :
    ∀ k, s ∈ detReach M G k
  | 0 => hs
  | _ + 1 => Or.inl hs

-- The states of the tire chain from which the determinization reaches the goal in `k` steps.
private theorem tire_detReach (n : ℕ) (q : ℝ) (hq1 : q < 1) (k : ℕ) :
    (∀ idx : Fin n, Sum.inl idx ∈ detReach (tireChain n q) {Sum.inr (Sum.inr true)} k ↔
      n ≤ idx.1 + k) ∧
    (∀ j : Fin n, Sum.inr (Sum.inl j) ∈ detReach (tireChain n q) {Sum.inr (Sum.inr true)} k ↔
      n ≤ j.1 + k) ∧
    Sum.inr (Sum.inr false) ∉ detReach (tireChain n q) {Sum.inr (Sum.inr true)} k := by
  induction k with
  | zero =>
    refine ⟨fun idx => ?_, fun j => ?_, ?_⟩
    · simp only [detReach, Set.mem_singleton_iff, reduceCtorEq, false_iff, not_le, add_zero]
      exact idx.2
    · simp only [detReach, Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq, false_iff,
        not_le, add_zero]
      exact j.2
    · simp [detReach]
  | succ k ih =>
    obtain ⟨hri, hsj, hdead⟩ := ih
    have hgoal := goal_mem_detReach (tireChain n q) {Sum.inr (Sum.inr true)}
      (Set.mem_singleton (Sum.inr (Sum.inr true) : TireState n)) k
    -- membership of the next point of each road
    have hrn : ∀ idx : Fin n, riskyNext idx ∈ detReach (tireChain n q) {Sum.inr (Sum.inr true)} k ↔
        n ≤ idx.1 + 1 + k := by
      intro idx
      unfold riskyNext
      split_ifs with h
      · exact hri ⟨idx.1 + 1, h⟩
      · exact ⟨fun _ => by omega, fun _ => hgoal⟩
    have hsn : ∀ j : Fin n, safeNext j ∈ detReach (tireChain n q) {Sum.inr (Sum.inr true)} k ↔
        n ≤ j.1 + 1 + k := by
      intro j
      unfold safeNext
      split_ifs with h
      · exact hsj ⟨j.1 + 1, h⟩
      · exact ⟨fun _ => by omega, fun _ => hgoal⟩
    refine ⟨fun idx => ⟨fun hi => ?_, fun hi => ?_⟩, fun j => ⟨fun hj => ?_, fun hj => ?_⟩, ?_⟩
    · rcases hi with hi | ⟨a, s', hpos, hs'⟩
      · simp at hi
      · rw [tire_prob_inl] at hpos
        split_ifs at hpos with h0 h1 h2 h3 h4
        · subst h1
          have := (hsj _).1 hs'
          simp only at this
          omega
        · exact absurd hpos (lt_irrefl 0)
        · exact absurd (h2.symm.trans h3) (riskyNext_ne_dead idx)
        · subst h2
          have := (hrn idx).1 hs'
          omega
        · subst h4
          exact absurd hs' hdead
        · exact absurd hpos (by norm_num)
    · refine Or.inr ⟨true, riskyNext idx, ?_, (hrn idx).2 (by omega)⟩
      rw [tire_prob_inl, ite_eq_right (by simp), ite_eq_left rfl,
        ite_eq_right (riskyNext_ne_dead idx)]
      linarith
    · rcases hj with hj | ⟨a, s', hpos, hs'⟩
      · simp at hj
      · rw [tire_prob_safe] at hpos
        split_ifs at hpos with h
        · subst h
          have := (hsn j).1 hs'
          omega
        · exact absurd hpos (lt_irrefl 0)
    · refine Or.inr ⟨true, safeNext j, ?_, (hsn j).2 (by omega)⟩
      rw [tire_prob_safe, ite_eq_left rfl]
      exact one_pos
    · rintro (hd | ⟨a, s', hpos, hs'⟩)
      · simp at hd
      · rw [tire_prob_end] at hpos
        split_ifs at hpos with h
        · subst h
          exact hdead hs'
        · exact absurd hpos (lt_irrefl 0)


-- The next point of the risky road is reached in `k` steps when `n ≤ idx + 1 + k`.
private theorem riskyNext_mem_detReach (n : ℕ) (q : ℝ) (hq1 : q < 1) (k : ℕ) (idx : Fin n)
    (h : n ≤ idx.1 + 1 + k) :
    riskyNext idx ∈ detReach (tireChain n q) {Sum.inr (Sum.inr true)} k := by
  unfold riskyNext
  split_ifs with hi
  · exact ((tire_detReach n q hq1 k).1 ⟨idx.1 + 1, hi⟩).2 h
  · exact goal_mem_detReach _ _ (Set.mem_singleton _) k

-- The next point of the safe road is reached in `k` steps when `n ≤ j + 1 + k`.
private theorem safeNext_mem_detReach (n : ℕ) (q : ℝ) (hq1 : q < 1) (k : ℕ) (j : Fin n)
    (h : n ≤ j.1 + 1 + k) :
    safeNext j ∈ detReach (tireChain n q) {Sum.inr (Sum.inr true)} k := by
  unfold safeNext
  split_ifs with hj
  · exact ((tire_detReach n q hq1 k).2.1 ⟨j.1 + 1, hj⟩).2 h
  · exact goal_mem_detReach _ _ (Set.mem_singleton _) k

section TireValues

variable (n : ℕ) (q : ℝ) (π : TireState n → Bool)

-- The goal indicator of the tire chain.
private noncomputable abbrev tireGoal : TireState n → ℝ :=
  ({Sum.inr (Sum.inr true)} : Set (TireState n)).indicator fun _ => 1

-- From the dead end the goal is never reached.
private theorem tire_U_dead (k : ℕ) :
    U (tireChain n q) π (tireGoal n) k (Sum.inr (Sum.inr false)) = 0 := by
  induction k with
  | zero => simp [U, finiteHorizonPolicyValueTerminal, tireGoal]
  | succ k ih =>
    rw [U_succ]
    simp only [tire_prob_end, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    exact ih

-- One step on the risky road, away from the fork or along the risky road at the fork.
private theorem tire_U_risky (k : ℕ) (idx : Fin n) (hi : ¬ (idx.1 = 0 ∧ π (Sum.inl idx) = false)) :
    U (tireChain n q) π (tireGoal n) (k + 1) (Sum.inl idx) =
      (1 - q) * U (tireChain n q) π (tireGoal n) k (riskyNext idx) := by
  rw [U_succ]
  simp only [tire_prob_inl, hi, ↓reduceIte, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, tire_U_dead, mul_zero, add_zero]

-- One step on the safe road.
private theorem tire_U_safe (k : ℕ) (j : Fin n) :
    U (tireChain n q) π (tireGoal n) (k + 1) (Sum.inr (Sum.inl j)) =
      U (tireChain n q) π (tireGoal n) k (safeNext j) := by
  rw [U_succ]
  simp only [tire_prob_safe, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

-- One step at the fork along the safe road.
private theorem tire_U_fork (k : ℕ) (idx : Fin n) (h0 : idx.1 = 0) (hπ : π (Sum.inl idx) = false) :
    U (tireChain n q) π (tireGoal n) (k + 1) (Sum.inl idx) =
      U (tireChain n q) π (tireGoal n) k (Sum.inr (Sum.inl ⟨0, Nat.zero_lt_of_lt idx.2⟩)) := by
  rw [U_succ]
  simp only [tire_prob_inl, h0, hπ, and_self, ↓reduceIte, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ]

-- The goal keeps the value `1`.
private theorem tire_U_goal (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    U (tireChain n q) π (tireGoal n) k (Sum.inr (Sum.inr true)) = 1 :=
  U_goal (tireChain n q) π (tireChain_stochastic n q hq0 hq1) _
    (fun s hs a s' hs' => by
      rw [Set.mem_singleton_iff] at hs
      subst hs
      rw [tire_prob_end, ite_eq_right fun h => hs' (Set.mem_singleton_iff.2 h)])
    k _ (Set.mem_singleton _)

-- Along the risky road, the goal is reached with probability `(1 - q)` to the number of steps.
private theorem tire_U_risky_road (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hπ : ∀ idx : Fin n, idx.1 = 0 → π (Sum.inl idx) = true) :
    ∀ m (idx : Fin n), idx.1 + m + 1 = n → ∀ k, m + 1 ≤ k →
      U (tireChain n q) π (tireGoal n) k (Sum.inl idx) = (1 - q) ^ (m + 1) := by
  have hnot : ∀ idx : Fin n, ¬ (idx.1 = 0 ∧ π (Sum.inl idx) = false) := fun idx h => by
    rw [hπ idx h.1] at h
    exact Bool.noConfusion h.2
  intro m
  induction m with
  | zero =>
    intro idx hi k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [tire_U_risky n q π k idx (hnot idx)]
    have : riskyNext idx = Sum.inr (Sum.inr true) := by
      unfold riskyNext
      exact dite_eq_right (by omega)
    rw [this, tire_U_goal n q π hq0 hq1]
    ring
  | succ m ih =>
    intro idx hi k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [tire_U_risky n q π k idx (hnot idx)]
    have : riskyNext idx = Sum.inl ⟨idx.1 + 1, by omega⟩ := by
      unfold riskyNext
      exact dite_eq_left (by omega)
    rw [this, ih ⟨idx.1 + 1, by omega⟩ (by simp only; omega) k (by omega)]
    ring

-- Along the safe road, the goal is reached with probability `1`.
private theorem tire_U_safe_road (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ m (j : Fin n), j.1 + m + 1 = n → ∀ k, m + 1 ≤ k →
      U (tireChain n q) π (tireGoal n) k (Sum.inr (Sum.inl j)) = 1 := by
  intro m
  induction m with
  | zero =>
    intro j hj k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [tire_U_safe]
    have : safeNext j = Sum.inr (Sum.inr true) := by
      unfold safeNext
      exact dite_eq_right (by omega)
    rw [this, tire_U_goal n q π hq0 hq1]
  | succ m ih =>
    intro j hj k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [tire_U_safe]
    have : safeNext j = Sum.inr (Sum.inl ⟨j.1 + 1, by omega⟩) := by
      unfold safeNext
      exact dite_eq_left (by omega)
    rw [this, ih ⟨j.1 + 1, by omega⟩ (by simp only; omega) k (by omega)]

end TireValues

/-- **On the road with flat tires with $n \ge 1$ risky moves and flat-tire probability $0 < q < 1$,
every replanning policy is in the goal after $k \ge n$ steps from the fork with probability exactly
$(1 - q)^n$, while the safe road is there after $k \ge n + 1$ steps with probability $1$.** Let
$n \ge 1$ and $0 < q < 1$, and consider the road with flat tires, with goal set the goal alone.
Then:

1. its transition probabilities are stochastic;
2. no action leaves the goal;
3. the determinization reaches the goal from the fork within $n$ steps but not within $n - 1$;
4. the policy that takes the action true at every state is a replanning policy;
5. for every replanning policy and every $k \ge n$, the probability of being in the goal after $k$
   steps from the fork is $(1 - q)^n$;
6. for the policy that takes the action false at every state, and so the safe road, and every
   $k \ge n + 1$, the probability of being in the goal after $k$ steps from the fork is $1$.

Source: derived here, for the tireworld and the failure of determinize and replan described in I.
Little and S. Thiébaux, *Probabilistic planning vs. replanning*, ICAPS Workshop on the International
Planning Competition: Past, Present and Future, 2007. -/
theorem tireChain_replanning (n : ℕ) (hn : 1 ≤ n) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (tireChain n q).Stochastic ∧
    (∀ s ∈ ({Sum.inr (Sum.inr true)} : Set (TireState n)), ∀ a s',
      s' ∉ ({Sum.inr (Sum.inr true)} : Set (TireState n)) → (tireChain n q).prob s a s' = 0) ∧
    (Sum.inl ⟨0, hn⟩ ∈ detReach (tireChain n q) {Sum.inr (Sum.inr true)} n ∧
      Sum.inl ⟨0, hn⟩ ∉ detReach (tireChain n q) {Sum.inr (Sum.inr true)} (n - 1)) ∧
    IsReplanningPolicy (tireChain n q) {Sum.inr (Sum.inr true)} (fun _ => true) ∧
    (∀ π, IsReplanningPolicy (tireChain n q) {Sum.inr (Sum.inr true)} π → ∀ k ≥ n,
      finiteHorizonPolicyValueTerminal ⟨fun _ _ => 0, (tireChain n q).prob⟩ 1
        (({Sum.inr (Sum.inr true)} : Set (TireState n)).indicator fun _ => 1) (fun _ => π) k
          (Sum.inl ⟨0, hn⟩) = (1 - q) ^ n) ∧
    ∀ k ≥ n + 1,
      finiteHorizonPolicyValueTerminal ⟨fun _ _ => 0, (tireChain n q).prob⟩ 1
        (({Sum.inr (Sum.inr true)} : Set (TireState n)).indicator fun _ => 1)
          (fun _ _ => false) k (Sum.inl ⟨0, hn⟩) = 1 := by
  have habs : ∀ s ∈ ({Sum.inr (Sum.inr true)} : Set (TireState n)), ∀ a s',
      s' ∉ ({Sum.inr (Sum.inr true)} : Set (TireState n)) → (tireChain n q).prob s a s' = 0 := by
    intro s hs a s' hs'
    rw [Set.mem_singleton_iff] at hs
    subst hs
    rw [tire_prob_end, ite_eq_right fun h => hs' (Set.mem_singleton_iff.2 h)]
  have hR := tire_detReach n q hq1
  refine ⟨tireChain_stochastic n q hq0.le hq1.le, habs,
    ⟨((hR n).1 _).2 (by simp), fun h => by have := ((hR (n - 1)).1 _).1 h; simp at this; omega⟩,
    ?_, fun π hπ k hk => ?_, fun k hk => ?_⟩
  · intro k s hs hsG
    rcases s with idx | j | b
    · refine ⟨riskyNext idx, riskyNext_mem_detReach n q hq1 k idx ?_, ?_⟩
      · have := ((hR (k + 1)).1 idx).1 hs
        omega
      · rw [tire_prob_inl, ite_eq_right (by simp), ite_eq_left rfl,
          ite_eq_right (riskyNext_ne_dead idx)]
        linarith
    · refine ⟨safeNext j, safeNext_mem_detReach n q hq1 k j ?_, ?_⟩
      · have := ((hR (k + 1)).2.1 j).1 hs
        omega
      · rw [tire_prob_safe, ite_eq_left rfl]
        exact one_pos
    · cases b
      · exact absurd hs (hR (k + 1)).2.2
      · exact absurd (Set.mem_singleton _) hsG
  · -- every replanning policy takes the risky road at the fork
    have hfork : ∀ idx : Fin n, idx.1 = 0 → π (Sum.inl idx) = true := by
      intro idx hi
      by_contra hne
      rw [Bool.not_eq_true] at hne
      have hs : Sum.inl idx ∈ detReach (tireChain n q) {Sum.inr (Sum.inr true)} (n - 1 + 1) :=
        ((hR _).1 idx).2 (by omega)
      obtain ⟨s', hs', hpos⟩ := hπ (n - 1) (Sum.inl idx) hs (by simp)
      rw [tire_prob_inl, ite_eq_left ⟨hi, hne⟩] at hpos
      split_ifs at hpos with h
      · subst h
        have := ((hR (n - 1)).2.1 _).1 hs'
        simp only at this
        omega
      · exact absurd hpos (lt_irrefl 0)
    have := tire_U_risky_road n q π hq0.le hq1.le hfork (n - 1) ⟨0, hn⟩ (by simp only; omega) k
      (by omega)
    rw [show n - 1 + 1 = n by omega] at this
    exact this
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    change U (tireChain n q) (fun _ => false) (tireGoal n) (k + 1) (Sum.inl ⟨0, hn⟩) = 1
    rw [tire_U_fork n q _ k ⟨0, hn⟩ rfl rfl]
    exact tire_U_safe_road n q _ hq0.le hq1.le (n - 1) _ (by simp only; omega) k (by omega)

end Cslib.Algorithms.Lean.MarkovDecision.DeterminizeAndReplan
