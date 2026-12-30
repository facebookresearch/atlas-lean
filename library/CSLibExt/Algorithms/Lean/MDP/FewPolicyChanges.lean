/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Changing a policy only when the gain is worth it

Every change of a deployed policy has a cost. If one changes the action of a state only when the
gain is large enough, how many changes are made, and what is lost?

In a finite discounted Markov decision process with $0 \le \gamma < 1$, let $V^\pi$ be the value
of a policy $\pi$, $Q^\pi$ its action values and $V^*$ the optimal value. A step with the threshold
$\varepsilon$ changes the action of some states, and only to actions $a$ with
$Q^\pi(s, a) > V^\pi(s) + \varepsilon$.

* `IsThresholdStep`: a step with the threshold $\varepsilon$ from one policy to another.
* `threshold_step_gain`: for $\varepsilon \ge 0$, such a step never lowers a value, and raises the
  value of every changed state by more than $\varepsilon$.
* `few_changes`: along steps with the threshold $\varepsilon > 0$ from a policy $\pi_0$, the number
  of changed actions, summed over the steps, times $\varepsilon$ is at most
  $\sum_s (V^*(s) - V^{\pi_0}(s))$, strictly after at least one step, and the number of steps is at
  most the number of changed actions; with rewards in $[0, 1]$ at most
  $|S|/((1 - \gamma)\varepsilon)$ actions are changed.
* `little_loss`: when no state has a gain above $\varepsilon$, the loss $V^* - V^\pi$ is at most
  $\varepsilon/(1 - \gamma)$.
* `threshold_tradeoff`: with rewards in $[0, 1]$, $\eta > 0$ and the threshold $(1 - \gamma)\eta$,
  steps that end at a policy where no gain exceeds the threshold change at most
  $|S|/((1 - \gamma)^2 \eta)$ actions in all, and the loss at the end is at most $\eta$.
* `small_gains`: in a process with one state, an action with the gain $\delta > 0$ makes the policy
  change for every threshold below $\delta$ and for none at or above $\delta$; the policy that does
  not change has the loss $\delta/(1 - \gamma)$.

**Reading.** A threshold on the gain trades the number of changed actions against the final loss.
The bound by $\sum_s (V^*(s) - V^{\pi_0}(s))/\varepsilon$ and the loss bound hold for all real
rewards; rewards in $[0, 1]$ are used only for the bounds in terms of $|S|$. The loss is bounded
only at the end, when no gain exceeds the threshold, not after each step. With the threshold equal
to the gain in the last example, the loss equals $\varepsilon/(1 - \gamma)$: the loss bound cannot
be improved. Nothing is claimed on the best possible number of changes, on learning from data, or on
costs that depend on the state.

## References

* R. A. Howard, *Dynamic Programming and Markov Processes*, 1960 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.FewPolicyChanges

open Finset Filter Topology

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq A]

/-- **States where two policies differ.** For deterministic policies $\pi$ and $\pi'$ on a finite
set of states, the set of the states $s$ with $\pi'(s) \ne \pi(s)$.

Source: introduced here as notation. -/
def changedStates (π π' : S → A) : Finset S := univ.filter fun s => π' s ≠ π s

/-- **Step with a threshold.** Let $M$ be a Markov decision process with finitely many states, real
rewards $r(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$
over $s'$, let $0 \le \gamma < 1$ and let $\varepsilon$ be a real number. For deterministic
stationary policies $\pi$ and $\pi'$, with $V^\pi$ the value of $\pi$ and
$Q^\pi(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V^\pi(s')$, the passage from $\pi$ to $\pi'$
is a step with the threshold $\varepsilon$ when $\pi'(s) \ne \pi(s)$ for at least one state $s$ and

$$Q^\pi(s, \pi'(s)) > V^\pi(s) + \varepsilon$$

at every state $s$ with $\pi'(s) \ne \pi(s)$.

Source: introduced here. -/
def IsThresholdStep (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ε : ℝ) (π π' : S → A) : Prop :=
  (changedStates π π').Nonempty ∧ ∀ s ∈ changedStates π π',
    policyValue M γ hM hγ0 hγ1 π s + ε < qValue M γ (policyValue M γ hM hγ0 hγ1 π) s (π' s)

variable {M : MDP S A ℝ} {γ : ℝ}

/-! ### Each change is worth more than the threshold -/

omit [Fintype A] [Nonempty A] in
/-- **For $\varepsilon \ge 0$, a step with the threshold $\varepsilon$ from $\pi$ to $\pi'$ gives
$V^{\pi'} \ge V^\pi$ at every state and $V^{\pi'}(s) > V^\pi(s) + \varepsilon$ at every state $s$
whose action changes.** Let $M$ be a Markov decision process with finitely many states, finitely
many actions (at least one), real rewards $r(s, a)$ and transition probabilities $P(s, a, s')$ that
are nonnegative and sum to $1$ over $s'$, and let $0 \le \gamma < 1$. For a deterministic stationary
policy $\pi$ let $V^\pi$ be its value,
$Q^\pi(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V^\pi(s')$ its action values and $V^*$ the
optimal value. A step with the threshold $\varepsilon$ from $\pi$ to $\pi'$ changes the action of at
least one state, and has $Q^\pi(s, \pi'(s)) > V^\pi(s) + \varepsilon$ at every state $s$ with
$\pi'(s) \ne \pi(s)$. Let $\varepsilon \ge 0$ and let the passage from $\pi$ to $\pi'$ be a step
with the threshold $\varepsilon$. Then:

1. $V^\pi(s) \le V^{\pi'}(s)$ for every state $s$;
2. $V^\pi(s) + \varepsilon < V^{\pi'}(s)$ for every state $s$ with $\pi'(s) \ne \pi(s)$.

Source: for $\varepsilon = 0$, the step changes actions as policy iteration does, and items 1 and 2
are the policy improvement theorem of R. A. Howard, *Dynamic Programming and Markov Processes*, 1960
(not read; unverified). Derived here: the margin $\varepsilon > 0$, with its proof. -/
theorem threshold_step_gain (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {ε : ℝ}
    (hε : 0 ≤ ε) {π π' : S → A} (h : IsThresholdStep M γ hM hγ0 hγ1 ε π π') :
    policyValue M γ hM hγ0 hγ1 π ≤ policyValue M γ hM hγ0 hγ1 π' ∧
    ∀ s ∈ changedStates π π',
      policyValue M γ hM hγ0 hγ1 π s + ε < policyValue M γ hM hγ0 hγ1 π' s := by
  set V := policyValue M γ hM hγ0 hγ1 π with hV
  set V' := policyValue M γ hM hγ0 hγ1 π' with hV'
  -- the new policy's Bellman update of the old value
  have hstep : ∀ s, V s ≤ policyBellman M γ π' V s := by
    intro s
    by_cases hs : s ∈ changedStates π π'
    · have := h.2 s hs
      simp only [policyBellman]
      linarith
    · have hs' : π' s = π s := by
        simpa [changedStates] using hs
      simp only [policyBellman, hs']
      exact (congrFun (policyBellman_policyValue hM hγ0 hγ1 π) s).ge
  have hle : V ≤ V' := le_policyValue_of_le_policyBellman hM hγ0 hγ1 π' hstep
  refine ⟨hle, fun s hs => ?_⟩
  have h1 := h.2 s hs
  have h2 : policyBellman M γ π' V s ≤ policyBellman M γ π' V' s :=
    policyBellman_mono hM hγ0 π' hle s
  have h3 := congrFun (policyBellman_policyValue hM hγ0 hγ1 π') s
  simp only [policyBellman] at h2 h3
  rw [← hV'] at h3
  linarith

/-! ### Few changes -/

/-- **Along $N$ steps with a threshold $\varepsilon > 0$, the total number of changed actions times
$\varepsilon$ is at most the sum over the states of $V^*(s) - V^{\pi_0}(s)$, strictly if $N \ge 1$,
and $N$ is at most the total number of changes; with rewards in $[0, 1]$ the total number of changes
is at most $|S|/((1 - \gamma)\varepsilon)$.** Let $M$ be a Markov decision process with finitely
many states, finitely many actions (at least one), real rewards $r(s, a)$ and transition
probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$. For a deterministic stationary policy $\pi$ let $V^\pi$ be its value,
$Q^\pi(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V^\pi(s')$ its action values and $V^*$ the
optimal value. A step with the threshold $\varepsilon$ from $\pi$ to $\pi'$ changes the action of at
least one state, and has $Q^\pi(s, \pi'(s)) > V^\pi(s) + \varepsilon$ at every state $s$ with
$\pi'(s) \ne \pi(s)$. Let $\varepsilon > 0$, let $\pi_0, \pi_1, \dots$ be policies such that the
passage from $\pi_n$ to $\pi_{n+1}$ is a step with the threshold $\varepsilon$ for every $n < N$,
let $c_n$ be the number of states $s$ with $\pi_{n+1}(s) \ne \pi_n(s)$, and $c = \sum_{n < N} c_n$.
Then:

1. $N \le c$;
2. $c\,\varepsilon \le \sum_s (V^*(s) - V^{\pi_0}(s))$;
3. if $N \ge 1$, then $c\,\varepsilon < \sum_s (V^*(s) - V^{\pi_0}(s))$;
4. if $0 \le r(s, a) \le 1$ for all $s$ and $a$, then $c \le |S|/((1 - \gamma)\varepsilon)$, where
   $|S|$ is the number of states.

Source: derived here. -/
theorem few_changes (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {ε : ℝ} (hε : 0 < ε)
    (π : ℕ → S → A) (N : ℕ)
    (hstep : ∀ n < N, IsThresholdStep M γ hM hγ0 hγ1 ε (π n) (π (n + 1))) :
    N ≤ ∑ n ∈ range N, (changedStates (π n) (π (n + 1))).card ∧
    (∑ n ∈ range N, (changedStates (π n) (π (n + 1))).card : ℝ) * ε ≤
      ∑ s, (optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (π 0) s) ∧
    (0 < N → (∑ n ∈ range N, (changedStates (π n) (π (n + 1))).card : ℝ) * ε <
      ∑ s, (optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (π 0) s)) ∧
    ((∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) →
      (∑ n ∈ range N, (changedStates (π n) (π (n + 1))).card : ℝ) ≤
        Fintype.card S / ((1 - γ) * ε)) := by
  classical
  set f : ℕ → ℝ := fun n => ∑ s, policyValue M γ hM hγ0 hγ1 (π n) s with hf
  -- each step raises the sum of the values by more than `ε` per change
  have hgain : ∀ n < N, ((changedStates (π n) (π (n + 1))).card : ℝ) * ε < f (n + 1) - f n := by
    intro n hn
    obtain ⟨hle, hlt⟩ := threshold_step_gain hM hγ0 hγ1 hε.le (hstep n hn)
    set C := changedStates (π n) (π (n + 1))
    set d : S → ℝ := fun s => policyValue M γ hM hγ0 hγ1 (π (n + 1)) s -
      policyValue M γ hM hγ0 hγ1 (π n) s with hd
    have hsplit : f (n + 1) - f n =
        ∑ s ∈ univ.filter (· ∈ C), d s + ∑ s ∈ univ.filter (· ∉ C), d s := by
      rw [sum_filter_add_sum_filter_not, hf, hd]
      simp only
      rw [sum_sub_distrib]
    have hfC : univ.filter (· ∈ C) = C := by ext; simp
    have hC : (C.card : ℝ) * ε < ∑ s ∈ univ.filter (· ∈ C), d s := by
      rw [hfC]
      have e : (C.card : ℝ) * ε = ∑ s ∈ C, ε := by rw [sum_const, nsmul_eq_mul]
      rw [e]
      exact sum_lt_sum_of_nonempty (hstep n hn).1 fun s hs => by
        simp only [hd]
        linarith [hlt s hs]
    have hrest : 0 ≤ ∑ s ∈ univ.filter (· ∉ C), d s :=
      sum_nonneg fun s _ => sub_nonneg.2 (hle s)
    linarith
  -- telescoping
  have htel : ∑ n ∈ range N, (f (n + 1) - f n) = f N - f 0 := sum_range_sub f N
  have htotal : (∑ n ∈ range N, (changedStates (π n) (π (n + 1))).card : ℝ) * ε ≤ f N - f 0 := by
    rw [← htel, sum_mul]
    exact sum_le_sum fun n hn => (hgain n (mem_range.1 hn)).le
  have hstrict : 0 < N →
      (∑ n ∈ range N, (changedStates (π n) (π (n + 1))).card : ℝ) * ε < f N - f 0 := by
    intro hN
    rw [← htel, sum_mul]
    exact sum_lt_sum_of_nonempty (nonempty_range_iff.2 hN.ne') fun n hn =>
      hgain n (mem_range.1 hn)
  have hopt : f N - f 0 ≤
      ∑ s, (optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (π 0) s) := by
    rw [hf, sum_sub_distrib]
    simp only
    have := sum_le_sum fun s (_ : s ∈ univ) =>
      policyValue_le_optimalValue hM hγ0 hγ1 (π N) s
    linarith
  refine ⟨?_, htotal.trans hopt, fun hN => (hstrict hN).trans_le hopt, fun hr => ?_⟩
  · calc N = ∑ n ∈ range N, 1 := by simp
      _ ≤ _ := sum_le_sum fun n hn => card_pos.2 (hstep n (mem_range.1 hn)).1
  · have h1γ : 0 < 1 - γ := by linarith
    -- rewards in `[0, 1]` give values in `[0, 1/(1 - γ)]`
    have hb : ∀ (ρ : S → A) (s : S), 0 ≤ policyValue M γ hM hγ0 hγ1 ρ s ∧
        policyValue M γ hM hγ0 hγ1 ρ s ≤ 1 / (1 - γ) := fun ρ s => by
      have h := Simplex.stochValue_mem_Icc hM hγ0 hγ1 hr (Simplex.StochasticPolicy.ofDet ρ) s
      rw [Simplex.stochValue_ofDet] at h
      exact h
    have hbound : ∑ s, (optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (π 0) s) ≤
        Fintype.card S * (1 / (1 - γ)) := by
      have e : (Fintype.card S : ℝ) * (1 / (1 - γ)) = ∑ _s : S, 1 / (1 - γ) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
      rw [e, ← policyValue_greedy hM hγ0 hγ1]
      refine sum_le_sum fun s _ => ?_
      have h1 := hb (greedy M γ (optimalValue M γ hM hγ0 hγ1)) s
      have h2 := hb (π 0) s
      linarith [h1.2, h2.1]
    rw [le_div_iff₀ (mul_pos h1γ hε)]
    have := (htotal.trans hopt).trans hbound
    calc (∑ n ∈ range N, (changedStates (π n) (π (n + 1))).card : ℝ) * ((1 - γ) * ε)
      _ = (1 - γ) * ((∑ n ∈ range N, (changedStates (π n) (π (n + 1))).card : ℝ) * ε) := by
          ring
      _ ≤ (1 - γ) * (Fintype.card S * (1 / (1 - γ))) :=
          mul_le_mul_of_nonneg_left this h1γ.le
      _ = Fintype.card S := by field_simp

/-! ### Little loss -/

omit [DecidableEq A] in
/-- **If no state has a gain above $\varepsilon$ for the policy $\pi$, in formulas $Q^\pi(s, a) \le
V^\pi(s) + \varepsilon$ for all states $s$ and actions $a$, then $0 \le V^*(s) - V^\pi(s) \le
\varepsilon/(1 - \gamma)$ at every state $s$.** Let $M$ be a Markov decision process with finitely
many states, finitely many actions (at least one), real rewards $r(s, a)$ and transition
probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let $0 \le \gamma <
1$. For a deterministic stationary policy $\pi$ let $V^\pi$ be its value, $Q^\pi(s, a) = r(s, a) +
\gamma \sum_{s'} P(s, a, s') V^\pi(s')$ its action values and $V^*$ the optimal value. Let
$\varepsilon$ be a real number and assume $Q^\pi(s, a) \le V^\pi(s) + \varepsilon$ for all states
$s$ and actions $a$. Then for every state $s$,

$$0 \le V^*(s) - V^\pi(s) \le \frac{\varepsilon}{1 - \gamma}.$$

Source: derived here. -/
theorem little_loss (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {ε : ℝ} {π : S → A}
    (h : ∀ s a, qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a ≤
      policyValue M γ hM hγ0 hγ1 π s + ε) (s : S) :
    0 ≤ optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ∧
      optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤ ε / (1 - γ) := by
  set V := policyValue M γ hM hγ0 hγ1 π with hV
  have hfix : ∀ t, qValue M γ V t (π t) = V t := fun t =>
    congrFun (policyBellman_policyValue hM hγ0 hγ1 π) t
  have hε : 0 ≤ ε := by have := h s (π s); rw [hfix] at this; linarith
  -- one Bellman update moves the value of the policy by at most `ε`
  have hTV : dist V (bellman M γ V) ≤ ε := by
    refine (dist_pi_le_iff hε).2 fun t => ?_
    have h1 : V t ≤ bellman M γ V t := by
      rw [← hfix t]
      exact le_sup' (qValue M γ V t) (mem_univ (π t))
    have h2 : bellman M γ V t ≤ V t + ε := sup'_le _ _ fun a _ => h t a
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have h1γ : 0 < 1 - γ := by linarith
  have hd := (dist_optimalValue_le hM hγ0 hγ1 V).trans
    (div_le_div_of_nonneg_right hTV h1γ.le)
  have hs := (dist_le_pi_dist V (optimalValue M γ hM hγ0 hγ1) s).trans hd
  rw [Real.dist_eq, abs_le] at hs
  exact ⟨sub_nonneg.2 (policyValue_le_optimalValue hM hγ0 hγ1 π s), by linarith [hs.1]⟩

/-! ### Both bounds together -/

/-- **With rewards in $[0, 1]$, $\eta > 0$ and the threshold $(1 - \gamma)\eta$, steps that stop at
a policy where no gain exceeds the threshold make at most $|S|/((1 - \gamma)^2 \eta)$ changes in all
and end with a loss of at most $\eta$.** Let $M$ be a Markov decision process with finitely many
states, finitely many actions (at least one), real rewards $r(s, a)$ and transition probabilities
$P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let $0 \le \gamma < 1$. For a
deterministic stationary policy $\pi$ let $V^\pi$ be its value,
$Q^\pi(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V^\pi(s')$ its action values and $V^*$ the
optimal value. A step with the threshold $\varepsilon$ from $\pi$ to $\pi'$ changes the action of at
least one state, and has $Q^\pi(s, \pi'(s)) > V^\pi(s) + \varepsilon$ at every state $s$ with
$\pi'(s) \ne \pi(s)$. Assume $0 \le r(s, a) \le 1$ for all $s$ and $a$, let $\eta > 0$, let
$\pi_0, \pi_1, \dots$ be policies such that the passage from $\pi_n$ to $\pi_{n+1}$ is a step with
the threshold $(1 - \gamma)\eta$ for every $n < N$, and assume
$Q^{\pi_N}(s, a) \le V^{\pi_N}(s) + (1 - \gamma)\eta$ for all $s$ and $a$. Let $c$ be the total
number of states whose action changes, summed over the $N$ steps. Then:

1. $c \le |S|/((1 - \gamma)^2 \eta)$, where $|S|$ is the number of states;
2. $V^*(s) - V^{\pi_N}(s) \le \eta$ for every state $s$.

Source: derived here. -/
theorem threshold_tradeoff (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) {η : ℝ} (hη : 0 < η)
    (π : ℕ → S → A) (N : ℕ)
    (hstep : ∀ n < N, IsThresholdStep M γ hM hγ0 hγ1 ((1 - γ) * η) (π n) (π (n + 1)))
    (hstop : ∀ s a, qValue M γ (policyValue M γ hM hγ0 hγ1 (π N)) s a ≤
      policyValue M γ hM hγ0 hγ1 (π N) s + (1 - γ) * η) :
    (∑ n ∈ range N, (changedStates (π n) (π (n + 1))).card : ℝ) ≤
      Fintype.card S / ((1 - γ) ^ 2 * η) ∧
    ∀ s, optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (π N) s ≤ η := by
  have h1γ : 0 < 1 - γ := by linarith
  have hε : 0 < (1 - γ) * η := mul_pos h1γ hη
  refine ⟨?_, fun s => ?_⟩
  · have := (few_changes hM hγ0 hγ1 hε π N hstep).2.2.2 hr
    rw [show (1 - γ) ^ 2 * η = (1 - γ) * ((1 - γ) * η) by ring]
    exact this
  · have := (little_loss hM hγ0 hγ1 hstop s).2
    rwa [mul_div_cancel_left₀ η h1γ.ne'] at this

/-! ### Small gains -/

/-- **A process with one state and two actions.** For a real number $\delta$, the process with one
state, which it never leaves, and the actions $0$ and $1$ with the rewards $0$ and $\delta$.

Source: introduced here. -/
noncomputable def smallGain (δ : ℝ) : MDP (Fin 1) (Fin 2) ℝ where
  reward _ a := if a = 1 then δ else 0
  prob _ _ _ := 1

/-- **The process with one state and two actions is stochastic.** For every real $\delta$, the
process with one state, which it never leaves, and the actions $0$ and $1$ with the rewards $0$ and
$\delta$ has transition probabilities that are nonnegative and sum to $1$.

Source: derived here. -/
theorem smallGain_stochastic (δ : ℝ) : (smallGain δ).Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [smallGain]⟩

/-- **In a process with one state and two actions paying $0$ and $\delta > 0$, the second action has
the gain $\delta$ over the policy that takes the first; switching to it is a step with the threshold
$\varepsilon$ for every $\varepsilon < \delta$; for every $\varepsilon \ge \delta$ no step with the
threshold $\varepsilon$ starts from this policy, and its loss $\delta/(1 - \gamma)$ is at most
$\varepsilon/(1 - \gamma)$.** Take one state that never changes and two actions, the action $0$ with
the reward $0$ and the action $1$ with the reward $\delta > 0$, and let $0 \le \gamma < 1$. Let
$\pi_0$ be the policy that takes the action $0$, $V^{\pi_0}$ its value, $Q^{\pi_0}(s, a) = r(s, a) +
\gamma V^{\pi_0}(s)$ and $V^*$ the optimal value. A step with the threshold $\varepsilon$ from $\pi$
to $\pi'$ changes the action of at least one state, and has $Q^\pi(s, \pi'(s)) > V^\pi(s) +
\varepsilon$ at every state $s$ with $\pi'(s) \ne \pi(s)$. Then:

1. $Q^{\pi_0}(s, 1) = V^{\pi_0}(s) + \delta$;
2. for every $\varepsilon < \delta$, the passage from $\pi_0$ to the policy that takes the action
   $1$ is a step with the threshold $\varepsilon$;
3. for every $\varepsilon \ge \delta$, no step with the threshold $\varepsilon$ starts from $\pi_0$,
   $V^*(s) - V^{\pi_0}(s) = \delta/(1 - \gamma)$, and
   $\delta/(1 - \gamma) \le \varepsilon/(1 - \gamma)$.

Source: derived here. -/
theorem small_gains {δ : ℝ} (hδ : 0 < δ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    qValue (smallGain δ) γ (policyValue (smallGain δ) γ (smallGain_stochastic δ) hγ0 hγ1
        (fun _ => 0)) 0 1 =
      policyValue (smallGain δ) γ (smallGain_stochastic δ) hγ0 hγ1 (fun _ => 0) 0 + δ ∧
    (∀ ε, ε < δ → IsThresholdStep (smallGain δ) γ (smallGain_stochastic δ) hγ0 hγ1 ε
      (fun _ => 0) (fun _ => 1)) ∧
    (∀ ε, δ ≤ ε →
      (∀ π' : Fin 1 → Fin 2, ¬ IsThresholdStep (smallGain δ) γ (smallGain_stochastic δ) hγ0 hγ1
        ε (fun _ => 0) π') ∧
      optimalValue (smallGain δ) γ (smallGain_stochastic δ) hγ0 hγ1 0 -
          policyValue (smallGain δ) γ (smallGain_stochastic δ) hγ0 hγ1 (fun _ => 0) 0 =
        δ / (1 - γ) ∧
      δ / (1 - γ) ≤ ε / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := by linarith
  -- the value of always taking the action `0` is `0`
  have h0 : policyValue (smallGain δ) γ (smallGain_stochastic δ) hγ0 hγ1 (fun _ => 0) = 0 := by
    refine (eq_policyValue_of_policyBellman_eq _ hγ0 hγ1 _ (funext fun s => ?_)).symm
    simp [policyBellman, qValue, smallGain]
  -- the optimal value is `δ/(1 - γ)`
  have hopt : optimalValue (smallGain δ) γ (smallGain_stochastic δ) hγ0 hγ1 =
      fun _ => δ / (1 - γ) := by
    refine (eq_optimalValue_of_bellman_eq _ hγ0 hγ1 (funext fun s => ?_)).symm
    have e : ∀ a : Fin 2, qValue (smallGain δ) γ (fun _ => δ / (1 - γ)) s a =
        (if a = 1 then δ else 0) + γ * (δ / (1 - γ)) := fun a => by
      simp [qValue, smallGain]
    refine le_antisymm (sup'_le _ _ fun a _ => ?_) ?_
    · rw [e]
      have : (if a = 1 then δ else 0) ≤ δ := by split_ifs <;> linarith
      have : δ + γ * (δ / (1 - γ)) = δ / (1 - γ) := by field_simp; ring
      linarith
    · refine le_trans (le_of_eq ?_) (le_sup' _ (mem_univ (1 : Fin 2)))
      rw [e]
      simp only [↓reduceIte]
      field_simp
      ring
  have hq : ∀ (s : Fin 1) (a : Fin 2), qValue (smallGain δ) γ
      (policyValue (smallGain δ) γ (smallGain_stochastic δ) hγ0 hγ1 (fun _ => 0)) s a =
      if a = 1 then δ else 0 := fun s a => by
    rw [h0]
    simp [qValue, smallGain]
  have hchanged : changedStates (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) = univ := by
    ext s
    simp [changedStates]
  refine ⟨?_, fun ε hε => ⟨?_, fun s _ => ?_⟩, fun ε hε => ⟨fun π' hπ' => ?_, ?_, ?_⟩⟩
  · rw [hq, h0]
    simp
  · rw [hchanged]
    exact univ_nonempty
  · rw [hq, h0]
    simpa using hε
  · obtain ⟨s, hs⟩ := hπ'.1
    have h1 := hπ'.2 s hs
    have hne : π' s ≠ 0 := (mem_filter.1 hs).2
    have h1' : π' s = 1 := by
      rcases Fin.exists_fin_two.1 ⟨π' s, rfl⟩ with h | h
      · exact absurd h hne
      · exact h
    rw [hq, h1', h0] at h1
    simp only [↓reduceIte, Pi.zero_apply, zero_add] at h1
    linarith
  · rw [hopt, h0]
    simp
  · exact div_le_div_of_nonneg_right hε h1γ.le

end Cslib.Algorithms.Lean.MarkovDecision.FewPolicyChanges
