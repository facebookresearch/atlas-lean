/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.StochasticPolicy
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Imitating a teacher whose actions are not seen

A student sees the states that a teacher goes through, for instance a video or a sequence of
screens, but not the actions that the teacher takes. What can the student learn from the states
alone, and what not?

In a finite decision process with states $S$, actions $A$ and next-state laws $P(\cdot \mid s, a)$,
a stationary stochastic policy $\pi$ gives the matrix of state transitions
$P_\pi(s, t) = \sum_a \pi(a \mid s) P(t \mid s, a)$: this is what the states show. For a reward
$r(s, a)$ write $r_\pi(s) = \sum_a \pi(a \mid s) r(s, a)$.

* `withStateReward`: the process with the reward $f(s)$ for every action at $s$.
* `nextStateLaw`: the measure $\sum_t \max(0, \sum_a \nu(a) P(t \mid s, a)) \delta_t$ of weights
  $\nu$ on the actions at $s$.
* `same_values_iff`: for a finite process and $0 < \gamma < 1$, two stationary stochastic policies
  have the same value in every state for every reward that is a function of the state exactly when
  their matrices of state transitions are equal.
* `transitions_reveal_policy_iff`: for finitely many actions, the matrix of state transitions
  determines all stationary stochastic policies exactly when, at every state, the next-state laws of
  the actions are affinely independent. The whole matrix is compared, so the states that are never
  visited count too. Where the laws are not affinely independent, at a state $s_0$, there are for
  every $\varepsilon > 0$ two different policies with the same matrix of state transitions, equal
  except at $s_0$ and within $\varepsilon$ of the uniform law.
* `more_actions_than_states`: in a process with at least one state and more actions than states, the
  next-state laws are affinely dependent at every state, and two different policies have the same
  matrix of state transitions.
* `value_gap_of_same_transitions`: for $0 \le \gamma < 1$ and two stationary stochastic policies
  with the same matrix of state transitions, the difference of their values is the value of
  $r_\pi - r_{\pi'}$ along the common chain, so it is at most $c/(1 - \gamma)$ when
  $|r_\pi - r_{\pi'}| \le c$.
* `same_states_different_values`: for every $0 \le \gamma < 1$, one state and two actions that both
  stay, with the rewards $1$ and $0$, give the values $1/(1 - \gamma)$ and $0$ to two policies with
  the same matrix of state transitions, so the bound $c/(1 - \gamma)$ is reached for $c = 1$ and
  every $0 \le \gamma < 1$.
* `relative_entropy_fit`: at a state $s$, nonnegative weights on the actions minimise over the laws
  on the actions the relative entropy, as finite measures, of the teacher's next-state law with
  respect to the student's (in $[0, +\infty]$, with the mass term $\sum_t (m_\nu(t) - q(t))$ for the
  masses $q$ and $m_\nu$ of the two measures) exactly when they give the teacher's next-state law,
  and exactly when this relative entropy is $0$, its least value.

**Reading.** Watching the states is enough for goals that depend on the states only: the student
that reproduces the transitions of the states exactly gets the same value for every such goal. It is
not enough for the cost of the actions: the same student can lose the whole value when the actions
have costs. The matrix of state transitions reveals the policy, the law of the actions at each
state, exactly when the next-state laws of the actions are affinely independent at every state; this
never happens with at least one state and more actions than states. It does not reveal the action
taken at each step: two actions with the next-state laws $(1/2, 1/2)$ and $(1, 0)$ are affinely
independent, and a move to the first state does not tell which of them was taken. Fitting the
student's actions to the teacher's next-state law by relative entropy recovers exactly the action
laws that reproduce it.

Nothing is claimed for finitely many observations, unknown transition laws, observations that show
only part of the state, a teacher seen from one start state only (then only the states that are
visited count), or policies with memory.

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2025, Theorem 2.3 (information inequality) (not read; unverified)
* Agarwal, Jiang, Kakade and Sun, *Reinforcement Learning: Theory and Algorithms*, online draft at
  rltheorybook.github.io, Lemma 2.3 (not read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.ImitationFromStates

open Finset MeasureTheory InformationTheory

variable {S A : Type*} [Fintype S] [Fintype A]

/-- **The process with a reward that is a function of the state.** For a decision process with
next-state laws $P(\cdot \mid s, a)$ and a real function $f$ on the states, this is the process with
the same next-state laws and the reward $f(s)$ for every action at $s$.

Source: introduced here. -/
def withStateReward (M : MDP S A ℝ) (f : S → ℝ) : MDP S A ℝ where
  reward s _ := f s
  prob := M.prob

/-- **The next-state law of weights on the actions, as a measure.** For a decision process with
next-state laws $P(\cdot \mid s, a)$ on a finite set of states, a state $s$ and real weights
$\nu(a)$ on the actions, this is the measure that gives the mass
$\max\bigl(0, \sum_a \nu(a) P(t \mid s, a)\bigr)$ to each state $t$. For a law $\nu$ on the actions
it is the law of the next state when the action at $s$ is drawn from $\nu$.

Source: introduced here. -/
noncomputable def nextStateLaw [MeasurableSpace S] (M : MDP S A ℝ) (s : S) (ν : A → ℝ) :
    Measure S :=
  ∑ t, ENNReal.ofReal (∑ a, ν a * M.prob s a t) • Measure.dirac t

-- The Bellman equation of the value of a stochastic policy, with its state kernel.
private theorem value_eq {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {π : S → A → ℝ} (hπ : IsRowStochastic π) (s : S) :
    stochPolicyValue M γ hM hγ0 hγ1 π hπ s = policyReward M π s +
      γ * ∑ s', stateKernel M π s s' * stochPolicyValue M γ hM hγ0 hγ1 π hπ s' :=
  chainValue_eq (isRowStochastic_stateKernel hM hπ) hγ0 hγ1 _ s

-- The value of a stochastic policy is the only solution of its Bellman equation.
private theorem value_unique {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {π : S → A → ℝ} (hπ : IsRowStochastic π) {W : S → ℝ}
    (h : ∀ s, W s = policyReward M π s + γ * ∑ s', stateKernel M π s s' * W s') :
    W = stochPolicyValue M γ hM hγ0 hγ1 π hπ :=
  eq_chainValue (isRowStochastic_stateKernel hM hπ) hγ0 hγ1 h

-- A state reward is its own policy reward.
omit [Fintype S] in
private theorem policyReward_withStateReward (M : MDP S A ℝ) (f : S → ℝ) {π : S → A → ℝ}
    (hπ : IsRowStochastic π) (s : S) : policyReward (withStateReward M f) π s = f s := by
  simp only [policyReward, withStateReward, ← sum_mul, hπ.2 s, one_mul]

/-- **For a finite decision process and $0 < \gamma < 1$, two stationary stochastic policies have
the same value in every state, for every reward that is a function of the state, exactly when their
matrices of state transitions are equal.** Let a decision process have finitely many states and
actions and next-state laws $P(\cdot \mid s, a)$, let $\pi$ and $\pi'$ be stationary stochastic
policies, and let $P_\pi(s, t) = \sum_a \pi(a \mid s) P(t \mid s, a)$. For a real function $f$ on
the states let $V^f_\pi$ be the value of $\pi$ with the reward $f(s)$ and the discount $\gamma$, the
unique solution of $V(s) = f(s) + \gamma \sum_t P_\pi(s, t) V(t)$. Then $V^f_\pi = V^f_{\pi'}$ for
every $f$ if and only if $P_\pi = P_{\pi'}$.

Source: derived here. -/
theorem same_values_iff {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) {π π' : S → A → ℝ} (hπ : IsRowStochastic π) (hπ' : IsRowStochastic π') :
    (∀ f : S → ℝ, stochPolicyValue (withStateReward M f) γ hM hγ0.le hγ1 π hπ =
      stochPolicyValue (withStateReward M f) γ hM hγ0.le hγ1 π' hπ') ↔
    stateKernel M π = stateKernel M π' := by
  classical
  constructor
  · intro h
    funext s t
    -- the reward whose value under `π` is the indicator of `t`
    let g : S → ℝ := fun u => if u = t then 1 else 0
    let f : S → ℝ := fun u => g u - γ * ∑ u', stateKernel M π u u' * g u'
    have hg : g = stochPolicyValue (withStateReward M f) γ hM hγ0.le hγ1 π hπ := by
      refine value_unique (M := withStateReward M f) hM hγ0.le hγ1 hπ fun u => ?_
      rw [policyReward_withStateReward M f hπ u]
      simp only [f]
      change g u = g u - γ * ∑ u', stateKernel M π u u' * g u' +
        γ * ∑ u', stateKernel M π u u' * g u'
      ring
    have h2 := value_eq hM hγ0.le hγ1 hπ' s (M := withStateReward M f)
    rw [← h f, ← hg, policyReward_withStateReward M f hπ' s] at h2
    change g s = g s - γ * ∑ u', stateKernel M π s u' * g u' +
      γ * ∑ u', stateKernel M π' s u' * g u' at h2
    have h3 : γ * ∑ u', stateKernel M π s u' * g u' = γ * ∑ u', stateKernel M π' s u' * g u' := by
      linarith
    have h4 := mul_left_cancel₀ hγ0.ne' h3
    simpa [g] using h4
  · intro h f
    symm
    refine value_unique (M := withStateReward M f) hM hγ0.le hγ1 hπ fun u => ?_
    have := value_eq hM hγ0.le hγ1 hπ' u (M := withStateReward M f)
    rw [policyReward_withStateReward M f hπ' u] at this
    rw [policyReward_withStateReward M f hπ u]
    change _ = f u + γ * ∑ s', stateKernel M π u s' * _
    rw [h]
    exact this

-- Two policies near the uniform law with the same state kernel, from an affine dependence of
-- the next-state laws at `s₀`.
omit [Fintype S] in
private theorem two_policies (M : MDP S A ℝ) (s₀ : S) (hs₀ : ¬ AffineIndependent ℝ (M.prob s₀))
    {ε : ℝ} (hε : 0 < ε) : ∃ π π' : S → A → ℝ,
      IsRowStochastic π ∧ IsRowStochastic π' ∧ stateKernel M π = stateKernel M π' ∧
      π s₀ ≠ π' s₀ ∧ (∀ s, s ≠ s₀ → π s = π' s) ∧
      ∀ s a, |π s a - 1 / Fintype.card A| ≤ ε ∧ |π' s a - 1 / Fintype.card A| ≤ ε := by
  classical
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq] at hs₀
  push Not at hs₀
  obtain ⟨w1, w2, hw1, hw2, hcomb, hne⟩ := hs₀
  rw [affineCombination_eq_linear_combination _ _ _ hw1,
    affineCombination_eq_linear_combination _ _ _ hw2] at hcomb
  set d : A → ℝ := fun a => w1 a - w2 a with hd
  have hd0 : ∑ a, d a = 0 := by
    simp only [hd, sum_sub_distrib, hw1, hw2]
    ring
  have hdP : ∀ t, ∑ a, d a * M.prob s₀ a t = 0 := by
    intro t
    have := congrFun hcomb t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    have e : ∑ a, d a * M.prob s₀ a t =
        ∑ a, w1 a * M.prob s₀ a t - ∑ a, w2 a * M.prob s₀ a t := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun a _ => by simp only [hd]; ring
    rw [e, this]
    ring
  obtain ⟨e, he⟩ : ∃ e, d e ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (funext fun a => by have := hc a; simp only [hd] at this; linarith)
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos_iff.2 ⟨e⟩
  set n : ℝ := (Fintype.card A : ℝ)
  set K : ℝ := ∑ a, |d a|
  have hdK : ∀ a, |d a| ≤ K := fun a =>
    single_le_sum (f := fun a => |d a|) (fun _ _ => abs_nonneg _) (mem_univ a)
  have hK : 0 < K := lt_of_lt_of_le (abs_pos.2 he) (hdK e)
  set δ : ℝ := min (1 / n) ε / K
  have hδ : 0 < δ := div_pos (lt_min (by positivity) hε) hK
  have hδK : δ * K = min (1 / n) ε := div_mul_cancel₀ _ hK.ne'
  have hsmall : ∀ a, δ * |d a| ≤ min (1 / n) ε := fun a =>
    hδK ▸ mul_le_mul_of_nonneg_left (hdK a) hδ.le
  let π : S → A → ℝ := fun s a => if s = s₀ then 1 / n + δ * d a else 1 / n
  let π' : S → A → ℝ := fun s a => if s = s₀ then 1 / n - δ * d a else 1 / n
  have hunif : ∑ _a : A, 1 / n = 1 := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hA.ne'
  have hδd : ∀ a, |δ * d a| ≤ min (1 / n) ε := fun a => by
    rw [abs_mul, abs_of_pos hδ]
    exact hsmall a
  refine ⟨π, π', ⟨fun s a => ?_, fun s => ?_⟩, ⟨fun s a => ?_, fun s => ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [π]
    split_ifs
    · have := (abs_le.1 (hδd a)).1
      have := min_le_left (1 / n) ε
      linarith
    · positivity
  · simp only [π]
    split_ifs
    · rw [sum_add_distrib, hunif, ← mul_sum, hd0, mul_zero, add_zero]
    · exact hunif
  · simp only [π']
    split_ifs
    · have := (abs_le.1 (hδd a)).2
      have := min_le_left (1 / n) ε
      linarith
    · positivity
  · simp only [π']
    split_ifs
    · rw [sum_sub_distrib, hunif, ← mul_sum, hd0]
      ring
    · exact hunif
  · funext s t
    simp only [stateKernel, π, π']
    split_ifs with hs
    · subst hs
      have e1 : ∀ c : ℝ, ∑ a, (1 / n + c * d a) * M.prob s a t =
          ∑ a, 1 / n * M.prob s a t + c * ∑ a, d a * M.prob s a t := fun c => by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun a _ => by ring
      have e2 : ∀ a, 1 / n - δ * d a = 1 / n + (-δ) * d a := fun a => by ring
      simp only [e2]
      rw [e1, e1, hdP t]
      ring
    · rfl
  · intro h
    have := congrFun h e
    simp only [π, π', ite_true] at this
    have : δ * d e = 0 := by linarith
    exact he ((mul_eq_zero.1 this).resolve_left hδ.ne')
  · intro s hs
    funext a
    simp only [π, π', hs, ite_false]
  · intro s a
    simp only [π, π']
    split_ifs
    · constructor
      · rw [add_sub_cancel_left]
        exact (hδd a).trans (min_le_right _ _)
      · rw [show 1 / n - δ * d a - 1 / n = -(δ * d a) by ring, abs_neg]
        exact (hδd a).trans (min_le_right _ _)
    · simp [hε.le]

omit [Fintype S] in
/-- **For a decision process with finitely many actions, the matrix of state transitions determines
all stationary stochastic policies exactly when, at every state, the next-state laws of the actions
are affinely independent.** Let a decision process have finitely many actions, any set of states and
next-state laws $P(\cdot \mid s, a)$, and for a stationary stochastic policy $\pi$ let
$P_\pi(s, t) = \sum_a \pi(a \mid s) P(t \mid s, a)$. Then:

1. $P_\pi = P_{\pi'}$ implies $\pi = \pi'$ for all stationary stochastic policies $\pi$ and $\pi'$
   if and only if, at every state $s$, the family $a \mapsto P(\cdot \mid s, a)$ is affinely
   independent;
2. if this family is not affinely independent at a state $s_0$, then for every $\varepsilon > 0$
   there are two stationary stochastic policies with the same matrix of state transitions that
   differ at $s_0$, are equal at every other state, and are within $\varepsilon$ of the uniform law
   $1/|A|$ at every state and action.

Source: derived here. -/
theorem transitions_reveal_policy_iff (M : MDP S A ℝ) :
    ((∀ π π' : S → A → ℝ, IsRowStochastic π → IsRowStochastic π' →
      stateKernel M π = stateKernel M π' → π = π') ↔ ∀ s, AffineIndependent ℝ (M.prob s)) ∧
    ∀ s₀, ¬ AffineIndependent ℝ (M.prob s₀) → ∀ ε > 0, ∃ π π' : S → A → ℝ,
      IsRowStochastic π ∧ IsRowStochastic π' ∧ stateKernel M π = stateKernel M π' ∧
      π s₀ ≠ π' s₀ ∧ (∀ s, s ≠ s₀ → π s = π' s) ∧
      ∀ s a, |π s a - 1 / Fintype.card A| ≤ ε ∧ |π' s a - 1 / Fintype.card A| ≤ ε := by
  refine ⟨⟨fun h s => ?_, fun h π π' hπ hπ' hk => ?_⟩, fun s₀ hs₀ ε hε => two_policies M s₀ hs₀ hε⟩
  · by_contra hs
    obtain ⟨π, π', hπ, hπ', hk, hne, -, -⟩ := two_policies M s hs one_pos
    exact hne (congrFun (h π π' hπ hπ' hk) s)
  · funext s
    refine (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ _).1 (h s) (π s) (π' s)
      (hπ.2 s) (hπ'.2 s) ?_
    rw [affineCombination_eq_linear_combination _ _ _ (hπ.2 s),
      affineCombination_eq_linear_combination _ _ _ (hπ'.2 s)]
    funext t
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stateKernel] using
      congrFun (congrFun hk s) t

/-- **In a finite decision process with at least one state and more actions than states, the
next-state laws are affinely dependent at every state, and the states do not reveal the policy.**
Let a decision process have finitely many states and actions, with fewer states than actions, and
next-state laws $P(\cdot \mid s, a)$, and let $s$ be a state. Then the family
$a \mapsto P(\cdot \mid s, a)$ is not affinely independent, and there are two different stationary
stochastic policies $\pi$ and $\pi'$ with
$\sum_a \pi(a \mid u) P(t \mid u, a) = \sum_a \pi'(a \mid u) P(t \mid u, a)$ for all states $u$ and
$t$.

Source: derived here. -/
theorem more_actions_than_states {M : MDP S A ℝ} (hM : M.Stochastic)
    (hSA : Fintype.card S < Fintype.card A) (s : S) :
    ¬ AffineIndependent ℝ (M.prob s) ∧ ∃ π π' : S → A → ℝ, IsRowStochastic π ∧
      IsRowStochastic π' ∧ stateKernel M π = stateKernel M π' ∧ π ≠ π' := by
  have hnot : ¬ AffineIndependent ℝ (M.prob s) := by
    intro hai
    have hli : LinearIndependent ℝ (M.prob s) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : ∑ a, g a = 0 := by
        have : ∑ t, (∑ a, g a • M.prob s a) t = 0 := by rw [hg]; simp
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        rw [sum_comm] at this
        simpa only [← mul_sum, hM.2 s, mul_one] using this
      exact fun a => affineIndependent_iff.1 hai univ g hsum hg a (mem_univ a)
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega
  obtain ⟨π, π', hπ, hπ', hk, hne, -, -⟩ := two_policies M s hnot one_pos
  exact ⟨hnot, π, π', hπ, hπ', hk, fun h => hne (congrFun h s)⟩

-- The value of a state reward bounded by `c` in absolute value is at most `c / (1 - γ)`.
private theorem abs_chainValue_le {P : S → S → ℝ} (hP : IsRowStochastic P) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {g : S → ℝ} {c : ℝ} (hg : ∀ s, |g s| ≤ c) (s : S) :
    |chainValue P hP γ hγ0 hγ1 g s| ≤ c / (1 - γ) := by
  set W := chainValue P hP γ hγ0 hγ1 g
  have : Nonempty S := ⟨s⟩
  obtain ⟨u, hu⟩ := Finite.exists_max (fun s => |W s|)
  have hWu : |W u| ≤ c + γ * |W u| := by
    have e : W u = g u + γ * ∑ s', P u s' * W s' := chainValue_eq hP hγ0 hγ1 g u
    conv_lhs => rw [e]
    refine (abs_add_le _ _).trans (add_le_add (hg u) ?_)
    rw [abs_mul, abs_of_nonneg hγ0]
    refine mul_le_mul_of_nonneg_left ?_ hγ0
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s', |P u s' * W s'| = ∑ s', P u s' * |W s'| := by
          simp only [abs_mul, abs_of_nonneg (hP.1 u _)]
      _ ≤ ∑ s', P u s' * |W u| :=
          sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hu s') (hP.1 u s')
      _ = |W u| := by rw [← sum_mul, hP.2 u, one_mul]
  have h1 : (1 - γ) * |W u| ≤ c := by linarith
  have h2 : |W u| ≤ c / (1 - γ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  exact (hu s).trans h2

/-- **For a finite decision process, $0 \le \gamma < 1$ and two stationary stochastic policies with
the same matrix of state transitions, the difference of their values is the value of the difference
of their mean rewards, and is at most $c/(1 - \gamma)$ when that difference is at most $c$ in
absolute value.** Let a decision process have finitely many states and actions, next-state laws
$P(\cdot \mid s, a)$ and rewards $r(s, a)$, and let $\pi$ and $\pi'$ be stationary stochastic
policies with $P_\pi = P_{\pi'}$, where $P_\pi(s, t) = \sum_a \pi(a \mid s) P(t \mid s, a)$. Let
$r_\pi(s) = \sum_a \pi(a \mid s) r(s, a)$, and let $V_\pi$ be the value of $\pi$ with the discount
$\gamma$, the unique solution of $V(s) = r_\pi(s) + \gamma \sum_t P_\pi(s, t) V(t)$. Then:

1. $V_\pi - V_{\pi'}$ is the value of the reward $r_\pi - r_{\pi'}$ along the chain $P_\pi$, the
   unique solution of $W(s) = r_\pi(s) - r_{\pi'}(s) + \gamma \sum_t P_\pi(s, t) W(t)$;
2. if $|r_\pi(s) - r_{\pi'}(s)| \le c$ for every state $s$, then
   $|V_\pi(s) - V_{\pi'}(s)| \le c/(1 - \gamma)$ for every state $s$.

Source: derived here, except that the bound of item 2 is, by item 1, a case of the bound
$C/(1 - \gamma)$ on the values of rewards bounded by $C$: Agarwal, Jiang, Kakade and Sun,
*Reinforcement Learning: Theory and Algorithms*, online draft at rltheorybook.github.io, Lemma 2.3
(not read; unverified). -/
theorem value_gap_of_same_transitions {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {π π' : S → A → ℝ} (hπ : IsRowStochastic π)
    (hπ' : IsRowStochastic π') (h : stateKernel M π = stateKernel M π') :
    stochPolicyValue M γ hM hγ0 hγ1 π hπ - stochPolicyValue M γ hM hγ0 hγ1 π' hπ' =
      chainValue (stateKernel M π) (isRowStochastic_stateKernel hM hπ) γ hγ0 hγ1
        (fun s => policyReward M π s - policyReward M π' s) ∧
    ∀ c, (∀ s, |policyReward M π s - policyReward M π' s| ≤ c) →
      ∀ s, |stochPolicyValue M γ hM hγ0 hγ1 π hπ s -
        stochPolicyValue M γ hM hγ0 hγ1 π' hπ' s| ≤ c / (1 - γ) := by
  have heq : stochPolicyValue M γ hM hγ0 hγ1 π hπ - stochPolicyValue M γ hM hγ0 hγ1 π' hπ' =
      chainValue (stateKernel M π) (isRowStochastic_stateKernel hM hπ) γ hγ0 hγ1
        (fun s => policyReward M π s - policyReward M π' s) := by
    refine eq_chainValue (isRowStochastic_stateKernel hM hπ) hγ0 hγ1 fun s => ?_
    have e1 := value_eq hM hγ0 hγ1 hπ s
    have e2 := value_eq hM hγ0 hγ1 hπ' s
    rw [← h] at e2
    change stochPolicyValue M γ hM hγ0 hγ1 π hπ s - stochPolicyValue M γ hM hγ0 hγ1 π' hπ' s =
      policyReward M π s - policyReward M π' s + γ * ∑ s', stateKernel M π s s' *
        (stochPolicyValue M γ hM hγ0 hγ1 π hπ s' - stochPolicyValue M γ hM hγ0 hγ1 π' hπ' s')
    simp only [mul_sub, sum_sub_distrib]
    rw [e1, e2]
    ring_nf
  refine ⟨heq, fun c hc s => ?_⟩
  have := abs_chainValue_le (isRowStochastic_stateKernel hM hπ) hγ0 hγ1 hc s
  rw [← heq] at this
  exact this

/-- **For every $0 \le \gamma < 1$, two stationary policies with the same matrix of state
transitions can have the values $1/(1 - \gamma)$ and $0$ while their mean rewards differ by at most
$1$ in absolute value.** Take the decision process with one state and two actions that both stay in
it, with the rewards $1$ and $0$, and the two policies that always take the first and always take
the second action. They have the same matrix of state transitions, their mean rewards differ by at
most $1$, and their values with the discount $\gamma$ are $1/(1 - \gamma)$ and $0$.

Source: derived here. -/
theorem same_states_different_values {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (M : MDP Unit Bool ℝ) (hM : M.Stochastic) (π π' : Unit → Bool → ℝ)
      (hπ : IsRowStochastic π) (hπ' : IsRowStochastic π'),
      stateKernel M π = stateKernel M π' ∧
      (∀ s, |policyReward M π s - policyReward M π' s| ≤ 1) ∧
      stochPolicyValue M γ hM hγ0 hγ1 π hπ () = 1 / (1 - γ) ∧
      stochPolicyValue M γ hM hγ0 hγ1 π' hπ' () = 0 := by
  let M : MDP Unit Bool ℝ := ⟨fun _ a => if a then 1 else 0, fun _ _ _ => 1⟩
  have hM : M.Stochastic := ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [M]⟩
  let π : Unit → Bool → ℝ := fun _ a => if a then 1 else 0
  let π' : Unit → Bool → ℝ := fun _ a => if a then 0 else 1
  have hπ : IsRowStochastic π := ⟨fun _ a => by cases a <;> simp [π], fun _ => by simp [π]⟩
  have hπ' : IsRowStochastic π' := ⟨fun _ a => by cases a <;> simp [π'], fun _ => by simp [π']⟩
  have hk : stateKernel M π = stateKernel M π' := by
    funext s t
    simp [stateKernel, M, π, π']
  have hr : ∀ s, policyReward M π s = 1 := fun s => by simp [policyReward, M, π]
  have hr' : ∀ s, policyReward M π' s = 0 := fun s => by simp [policyReward, M, π']
  have hsk : ∀ s t, stateKernel M π s t = 1 := fun s t => by simp [stateKernel, M, π]
  have hsk' : ∀ s t, stateKernel M π' s t = 1 := fun s t => by simp [stateKernel, M, π']
  have hγ : 1 - γ ≠ 0 := by linarith
  refine ⟨M, hM, π, π', hπ, hπ', hk, fun s => by simp [hr, hr'], ?_, ?_⟩
  · have := value_unique hM hγ0 hγ1 hπ (W := fun _ => 1 / (1 - γ)) fun s => by
      simp only [hr, hsk, one_mul, Fintype.univ_unit, sum_singleton]
      field_simp
      ring
    exact (congrFun this ()).symm
  · have := value_unique hM hγ0 hγ1 hπ' (W := fun _ => 0) fun s => by
      simp only [hr', hsk', mul_zero, sum_const_zero, add_zero]
    exact (congrFun this ()).symm

-- The law of a nonnegative vector of masses has the mass of each point.
private theorem nextStateLaw_singleton [MeasurableSpace S] [MeasurableSingletonClass S]
    (M : MDP S A ℝ) (s : S) (ν : A → ℝ) (u : S) :
    nextStateLaw M s ν {u} = ENNReal.ofReal (∑ a, ν a * M.prob s a u) := by
  classical
  simp only [nextStateLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply, Set.indicator, Set.mem_singleton_iff, Pi.one_apply,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

-- The law of a vector of masses is a finite measure.
private theorem nextStateLaw_finite [MeasurableSpace S] (M : MDP S A ℝ) (s : S) (ν : A → ℝ) :
    IsFiniteMeasure (nextStateLaw M s ν) := by
  constructor
  simp only [nextStateLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  exact ENNReal.sum_lt_top.2 fun t _ => ENNReal.ofReal_lt_top

/-- **At a state $s$ of a finite decision process, nonnegative weights on the actions minimise, over
all laws on the actions, the relative entropy, as finite measures, of the teacher's next-state law
with respect to the student's, a number in $[0, +\infty]$, exactly when they give the teacher's
next-state law, and exactly when this relative entropy is $0$.** Let a decision process have
finitely many states and actions and next-state laws $P(\cdot \mid s, a) \ge 0$ at a state $s$, let
$\pi$ be a stationary stochastic policy, the teacher, and let
$q(t) = \sum_a \pi(a \mid s) P(t \mid s, a)$. For nonnegative weights $\nu$ on the actions let
$m_\nu$ be the measure with the masses $m_\nu(t) = \sum_a \nu(a) P(t \mid s, a)$, and let
$D(\nu) \in [0, +\infty]$ be the relative entropy of the finite measure $m_{\pi(\cdot \mid s)}$ with
respect to $m_\nu$: $D(\nu) = +\infty$ if $m_\nu(t) = 0 < q(t)$ for some state $t$, and otherwise
$D(\nu) = \sum_t \bigl(q(t) \log(q(t)/m_\nu(t)) + m_\nu(t) - q(t)\bigr)$, with $0 \log(0/x) = 0$.
When $m_\nu$ and $q$ have the same total mass, for instance when $\nu$ is a law and the
$P(\cdot \mid s, a)$ are laws, this is $\sum_t q(t) \log(q(t)/m_\nu(t))$. Then:

1. $D(\nu) \le D(\nu')$ for every law $\nu'$ on the actions if and only if $m_\nu(t) = q(t)$ for
   every state $t$;
2. $D(\nu) = 0$ if and only if $m_\nu(t) = q(t)$ for every state $t$.

Source: derived here, except that for a law $\nu$ on the actions and laws $P(\cdot \mid s, a)$ item
2 is the equality case of the information inequality for laws: Y. Polyanskiy and Y. Wu, *Information
Theory: From Coding to Learning*, Cambridge University Press, 2025, Theorem 2.3 (information
inequality) (not read; unverified). -/
theorem relative_entropy_fit [MeasurableSpace S] [MeasurableSingletonClass S]
    {M : MDP S A ℝ} (s : S) (hP : ∀ a t, 0 ≤ M.prob s a t) {π : S → A → ℝ}
    (hπ : IsRowStochastic π) {ν : A → ℝ} (hν0 : ∀ a, 0 ≤ ν a) :
    ((∀ ν' : A → ℝ, (∀ a, 0 ≤ ν' a) → ∑ a, ν' a = 1 →
      klDiv (nextStateLaw M s (π s)) (nextStateLaw M s ν) ≤
        klDiv (nextStateLaw M s (π s)) (nextStateLaw M s ν')) ↔
      ∀ t, ∑ a, ν a * M.prob s a t = stateKernel M π s t) ∧
    (klDiv (nextStateLaw M s (π s)) (nextStateLaw M s ν) = 0 ↔
      ∀ t, ∑ a, ν a * M.prob s a t = stateKernel M π s t) := by
  classical
  have := nextStateLaw_finite M s ν
  have := nextStateLaw_finite M s (π s)
  have hzero : klDiv (nextStateLaw M s (π s)) (nextStateLaw M s ν) = 0 ↔
      ∀ t, ∑ a, ν a * M.prob s a t = stateKernel M π s t := by
    rw [klDiv_eq_zero_iff]
    constructor
    · intro h1 t
      have h2 := congrArg (fun μ : Measure S => μ {t}) h1
      simp only [nextStateLaw_singleton] at h2
      exact ((ENNReal.ofReal_eq_ofReal_iff
        (sum_nonneg fun a _ => mul_nonneg (hπ.1 s a) (hP a t))
        (sum_nonneg fun a _ => mul_nonneg (hν0 a) (hP a t))).1 h2).symm
    · intro h
      simp only [nextStateLaw, h, stateKernel]
  refine ⟨⟨fun h => ?_, fun h ν' _ _ => ?_⟩, hzero⟩
  · have h1 := h (π s) (hπ.1 s) (hπ.2 s)
    rw [klDiv_self, nonpos_iff_eq_zero] at h1
    exact hzero.1 h1
  · rw [hzero.2 h]
    exact bot_le

end Cslib.Algorithms.Lean.MarkovDecision.ImitationFromStates
