/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy
import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary

/-! # Memoryless imitation

An agent whose choices depend on everything it has seen is imitated by an agent that looks only at
the current state and the time. What is preserved, and what is lost?

For a policy $\pi$ that depends on the whole history, let $P_t(s, a)$ be the probability of being in
the state $s$ and taking the action $a$ at time $t$. Its memoryless imitation plays at time $t$ in
the state $s$ the action $a$ with probability $P_t(s, a)/\sum_b P_t(s, b)$, and a fixed law at the
states of probability $0$ at that time.

* `pairLaw`, `IsFlow`, `imitation`: the probabilities $P_t(s, a)$, the flow equations they satisfy,
  and the memoryless imitation of a family that satisfies them.
* `pairLaw_imitation`: the imitation has the same probability of every state and action at every
  time.
* `imitation_same_values`: so it has the same expected reward at every time, the same discounted
  value, and the same mean of every sum of a function of the time, the state and the action over a
  finite horizon.
* `imitation_of_mixture`: imitating the pooled data of several teachers, mixed with weights, gives
  the weighted mean of their expected rewards at every time and, for $0 \le \gamma < 1$, of their
  discounted values.
* `return_law_not_preserved`: in an example with one state and two steps, the law of the return
  changes.

**Reading.** For means of sums of rewards, memory brings nothing, and imitating pooled
demonstrations step by step gives the weighted mean of the teachers' values, if every state is
imitated exactly at every time. For risk or for the best of several attempts the imitation is
another agent: in the example of a fair first coin that is repeated, the variance of the return is
$1$ for the policy and $1/2$ for its imitation, and the larger of the returns of two independent
episodes has mean $3/2$ for the policy and $11/8$ for its imitation. Nothing is claimed on learning
the laws from samples, on stationary imitations, or on infinite sets of states or actions.

## References

* C. Derman and R. E. Strauch, *A Note on Memoryless Rules for Controlling Sequential Control
  Processes*, The Annals of Mathematical Statistics 37, 1966 (not read; unverified)
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.MemorylessImitation

open HistoryPolicy

universe u

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S]

/-- **The probability of a state and an action at a time.** Let a Markov decision process have
finite sets of states $S$ and actions $A$ and transition probabilities $P(s' \mid s, a)$ that are
nonnegative and sum to $1$ over $s'$, and let $s_0$ be the start state. A policy may depend on the
whole history $(s_0, a_0, \dots, s_t)$ and gives probability $0$ to the actions that are not
available. For such a policy $\pi$, the probability under $\pi$ of being in the state $s$ at time
$t$ and taking the action $a$ is
$$P_t(s, a) = \sum_{h_t : s_t = s} \Pr\nolimits_\pi(h_t)\, \pi(a \mid h_t),$$
the sum over the histories $h_t = (s_0, a_0, \dots, s_t)$ of $t$ transitions that end in $s$, with
$\Pr_\pi(h_t)$ the probability of $h_t$.

Source: introduced here. Background: C. Derman and R. E. Strauch, *A Note on Memoryless Rules for
Controlling Sequential Control Processes*, The Annals of Mathematical Statistics 37, 1966 (not read;
unverified). -/
noncomputable def pairLaw {available : S → Set A} (M : MDP S A ℝ) (hM : M.Stochastic)
    (π : HistoryPolicy available) (s₀ : S) (t : ℕ) (s : S) (a : A) : ℝ :=
  ∑ h : History S A t, if History.last t h = s then
    (law M hM π s₀ t h).toReal * (π.actionLaw t h a).toReal else 0

/-- **The flow equations.** For a Markov decision process with finite sets of states $S$ and actions
$A$, transition probabilities $P(s' \mid s, a)$ and a start state $s_0$, a family $q_t(s, a)$, for
times $t$, states $s$ and actions $a$, is a flow if it is nonnegative and satisfies
$$\sum_a q_0(s, a) = [s = s_0], \qquad
  \sum_a q_{t+1}(s', a) = \sum_{s, a} q_t(s, a)\, P(s' \mid s, a)$$
for every time $t$ and all states $s$, $s'$, where $[s = s_0]$ is $1$ if $s = s_0$ and $0$
otherwise.

Source: introduced here. Background: C. Derman and R. E. Strauch, *A Note on Memoryless Rules for
Controlling Sequential Control Processes*, The Annals of Mathematical Statistics 37, 1966 (not read;
unverified). -/
def IsFlow (M : MDP S A ℝ) (s₀ : S) (q : ℕ → S → A → ℝ) : Prop :=
  (∀ t s a, 0 ≤ q t s a) ∧ (∀ s, ∑ a, q 0 s a = if s = s₀ then 1 else 0) ∧
    ∀ t s', ∑ a, q (t + 1) s' a = ∑ s, ∑ a, q t s a * M.prob s a s'

/-- **The memoryless imitation of a family.** For finite sets of states $S$ and actions $A$, a
family $q_t(s, a)$ and fallback laws $\nu_t(s)$ on $A$, the memoryless imitation plays at time $t$,
after a history that ends in the state $s$, the action $a$ with probability
$$\frac{q_t(s, a)^+}{\sum_b q_t(s, b)^+}, \qquad x^+ = \max(x, 0),$$
and the action $a$ with probability $\nu_t(s)(a)$ when this sum is $0$. Its choice depends only on
the time and the current state. For a nonnegative family $q$ the positive parts are $q$ itself; for
the probabilities $P_t(s, a)$ of a policy, the fallback law is used only at the states that have
probability $0$ at time $t$.

Source: introduced here. Background: C. Derman and R. E. Strauch, *A Note on Memoryless Rules for
Controlling Sequential Control Processes*, The Annals of Mathematical Statistics 37, 1966 (not read;
unverified). -/
noncomputable def imitation (q : ℕ → S → A → ℝ) (ν : ℕ → S → PMF A) :
    HistoryPolicy (fun _ : S ↦ (Set.univ : Set A)) where
  actionLaw t h :=
    if hz : ∑ b, max (q t (History.last t h) b) 0 = 0 then ν t (History.last t h) else
      PMF.ofFintype (fun a ↦ ENNReal.ofReal
          (max (q t (History.last t h) a) 0 / ∑ b, max (q t (History.last t h) b) 0)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ div_nonneg (le_max_right _ _)
          (sum_nonneg fun b _ ↦ le_max_right _ _), ← sum_div, div_self hz, ENNReal.ofReal_one])
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

/-! ### Pair laws and the flow equations -/

section Lemmas

variable {available : S → Set A} (M : MDP S A ℝ) (hM : M.Stochastic) (π : HistoryPolicy available)
  (s₀ : S)

-- The probability of a state at a time.
private noncomputable def stateMass (t : ℕ) (s : S) : ℝ :=
  ∑ h : History S A t, if History.last t h = s then (law M hM π s₀ t h).toReal else 0

omit [Fintype S] [DecidableEq S] in
-- The action probabilities after a history sum to one.
private theorem sum_actionLaw (t : ℕ) (h : History S A t) :
    ∑ a, (π.actionLaw t h a).toReal = 1 :=
  (isRowStochastic_ofPMF (fun _ : S ↦ π.actionLaw t h)).2 (History.last t h)

-- Summing the pair law over the actions gives the probability of the state.
private theorem sum_pairLaw (t : ℕ) (s : S) :
    ∑ a, pairLaw M hM π s₀ t s a = stateMass M hM π s₀ t s := by
  simp only [pairLaw, stateMass]
  rw [sum_comm]
  refine sum_congr rfl fun h _ ↦ ?_
  split_ifs
  · rw [← mul_sum, sum_actionLaw π, mul_one]
  · exact sum_const_zero

-- The law at time zero is the point mass at the start state.
private theorem law_zero_toReal (x : S) :
    (law M hM π s₀ 0 x).toReal = if x = s₀ then 1 else 0 := by
  rw [law_toReal_apply]
  by_cases hx : x = s₀ <;> simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, hx]

-- At time zero the state is the start state.
private theorem stateMass_zero (s : S) : stateMass M hM π s₀ 0 s = if s = s₀ then 1 else 0 := by
  have hl := law_zero_toReal M hM π s₀
  change ∑ x : S, (if x = s then (law M hM π s₀ 0 x).toReal else 0) = _
  rw [sum_ite_eq', ite_eq_left_iff.2 (fun h ↦ absurd (mem_univ s) h), hl]

-- A mean over histories and the next action is a mean over the pair law.
private theorem sum_law_mul_eq_sum_pairLaw (t : ℕ) (G : S → A → ℝ) :
    ∑ h : History S A t, (law M hM π s₀ t h).toReal *
        ∑ a, (π.actionLaw t h a).toReal * G (History.last t h) a =
      ∑ s, ∑ a, pairLaw M hM π s₀ t s a * G s a := by
  have hs : ∀ s, ∑ a, pairLaw M hM π s₀ t s a * G s a = ∑ h : History S A t,
      if History.last t h = s then (law M hM π s₀ t h).toReal *
        ∑ a, (π.actionLaw t h a).toReal * G s a else 0 := by
    intro s
    simp only [pairLaw, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun h _ ↦ ?_
    split_ifs
    · rw [mul_sum]
      exact sum_congr rfl fun a _ ↦ by ring
    · exact sum_const_zero
  simp only [hs]
  rw [sum_comm]
  refine sum_congr rfl fun h _ ↦ ?_
  simp

-- The mean, at the next step, of a function of the state and the action.
private theorem sum_law_succ_eq_sum_pairLaw (t : ℕ) (g : S → A → ℝ) :
    ∑ p : History S A t × (A × S), (law M hM π s₀ (t + 1) p).toReal *
        g (History.last t p.1) p.2.1 = ∑ s, ∑ a, pairLaw M hM π s₀ t s a * g s a := by
  rw [sum_law_succ_mul M hM π s₀ t (fun h a _ ↦ g (History.last t h) a),
    ← sum_law_mul_eq_sum_pairLaw M hM π s₀ t g]
  refine sum_congr rfl fun h _ ↦ ?_
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_mul, hM.2, one_mul]

-- The flow equation of the state probabilities.
private theorem stateMass_succ (t : ℕ) (s' : S) :
    stateMass M hM π s₀ (t + 1) s' = ∑ s, ∑ a, pairLaw M hM π s₀ t s a * M.prob s a s' := by
  have e : stateMass M hM π s₀ (t + 1) s' = ∑ p : History S A t × (A × S),
      (law M hM π s₀ (t + 1) p).toReal * (if p.2.2 = s' then (1 : ℝ) else 0) :=
    Fintype.sum_equiv (Equiv.refl _) _ _ fun p ↦ by
      change (if p.2.2 = s' then (law M hM π s₀ (t + 1) p).toReal else 0) =
        (law M hM π s₀ (t + 1) p).toReal * (if p.2.2 = s' then 1 else 0)
      split_ifs <;> simp
  have hs := sum_law_succ_mul M hM π s₀ t (fun _ _ s ↦ if s = s' then (1 : ℝ) else 0)
  rw [e, hs, ← sum_law_mul_eq_sum_pairLaw M hM π s₀ t (fun s a ↦ M.prob s a s')]
  refine sum_congr rfl fun h _ ↦ ?_
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]

-- The pair law of a history policy satisfies the flow equations.
private theorem isFlow_pairLaw : IsFlow M s₀ (pairLaw M hM π s₀) := by
  refine ⟨fun t s a ↦ sum_nonneg fun h _ ↦ ?_, fun s ↦ ?_, fun t s' ↦ ?_⟩
  · split_ifs
    · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · exact le_rfl
  · rw [sum_pairLaw, stateMass_zero]
  · rw [sum_pairLaw, stateMass_succ]

-- The pair law gives the expected reward.
private theorem expectedReward_eq (t : ℕ) :
    expectedReward M hM π s₀ t = ∑ s, ∑ a, pairLaw M hM π s₀ t s a * M.reward s a :=
  sum_law_succ_eq_sum_pairLaw M hM π s₀ t M.reward

end Lemmas

omit [Fintype S] [DecidableEq S] in
-- The action probabilities of the imitation of a nonnegative family.
private theorem imitation_actionLaw {q : ℕ → S → A → ℝ} (hq : ∀ t s a, 0 ≤ q t s a)
    (ν : ℕ → S → PMF A) (t : ℕ) (h : History S A t) (a : A) :
    ((imitation q ν).actionLaw t h a).toReal =
      if ∑ b, q t (History.last t h) b = 0 then (ν t (History.last t h) a).toReal
      else q t (History.last t h) a / ∑ b, q t (History.last t h) b := by
  simp only [imitation, max_eq_left (hq _ _ _)]
  split_ifs with hz
  · rfl
  · rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal
      (div_nonneg (hq _ _ _) (sum_nonneg fun b _ ↦ hq _ _ _))]

-- The imitation of a flow has the flow as its pair law.
private theorem pairLaw_imitation_eq (M : MDP S A ℝ) (hM : M.Stochastic) (s₀ : S)
    {q : ℕ → S → A → ℝ} (hq : IsFlow M s₀ q) (ν : ℕ → S → PMF A) (t : ℕ) :
    ∀ s a, pairLaw M hM (imitation q ν) s₀ t s a = q t s a := by
  -- The pair law of the imitation is the state probability times the imitated law.
  have hpair : ∀ t s a, pairLaw M hM (imitation q ν) s₀ t s a =
      stateMass M hM (imitation q ν) s₀ t s *
        (if ∑ b, q t s b = 0 then (ν t s a).toReal else q t s a / ∑ b, q t s b) := by
    intro t s a
    simp only [pairLaw, stateMass, sum_mul, ite_mul, zero_mul]
    refine sum_congr rfl fun h _ ↦ ?_
    split_ifs with h1 h2 <;> simp_all [imitation_actionLaw hq.1]
  -- From the state probabilities to the pair law.
  have hfrom : ∀ t, (∀ s, stateMass M hM (imitation q ν) s₀ t s = ∑ b, q t s b) →
      ∀ s a, pairLaw M hM (imitation q ν) s₀ t s a = q t s a := by
    intro t ht s a
    rw [hpair, ht]
    split_ifs with hz
    · rw [hz, zero_mul]
      exact ((sum_eq_zero_iff_of_nonneg fun b _ ↦ hq.1 t s b).1 hz a (mem_univ a)).symm
    · field_simp
  have hstate : ∀ t s, stateMass M hM (imitation q ν) s₀ t s = ∑ b, q t s b := by
    intro t
    induction t with
    | zero => intro s; rw [stateMass_zero, hq.2.1]
    | succ t ih =>
      intro s'
      rw [stateMass_succ, hq.2.2]
      exact sum_congr rfl fun s _ ↦ sum_congr rfl fun a _ ↦ by rw [hfrom t ih s a]
  exact hfrom t (hstate t)

/-- **The probabilities $P_t(s, a)$ of a state and an action under a policy that may depend on the
whole history satisfy the flow equations, and the memoryless imitation of any flow $q$ has the
probabilities $q$; so the memoryless imitation of a policy has the same probability of every state
and action, and of every state, at every time.** Let a Markov decision process have finite sets of
states $S$ and actions $A$ and transition probabilities $P(s' \mid s, a)$ that are nonnegative and
sum to $1$ over $s'$, and let $s_0$ be the start state. A policy may depend on the whole history
$(s_0, a_0, \dots, s_t)$ and gives probability $0$ to the actions that are not available. Let
$P_t(s, a)$ be the probability under a policy $\pi$ of being in $s$ at time $t$ and taking $a$, and
for a family $q$ and fallback laws $\nu$ let $\sigma_{q,\nu}$ be the memoryless imitation of $q$.
Then:

1. for every policy $\pi$, the probabilities $P_t(s, a)$ form a flow;
2. for every flow $q$ and all fallback laws $\nu$, the imitation $\sigma_{q,\nu}$ has the
   probability $q_t(s, a)$ of being in $s$ at time $t$ and taking $a$, for every $t$, $s$ and $a$;
3. for every policy $\pi$ and all fallback laws $\nu$, the imitation of the probabilities $P_t$ of
   $\pi$ is in the state $s$ at time $t$ with the same probability as $\pi$, for every $t$ and $s$.

Source: derived here. Background: C. Derman and R. E. Strauch, *A Note on Memoryless Rules for
Controlling Sequential Control Processes*, The Annals of Mathematical Statistics 37, 1966 (not read;
unverified). -/
theorem pairLaw_imitation (M : MDP S A ℝ) (hM : M.Stochastic) (s₀ : S) :
    (∀ {available : S → Set A} (π : HistoryPolicy available),
      IsFlow M s₀ (pairLaw M hM π s₀)) ∧
    (∀ (q : ℕ → S → A → ℝ) (ν : ℕ → S → PMF A), IsFlow M s₀ q →
      ∀ t s a, pairLaw M hM (imitation q ν) s₀ t s a = q t s a) ∧
    ∀ {available : S → Set A} (π : HistoryPolicy available) (ν : ℕ → S → PMF A) t s,
      ∑ h : History S A t, (if History.last t h = s then
          (law M hM (imitation (pairLaw M hM π s₀) ν) s₀ t h).toReal else 0) =
        ∑ h : History S A t, if History.last t h = s then (law M hM π s₀ t h).toReal else 0 := by
  refine ⟨fun π ↦ isFlow_pairLaw M hM π s₀, fun q ν hq ↦ pairLaw_imitation_eq M hM s₀ hq ν,
    fun π ν t s ↦ ?_⟩
  change stateMass M hM _ s₀ t s = stateMass M hM π s₀ t s
  rw [← sum_pairLaw, ← sum_pairLaw]
  exact sum_congr rfl fun a _ ↦ pairLaw_imitation_eq M hM s₀ (isFlow_pairLaw M hM π s₀) ν t s a

/-- **The memoryless imitation of a policy that may depend on the whole history has the same
expected reward at every time and the same discounted value for every discount factor, and the same
mean of every sum of a function of the time, the state and the action over a finite horizon.** Let a
Markov decision process have finite sets of states $S$ and actions $A$ and transition probabilities
$P(s' \mid s, a)$ that are nonnegative and sum to $1$ over $s'$, and let $s_0$ be the start state. A
policy may depend on the whole history $(s_0, a_0, \dots, s_t)$ and gives probability $0$ to the
actions that are not available. Let the rewards $r(s, a)$ be real, let $\pi$ be a policy, $\nu$
fallback laws and $\sigma$ the memoryless imitation of the probabilities $P_t(s, a)$ of $\pi$. For a
policy $\rho$ let $\mathbb E_\rho$ be the mean under the law of its trajectory from $s_0$. Then:

1. $\mathbb E_\sigma\, r(s_t, a_t) = \mathbb E_\pi\, r(s_t, a_t)$ for every time $t$;
2. $V^\sigma_\gamma = V^\pi_\gamma$, where
   $V^\rho_\gamma = \sum_t \gamma^t\, \mathbb E_\rho\, r(s_t, a_t)$, for every real $\gamma$, the
   series being summed with the convention that a series that does not converge has the sum $0$;
3. for every real function $g$ of the time, the state and the action and every horizon $T$,
   $\sum_{t<T} \mathbb E_\sigma\, g(t, s_t, a_t) = \sum_{t<T} \mathbb E_\pi\, g(t, s_t, a_t)$.

Source: derived here. Background: C. Derman and R. E. Strauch, *A Note on Memoryless Rules for
Controlling Sequential Control Processes*, The Annals of Mathematical Statistics 37, 1966 (not read;
unverified). -/
theorem imitation_same_values (M : MDP S A ℝ) (hM : M.Stochastic) (s₀ : S)
    {available : S → Set A} (π : HistoryPolicy available) (ν : ℕ → S → PMF A) :
    let π' := imitation (pairLaw M hM π s₀) ν
    (∀ t, expectedReward M hM π' s₀ t = expectedReward M hM π s₀ t) ∧
    (∀ γ, discountedValue M hM π' s₀ γ = discountedValue M hM π s₀ γ) ∧
    ∀ (g : ℕ → S → A → ℝ) (T : ℕ),
      ∑ t ∈ range T, ∑ p : History S A t × (A × S),
          (law M hM π' s₀ (t + 1) p).toReal * g t (History.last t p.1) p.2.1 =
        ∑ t ∈ range T, ∑ p : History S A t × (A × S),
          (law M hM π s₀ (t + 1) p).toReal * g t (History.last t p.1) p.2.1 := by
  intro π'
  have hpair := pairLaw_imitation_eq M hM s₀ (isFlow_pairLaw M hM π s₀) ν
  have hE : ∀ t, expectedReward M hM π' s₀ t = expectedReward M hM π s₀ t := fun t ↦ by
    rw [expectedReward_eq, expectedReward_eq]
    exact sum_congr rfl fun s _ ↦ sum_congr rfl fun a _ ↦ by rw [hpair t s a]
  refine ⟨hE, fun γ ↦ ?_, fun g T ↦ ?_⟩
  · simp only [discountedValue, hE]
  · refine sum_congr rfl fun t _ ↦ ?_
    rw [sum_law_succ_eq_sum_pairLaw M hM π' s₀ t (g t),
      sum_law_succ_eq_sum_pairLaw M hM π s₀ t (g t)]
    exact sum_congr rfl fun s _ ↦ sum_congr rfl fun a _ ↦ by rw [hpair t s a]

/-- **For teachers $\pi_1, \dots, \pi_K$ and weights $w_k \ge 0$ of total $1$, the family
$\sum_k w_k P^k_t(s, a)$ is a flow, and its memoryless imitation has these probabilities of a state
and an action at every time, the expected reward $\sum_k w_k\, \mathbb E_{\pi_k} r(s_t, a_t)$ at
every time and, for $0 \le \gamma < 1$, the discounted value $\sum_k w_k V^{\pi_k}_\gamma$.** Let a
Markov decision process have finite sets of states $S$ and actions $A$ and transition probabilities
$P(s' \mid s, a)$ that are nonnegative and sum to $1$ over $s'$, and let $s_0$ be the start state. A
policy may depend on the whole history $(s_0, a_0, \dots, s_t)$ and gives probability $0$ to the
actions that are not available. Let the rewards $r(s, a)$ be real, let $\pi_k$, for $k$ in a finite
set, be policies with the same available actions, $P^k_t(s, a)$ the probability under $\pi_k$ of
being in $s$ at time $t$ and taking $a$, $w_k \ge 0$ weights of total $1$,
$q_t(s, a) = \sum_k w_k P^k_t(s, a)$, $\nu$ fallback laws and $\sigma$ the memoryless imitation of
$q$. Write $V^\rho_\gamma = \sum_t \gamma^t\, \mathbb E_\rho\, r(s_t, a_t)$. Then:

1. $q$ is a flow;
2. $\sigma$ has the probability $q_t(s, a)$ of being in $s$ at time $t$ and taking $a$, for every
   $t$, $s$ and $a$;
3. $\mathbb E_\sigma\, r(s_t, a_t) = \sum_k w_k\, \mathbb E_{\pi_k} r(s_t, a_t)$ for every time $t$;
4. $V^\sigma_\gamma = \sum_k w_k V^{\pi_k}_\gamma$ for $0 \le \gamma < 1$.

If one of the teachers is drawn with the weights $w$ at the start of every episode, $q_t$ is the law
of the state and the action at time $t$, and dividing it by the law of the state is what an exact
imitation of the pooled data gives (not formalized).

Source: derived here. Background: C. Derman and R. E. Strauch, *A Note on Memoryless Rules for
Controlling Sequential Control Processes*, The Annals of Mathematical Statistics 37, 1966 (not read;
unverified). -/
theorem imitation_of_mixture {ι : Type*} [Fintype ι] (M : MDP S A ℝ) (hM : M.Stochastic)
    (s₀ : S) {available : S → Set A} (π : ι → HistoryPolicy available) {w : ι → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (ν : ℕ → S → PMF A) :
    let q : ℕ → S → A → ℝ := fun t s a ↦ ∑ k, w k * pairLaw M hM (π k) s₀ t s a
    IsFlow M s₀ q ∧
    (∀ t s a, pairLaw M hM (imitation q ν) s₀ t s a = q t s a) ∧
    (∀ t, expectedReward M hM (imitation q ν) s₀ t =
      ∑ k, w k * expectedReward M hM (π k) s₀ t) ∧
    ∀ γ, 0 ≤ γ → γ < 1 → discountedValue M hM (imitation q ν) s₀ γ =
      ∑ k, w k * discountedValue M hM (π k) s₀ γ := by
  intro q
  have hflow : ∀ k, IsFlow M s₀ (pairLaw M hM (π k) s₀) := fun k ↦ isFlow_pairLaw M hM (π k) s₀
  have hq : IsFlow M s₀ q := by
    refine ⟨fun t s a ↦ sum_nonneg fun k _ ↦ mul_nonneg (hw0 k) ((hflow k).1 t s a),
      fun s ↦ ?_, fun t s' ↦ ?_⟩
    · simp only [q]
      rw [sum_comm]
      simp only [← mul_sum, (hflow _).2.1, ← sum_mul, hw1, one_mul]
    · simp only [q]
      rw [sum_comm]
      simp only [← mul_sum, (hflow _).2.2]
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [sum_comm]
      exact sum_congr rfl fun a _ ↦ sum_congr rfl fun k _ ↦ by ring
  have hpair := pairLaw_imitation_eq M hM s₀ hq ν
  have hE : ∀ t, expectedReward M hM (imitation q ν) s₀ t =
      ∑ k, w k * expectedReward M hM (π k) s₀ t := by
    intro t
    rw [expectedReward_eq]
    simp only [hpair, q, expectedReward_eq, mul_sum, sum_mul]
    symm
    rw [Finset.sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun k _ ↦ by ring
  refine ⟨hq, hpair, hE, fun γ hγ0 hγ1 ↦ ?_⟩
  -- Each discounted series converges, since the rewards are bounded.
  have hC : ∀ s a, |M.reward s a| ≤ ∑ s', ∑ a', |M.reward s' a'| := fun s a ↦
    (single_le_sum (f := fun a' ↦ |M.reward s a'|) (fun _ _ ↦ abs_nonneg _) (mem_univ a)).trans
      (single_le_sum (f := fun s' ↦ ∑ a', |M.reward s' a'|)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ s))
  have hsum : ∀ k, Summable fun t ↦ w k * (γ ^ t * expectedReward M hM (π k) s₀ t) := fun k ↦
    ((summable_abs_discountedReward M hM (π k) s₀ hγ0 hγ1 hC).of_abs).mul_left (w k)
  simp only [discountedValue, hE, mul_sum]
  have hswap := Summable.tsum_finsetSum (s := (univ : Finset ι))
    (f := fun k t ↦ γ ^ t * (w k * expectedReward M hM (π k) s₀ t))
    (fun k _ ↦ (hsum k).congr fun t ↦ by ring)
  rw [hswap]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun t ↦ by ring

/-- **For one state, two steps and two actions with rewards $0$ and $1$, the policy that draws its
first action with a fair coin and repeats it has the return $0$ or $2$ with probability $1/2$ each,
its memoryless imitation has the returns $0$, $1$, $2$ with probabilities $1/4$, $1/2$, $1/4$, the
variances are $1$ and $1/2$, and the larger of the returns of two independent episodes has the mean
$3/2$ for the policy and $11/8$ for its imitation.** The Markov decision process has one state, the
actions true and false with the rewards $1$ and $0$, and the transition probability $1$. The policy
$\pi$ plays each action with probability $1/2$ at time $0$, and at time $1$ the action it played at
time $0$. Let $\sigma$ be the memoryless imitation of its probabilities $P_t(s, a)$, with any
fallback laws, and let $R = r(a_0) + r(a_1)$ be the return of the first two steps. Then:

1. under $\pi$, $R$ is $0$, $1$, $2$ with probabilities $1/2$, $0$, $1/2$;
2. under $\sigma$, $R$ is $0$, $1$, $2$ with probabilities $1/4$, $1/2$, $1/4$;
3. $\mathbb E_\pi R = \mathbb E_\sigma R = 1$;
4. $\mathbb E_\pi (R - 1)^2 = 1$ and $\mathbb E_\sigma (R - 1)^2 = 1/2$;
5. for two independent episodes with the returns $R$ and $R'$, $\mathbb E_\pi \max(R, R') = 3/2$ and
   $\mathbb E_\sigma \max(R, R') = 11/8$.

Source: derived here. Background: C. Derman and R. E. Strauch, *A Note on Memoryless Rules for
Controlling Sequential Control Processes*, The Annals of Mathematical Statistics 37, 1966 (not read;
unverified). -/
theorem return_law_not_preserved (M : MDP Unit Bool ℝ) (hM : M.Stochastic)
    (hr : ∀ s a, M.reward s a = if a then 1 else 0)
    (π : HistoryPolicy (fun _ : Unit ↦ (Set.univ : Set Bool)))
    (h0 : ∀ s a, (π.actionLaw 0 s a).toReal = 1 / 2)
    (h1 : ∀ (h : History Unit Bool 1) a, (π.actionLaw 1 h a).toReal = if a = h.2.1 then 1 else 0)
    (ν : ℕ → Unit → PMF Bool) :
    let R : History Unit Bool 2 → ℝ := fun h ↦ M.reward h.1.1 h.1.2.1 + M.reward h.1.2.2 h.2.1
    let P : HistoryPolicy (fun _ : Unit ↦ (Set.univ : Set Bool)) → ℝ → ℝ := fun ρ v ↦
      ∑ h, (law M hM ρ () 2 h).toReal * if R h = v then 1 else 0
    let E : HistoryPolicy (fun _ : Unit ↦ (Set.univ : Set Bool)) → (ℝ → ℝ) → ℝ := fun ρ f ↦
      ∑ h, (law M hM ρ () 2 h).toReal * f (R h)
    let B : HistoryPolicy (fun _ : Unit ↦ (Set.univ : Set Bool)) → ℝ := fun ρ ↦
      ∑ h, ∑ h', (law M hM ρ () 2 h).toReal * (law M hM ρ () 2 h').toReal * max (R h) (R h')
    let π' := imitation (pairLaw M hM π ()) ν
    P π 0 = 1 / 2 ∧ P π 1 = 0 ∧ P π 2 = 1 / 2 ∧
    P π' 0 = 1 / 4 ∧ P π' 1 = 1 / 2 ∧ P π' 2 = 1 / 4 ∧
    E π id = 1 ∧ E π' id = 1 ∧ E π (fun x ↦ (x - 1) ^ 2) = 1 ∧
    E π' (fun x ↦ (x - 1) ^ 2) = 1 / 2 ∧ B π = 3 / 2 ∧ B π' = 11 / 8 := by
  intro R P E B π'
  have hP : ∀ s a s', M.prob s a s' = 1 := by
    intro s a s'
    have := hM.2 s a
    rwa [Fintype.sum_unique] at this
  -- Sums over the histories of one and two steps.
  have hsum1 : ∀ f : History Unit Bool 1 → ℝ, ∑ h, f h = ∑ a₀ : Bool, f ((), (a₀, ())) := by
    intro f
    change ∑ h : Unit × (Bool × Unit), f h = _
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, PUnit.default_eq_unit]
  have hsum2 : ∀ f : History Unit Bool 2 → ℝ,
      ∑ h, f h = ∑ a₀ : Bool, ∑ a₁ : Bool, f (((), (a₀, ())), (a₁, ())) := by
    intro f
    change ∑ h : (Unit × (Bool × Unit)) × (Bool × Unit), f h = _
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, PUnit.default_eq_unit]
  -- The law of two steps, through the action probabilities.
  have hlaw : ∀ (ρ : HistoryPolicy (fun _ : Unit ↦ (Set.univ : Set Bool))) (a₀ a₁ : Bool),
      (law M hM ρ () 2 (((), (a₀, ())), (a₁, ()))).toReal =
        (ρ.actionLaw 0 () a₀).toReal * (ρ.actionLaw 1 ((), (a₀, ())) a₁).toReal := by
    intro ρ a₀ a₁
    rw [law_toReal_apply_succ, law_toReal_apply_succ, law_zero_toReal, hP, hP]
    simp
  -- The pair law of the policy at the first two times.
  have hq0 : ∀ a, pairLaw M hM π () 0 () a = 1 / 2 := by
    intro a
    change ∑ x : Unit, (if x = () then _ else _) = _
    simp [law_zero_toReal M hM π () (), h0]
  have hq1 : ∀ a, pairLaw M hM π () 1 () a = 1 / 2 := by
    intro a
    simp only [pairLaw]
    rw [hsum1]
    have hl1 : ∀ a₀, (law M hM π () 1 ((), (a₀, ()))).toReal = 1 / 2 := fun a₀ ↦ by
      rw [law_toReal_apply_succ, law_zero_toReal, hP, h0]
      simp
    simp only [hl1, h1, Fintype.sum_bool]
    cases a <;> simp
  -- The imitation plays each action with probability one half at the first two times.
  have hflow := isFlow_pairLaw M hM π ()
  have hi0 : ∀ h a, (π'.actionLaw 0 h a).toReal = 1 / 2 := by
    intro h a
    rw [imitation_actionLaw hflow.1]
    simp only [History.last, hq0, Fintype.sum_bool]
    norm_num
  have hi1 : ∀ h a, (π'.actionLaw 1 h a).toReal = 1 / 2 := by
    intro h a
    rw [imitation_actionLaw hflow.1]
    simp only [History.last, hq1, Fintype.sum_bool]
    norm_num
  have hR : ∀ a₀ a₁ : Bool, R (((), (a₀, ())), (a₁, ())) =
      (if a₀ then 1 else 0) + (if a₁ then 1 else 0) := fun a₀ a₁ ↦ by
    simp only [R, hr]
  have hlπ : ∀ a₀ a₁, (law M hM π () 2 (((), (a₀, ())), (a₁, ()))).toReal =
      if a₁ = a₀ then 1 / 2 else 0 := fun a₀ a₁ ↦ by
    rw [hlaw, h0, h1]
    split_ifs <;> simp
  have hlπ' : ∀ a₀ a₁, (law M hM π' () 2 (((), (a₀, ())), (a₁, ()))).toReal = 1 / 4 :=
    fun a₀ a₁ ↦ by rw [hlaw, hi0, hi1]; norm_num
  simp only [P, E, B, hsum2, hlπ, hlπ', hR, Fintype.sum_bool]
  norm_num

end Cslib.Algorithms.Lean.MarkovDecision.MemorylessImitation
