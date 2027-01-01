/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.StochasticPolicy

/-!
# How wrong the rewards may be before the best policy changes

A learned reward is wrong by at most $\varepsilon$ at every state and action of a finite discounted
decision process. For which $\varepsilon \ge 0$ does a deterministic stationary policy stay optimal,
that is keep the optimal value in every state, for every reward within $\varepsilon$ at every state
and action, whatever the errors are? The answer compares $\varepsilon$ with the gaps
$V(s) - Q(s, a)$ of the other actions, which are differences of values and not of rewards, each
divided by a weight $N(s, a)$ between $2$ and $2/(1 - \gamma)$.

* `discountedVisits`: the discounted visits $R(t, j) = \sum_n \gamma^n P_\pi^n(t, j)$ to $j$ from
  $t$ under the policy.
* `errorWeight`: the weight
  $N(s, a) = 1 + \sum_j \lvert \gamma \sum_t P(s, a, t) R(t, j) - R(s, j) \rvert$.
* `optimal_for_close_rewards_iff`: for $\varepsilon \ge 0$ and $0 \le \gamma < 1$, the policy is
  optimal for every reward within $\varepsilon$ at every state and action exactly when
  $\varepsilon N(s, a)$ is at most the gap of every other action.
* `errorWeight_bounds`: for $0 \le \gamma < 1$, $2 \le N(s, a) \le 2/(1 - \gamma)$, with $N = 2$ for
  an action with the next-state law of the policy and $N = 2/(1 - \gamma)$ when the visits from $s$
  and after the action never meet.
* `optimal_for_close_rewards_of_gap`: for $0 \le \gamma < 1$, an error of at most $(1 - \gamma)/2$
  times every gap keeps the policy optimal, and an error $\varepsilon \ge 0$ above half of some gap
  can make it not optimal.
* `optimal_for_close_rewards_attained`: for $\varepsilon \ge 0$ and $0 \le \gamma < 1$, both
  constants are reached: the policy stays optimal exactly for errors of at most half of every gap
  when every action has the next-state law of the policy, and exactly for errors of at most
  $(1 - \gamma)/2$ times the smallest gap when this gap belongs to an action that leaves a state
  where the policy stays for another state where the policy stays.

**Reading.** An action with the same next-state law as the chosen one tolerates an error of half its
gap, whatever the horizon. When the futures differ, the tolerated error per step can be as small as
$(1 - \gamma)/2$ times the gap, because the error is made at every step. For instance, take two
states and two actions: at the first state the action of the policy stays there with reward
$1 - \gamma$ and the other action moves to the second state with reward $0$; the second state is
absorbing, with reward $0$ for the action of the policy and $-1$ for the other action. Every gap is
$1$ and the tolerated error is exactly $(1 - \gamma)/2$. Nothing is claimed for random errors, wrong
transitions, the loss once the policy does change, or stochastic policies.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.RewardError

open Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S]

/-- **Discounted visits under a deterministic policy.** Let $M$ be a Markov decision process with a
finite set $S$ of states, a finite nonempty set $A$ of actions, real rewards $r(s, a)$ and
transition probabilities $P(s, a, t) \ge 0$ with $\sum_{t} P(s, a, t) = 1$, let $0 \le \gamma < 1$
and let $\pi : S \to A$ be a deterministic stationary policy. For states $t$ and $j$, $R(t, j)$ is
the value at $t$, in the chain of states with transition probabilities
$P_\pi(x, u) = P(x, \pi(x), u)$, of the reward $1$ at $j$ and $0$ elsewhere, that is
$R(t, j) = \sum_{n \ge 0} \gamma^n P_\pi^n(t, j)$.

Source: introduced here. -/
noncomputable def discountedVisits (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (π : S → A) (t j : S) : ℝ :=
  chainValue (fun s s' ↦ M.prob s (π s) s')
    ⟨fun s s' ↦ hM.1 s (π s) s', fun s ↦ hM.2 s (π s)⟩ γ hγ0 hγ1 (indicatorReward j) t

/-- **Weight of the reward errors in the gap of an action.** Let $M$ be a Markov decision process
with a finite set $S$ of states, a finite nonempty set $A$ of actions, real rewards $r(s, a)$ and
transition probabilities $P(s, a, t) \ge 0$ with $\sum_{t} P(s, a, t) = 1$, let $0 \le \gamma < 1$
and let $\pi : S \to A$ be a deterministic stationary policy. With $R(t, j)$ the discounted visits
to $j$ from $t$ under $\pi$, the weight of a state $s$ and an action $a$ is
$$N(s, a) = 1 + \sum_j \Bigl\lvert \gamma \sum_t P(s, a, t) R(t, j) - R(s, j) \Bigr\rvert.$$

Source: introduced here. -/
noncomputable def errorWeight (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (π : S → A) (s : S) (a : A) : ℝ :=
  1 + ∑ j, |γ * ∑ t, M.prob s a t * discountedVisits M γ hM hγ0 hγ1 π t j -
    discountedVisits M γ hM hγ0 hγ1 π s j|

variable {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

/-! ### Optimality and the value of a policy as a sum over visits -/

omit [DecidableEq S] in
-- A policy is optimal exactly when no action beats it against its own value.
private theorem policyValue_eq_optimalValue_iff {N : MDP S A ℝ} (hN : N.Stochastic) (π : S → A) :
    policyValue N γ hN hγ0 hγ1 π = optimalValue N γ hN hγ0 hγ1 ↔
      ∀ s a, qValue N γ (policyValue N γ hN hγ0 hγ1 π) s a ≤ policyValue N γ hN hγ0 hγ1 π s := by
  constructor
  · intro h s a
    rw [h]
    calc qValue N γ (optimalValue N γ hN hγ0 hγ1) s a
        ≤ bellman N γ (optimalValue N γ hN hγ0 hγ1) s :=
          Finset.le_sup' (qValue N γ (optimalValue N γ hN hγ0 hγ1) s) (Finset.mem_univ a)
      _ = optimalValue N γ hN hγ0 hγ1 s := by rw [bellman_optimalValue hN hγ0 hγ1]
  · intro h
    refine eq_optimalValue_of_bellman_eq hN hγ0 hγ1 (funext fun s ↦ le_antisymm ?_ ?_)
    · exact Finset.sup'_le _ _ fun a _ ↦ h s a
    · have hfix := congrFun (policyBellman_policyValue hN hγ0 hγ1 π) s
      calc policyValue N γ hN hγ0 hγ1 π s
          = qValue N γ (policyValue N γ hN hγ0 hγ1 π) s (π s) := hfix.symm
        _ ≤ bellman N γ (policyValue N γ hN hγ0 hγ1 π) s :=
          Finset.le_sup' (qValue N γ (policyValue N γ hN hγ0 hγ1 π) s) (Finset.mem_univ _)

omit [Fintype A] [Nonempty A] in
-- The value of `π` for the reward `r` is the sum of `r(j, π j)` weighted by the visits to `j`.
private theorem policyValue_eq_sum (π : S → A) (r : S → A → ℝ) (s : S) :
    policyValue ⟨r, M.prob⟩ γ hM hγ0 hγ1 π s =
      ∑ j, r j (π j) * discountedVisits M γ hM hγ0 hγ1 π s j := by
  have hP : IsRowStochastic fun s s' ↦ M.prob s (π s) s' :=
    ⟨fun s s' ↦ hM.1 s (π s) s', fun s ↦ hM.2 s (π s)⟩
  have hV : policyValue ⟨r, M.prob⟩ γ hM hγ0 hγ1 π =
      chainValue (fun s s' ↦ M.prob s (π s) s') hP γ hγ0 hγ1 (fun j ↦ r j (π j)) := by
    refine eq_chainValue hP hγ0 hγ1 fun s ↦ ?_
    have h := congrFun (policyBellman_policyValue (M := ⟨r, M.prob⟩) hM hγ0 hγ1 π) s
    exact h.symm
  rw [hV, chainValue_eq_sum hP hγ0 hγ1]
  rfl

omit [Fintype A] [Nonempty A] in
-- The gap of the action `a` for the reward `r` is linear in `r`.
private theorem gap_eq (π : S → A) (r : S → A → ℝ) (s : S) (a : A) :
    policyValue ⟨r, M.prob⟩ γ hM hγ0 hγ1 π s -
        qValue ⟨r, M.prob⟩ γ (policyValue ⟨r, M.prob⟩ γ hM hγ0 hγ1 π) s a =
      -r s a - ∑ j, (γ * ∑ t, M.prob s a t * discountedVisits M γ hM hγ0 hγ1 π t j -
        discountedVisits M γ hM hγ0 hγ1 π s j) * r j (π j) := by
  simp only [qValue, policyValue_eq_sum hM hγ0 hγ1 π r]
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun x y ↦ γ * (M.prob s a y * discountedVisits M γ hM hγ0 hγ1 π y x) *
    r x (π x))]
  simp only [mul_comm, mul_left_comm, mul_assoc]
  ring

/-! ### The exact condition -/

/-- **For a finite discounted decision process with $0 \le \gamma < 1$, a deterministic stationary
policy $\pi$ and $\varepsilon \ge 0$, $\pi$ is optimal for every reward within $\varepsilon$ of $r$
at every state and action exactly when $\varepsilon N(s, a) \le V_r(s) - Q_r(s, a)$ for every state
$s$ and every action $a \ne \pi(s)$.** Let $M$ be a Markov decision process with a finite set $S$ of
states, a finite nonempty set $A$ of actions, real rewards $r(s, a)$ and transition probabilities
$P(s, a, t) \ge 0$ with $\sum_{t} P(s, a, t) = 1$, let $0 \le \gamma < 1$ and let $\pi : S \to A$ be
a deterministic stationary policy. For a reward $r'$ on $S \times A$, write $V_{r'}$ for the value
of $\pi$ for $r'$ and $Q_{r'}(s, a) = r'(s, a) + \gamma \sum_t P(s, a, t) V_{r'}(t)$, and say that
$\pi$ is optimal for $r'$ when $V_{r'}$ equals the optimal value for $r'$ in every state. Let
$R(t, j) = \sum_{n \ge 0} \gamma^n P_\pi^n(t, j)$, with $P_\pi(t, u) = P(t, \pi(t), u)$, be the
discounted visits to $j$ from $t$ under $\pi$, and
$N(s, a) = 1 + \sum_j \lvert \gamma \sum_t P(s, a, t) R(t, j) - R(s, j) \rvert$. Let
$\varepsilon \ge 0$. Then $\pi$ is optimal for every reward $r'$ with
$\lvert r'(s, a) - r(s, a) \rvert \le \varepsilon$ for all $s$ and $a$ if and only if
$$\varepsilon N(s, a) \le V_r(s) - Q_r(s, a)$$
for every state $s$ and every action $a \ne \pi(s)$.

Source: derived here. -/
theorem optimal_for_close_rewards_iff (π : S → A) {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ r : S → A → ℝ, (∀ s a, |r s a - M.reward s a| ≤ ε) →
      policyValue ⟨r, M.prob⟩ γ hM hγ0 hγ1 π = optimalValue ⟨r, M.prob⟩ γ hM hγ0 hγ1) ↔
    ∀ s a, a ≠ π s → ε * errorWeight M γ hM hγ0 hγ1 π s a ≤
      policyValue M γ hM hγ0 hγ1 π s - qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a := by
  classical
  set R := discountedVisits M γ hM hγ0 hγ1 π with hR
  -- `d s a j` is the weight of the error at `(j, π j)` in the gap of `a` at `s`
  set d : S → A → S → ℝ := fun s a j ↦ γ * ∑ t, M.prob s a t * R t j - R s j with hd
  have hgap : ∀ r s a, policyValue ⟨r, M.prob⟩ γ hM hγ0 hγ1 π s -
      qValue ⟨r, M.prob⟩ γ (policyValue ⟨r, M.prob⟩ γ hM hγ0 hγ1 π) s a =
        -r s a - ∑ j, d s a j * r j (π j) := fun r s a ↦ gap_eq hM hγ0 hγ1 π r s a
  have hN : ∀ s a, errorWeight M γ hM hγ0 hγ1 π s a = 1 + ∑ j, |d s a j| := fun _ _ ↦ rfl
  constructor
  · intro h s a ha
    by_contra hlt
    push Not at hlt
    -- push the gap of `a` at `s` down by `ε N(s, a)`
    let sg : S → ℝ := fun j ↦ if 0 ≤ d s a j then 1 else -1
    let r : S → A → ℝ := fun x b ↦ M.reward x b +
      (if x = s ∧ b = a then ε else if b = π x then ε * sg x else 0)
    have hr : ∀ x b, |r x b - M.reward x b| ≤ ε := by
      intro x b
      simp only [r, add_sub_cancel_left]
      split_ifs
      · rw [abs_of_nonneg hε]
      · rw [abs_mul, abs_of_nonneg hε]
        simp only [sg]
        split_ifs <;> simp
      · simp [hε]
    have hopt := (policyValue_eq_optimalValue_iff hγ0 hγ1 (N := ⟨r, M.prob⟩) hM π).1 (h r hr) s a
    have hg := hgap r s a
    have hg0 : policyValue M γ hM hγ0 hγ1 π s - qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a =
        -M.reward s a - ∑ j, d s a j * M.reward j (π j) := hgap M.reward s a
    have hsum : ∑ j, d s a j * r j (π j) =
        ∑ j, d s a j * M.reward j (π j) + ε * ∑ j, |d s a j| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : ¬ (j = s ∧ π j = a) := by
        rintro ⟨rfl, h'⟩
        exact ha h'.symm
      simp only [r, hj, ite_false, ite_true, sg]
      split_ifs with h0
      · rw [abs_of_nonneg h0]; ring
      · rw [abs_of_neg (lt_of_not_ge h0)]; ring
    have hrs : r s a = M.reward s a + ε := by simp [r]
    rw [hsum, hrs] at hg
    rw [hN] at hlt
    linarith
  · intro h r hr
    refine (policyValue_eq_optimalValue_iff hγ0 hγ1 (N := ⟨r, M.prob⟩) hM π).2 fun s a ↦ ?_
    by_cases ha : a = π s
    · subst ha
      have hfix := congrFun (policyBellman_policyValue (M := ⟨r, M.prob⟩) hM hγ0 hγ1 π) s
      exact hfix.le
    · have hg := hgap r s a
      have hg0 : policyValue M γ hM hγ0 hγ1 π s - qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a =
          -M.reward s a - ∑ j, d s a j * M.reward j (π j) := hgap M.reward s a
      have hcond := h s a ha
      rw [hN] at hcond
      -- the errors move the gap by at most `ε N(s, a)`
      have h1 : -(r s a - M.reward s a) ≥ -ε := by linarith [(abs_le.1 (hr s a)).2]
      have h2 : ∀ j, -(d s a j * (r j (π j) - M.reward j (π j))) ≥ -(ε * |d s a j|) := by
        intro j
        have := abs_mul (d s a j) (r j (π j) - M.reward j (π j))
        have h3 : |d s a j * (r j (π j) - M.reward j (π j))| ≤ |d s a j| * ε :=
          this ▸ mul_le_mul_of_nonneg_left (hr j (π j)) (abs_nonneg _)
        linarith [le_abs_self (d s a j * (r j (π j) - M.reward j (π j)))]
      have h4 : -∑ j, d s a j * (r j (π j) - M.reward j (π j)) ≥ -(ε * ∑ j, |d s a j|) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun j _ ↦ h2 j
      have h5 : ∑ j, d s a j * (r j (π j) - M.reward j (π j)) =
          ∑ j, d s a j * r j (π j) - ∑ j, d s a j * M.reward j (π j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h5] at h4
      have : 0 ≤ policyValue ⟨r, M.prob⟩ γ hM hγ0 hγ1 π s -
          qValue ⟨r, M.prob⟩ γ (policyValue ⟨r, M.prob⟩ γ hM hγ0 hγ1 π) s a := by
        rw [hg]
        nlinarith
      linarith

/-! ### The size of the weight -/

omit [Fintype A] [Nonempty A] in
-- The visits are nonnegative, their sum from any state is `1 / (1 - γ)`, and they satisfy the
-- recursion of the chain of `π`.
private theorem discountedVisits_props (π : S → A) :
    (∀ t j, 0 ≤ discountedVisits M γ hM hγ0 hγ1 π t j) ∧
    (∀ t, ∑ j, discountedVisits M γ hM hγ0 hγ1 π t j = 1 / (1 - γ)) ∧
    ∀ t j, discountedVisits M γ hM hγ0 hγ1 π t j = (if t = j then 1 else 0) +
      γ * ∑ u, M.prob t (π t) u * discountedVisits M γ hM hγ0 hγ1 π u j := by
  have hP : IsRowStochastic fun s s' ↦ M.prob s (π s) s' :=
    ⟨fun s s' ↦ hM.1 s (π s) s', fun s ↦ hM.2 s (π s)⟩
  refine ⟨fun t j ↦ ?_, fun t ↦ ?_, fun t j ↦ ?_⟩
  · refine chainValue_nonneg hP hγ0 hγ1 (fun u ↦ ?_) t
    simp only [indicatorReward]
    split_ifs <;> norm_num
  · have h := chainValue_eq_sum hP hγ0 hγ1 (fun _ ↦ (1 : ℝ)) t
    rw [chainValue_const hP hγ0 hγ1] at h
    simp only [one_mul] at h
    exact h.symm
  · exact chainValue_eq hP hγ0 hγ1 (indicatorReward j) t

omit [Fintype A] [Nonempty A] in
/-- **For a finite discounted decision process with $0 \le \gamma < 1$, a deterministic stationary
policy $\pi$, a state $s$ and an action $a$, the numbers
$d(j) = \gamma \sum_t P(s, a, t) R(t, j) - R(s, j)$ sum to $-1$ and $N(s, a)$ lies between $2$ and
$2/(1 - \gamma)$; it equals $2$ when $a$ has the next-state law of $\pi(s)$ and $2/(1 - \gamma)$
when no state has positive discounted visits both from $s$ under $\pi$ and from a state that $a$
reaches with positive probability.** Let $M$ be a Markov decision process with a finite set $S$ of
states, a finite nonempty set $A$ of actions, real rewards $r(s, a)$ and transition probabilities
$P(s, a, t) \ge 0$ with $\sum_{t} P(s, a, t) = 1$, let $0 \le \gamma < 1$ and let $\pi : S \to A$ be
a deterministic stationary policy. Let $R(t, j) = \sum_{n \ge 0} \gamma^n P_\pi^n(t, j)$, with
$P_\pi(t, u) = P(t, \pi(t), u)$, be the discounted visits to $j$ from $t$ under $\pi$, and
$N(s, a) = 1 + \sum_j \lvert \gamma \sum_t P(s, a, t) R(t, j) - R(s, j) \rvert$. Let $s$ be a state,
$a$ an action and $d(j) = \gamma \sum_t P(s, a, t) R(t, j) - R(s, j)$. Then:

1. $\sum_j d(j) = -1$;
2. $2 \le N(s, a) \le 2/(1 - \gamma)$;
3. if $P(s, a, t) = P(s, \pi(s), t)$ for every $t$, then $N(s, a) = 2$;
4. if $\bigl(\sum_t P(s, a, t) R(t, j)\bigr) R(s, j) = 0$ for every $j$, then
   $N(s, a) = 2/(1 - \gamma)$.

Source: derived here. -/
theorem errorWeight_bounds (π : S → A) (s : S) (a : A) :
    ∑ j, (γ * ∑ t, M.prob s a t * discountedVisits M γ hM hγ0 hγ1 π t j -
      discountedVisits M γ hM hγ0 hγ1 π s j) = -1 ∧
    2 ≤ errorWeight M γ hM hγ0 hγ1 π s a ∧
    errorWeight M γ hM hγ0 hγ1 π s a ≤ 2 / (1 - γ) ∧
    ((∀ t, M.prob s a t = M.prob s (π s) t) → errorWeight M γ hM hγ0 hγ1 π s a = 2) ∧
    ((∀ j, (∑ t, M.prob s a t * discountedVisits M γ hM hγ0 hγ1 π t j) *
        discountedVisits M γ hM hγ0 hγ1 π s j = 0) →
      errorWeight M γ hM hγ0 hγ1 π s a = 2 / (1 - γ)) := by
  obtain ⟨hnn, hsum, hrec⟩ := discountedVisits_props hM hγ0 hγ1 π
  set R := discountedVisits M γ hM hγ0 hγ1 π with hR
  have h1γ : 0 < 1 - γ := by linarith
  -- the visits after `a`: nonnegative, of total mass `1 / (1 - γ)`
  set x : S → ℝ := fun j ↦ ∑ t, M.prob s a t * R t j with hx
  have hxnn : ∀ j, 0 ≤ x j := fun j ↦
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hM.1 s a t) (hnn t j)
  have hxsum : ∑ j, x j = 1 / (1 - γ) := by
    simp only [hx]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hsum, ← Finset.sum_mul, hM.2 s a, one_mul]
  have hN : errorWeight M γ hM hγ0 hγ1 π s a = 1 + ∑ j, |γ * x j - R s j| := rfl
  have hd : ∑ j, (γ * x j - R s j) = -1 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hxsum, hsum]
    field_simp
    ring
  refine ⟨hd, ?_, ?_, fun hsame ↦ ?_, fun hdisj ↦ ?_⟩
  · have := Finset.abs_sum_le_sum_abs (fun j ↦ γ * x j - R s j) Finset.univ
    rw [hd, abs_neg, abs_one] at this
    rw [hN]
    linarith
  · have hle : ∑ j, |γ * x j - R s j| ≤ ∑ j, (γ * x j + R s j) :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [abs_le]
        constructor <;> nlinarith [hxnn j, hnn s j]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hxsum, hsum] at hle
    rw [hN, le_div_iff₀ h1γ]
    have : (1 + (γ * (1 / (1 - γ)) + 1 / (1 - γ))) * (1 - γ) = 2 := by
      field_simp
      ring
    nlinarith
  · -- the same law: the weight is `-1` at `s` and `0` elsewhere
    have hxR : ∀ j, γ * x j - R s j = -(if s = j then 1 else 0) := by
      intro j
      rw [hrec s j]
      simp only [hx, hsame]
      ring
    simp only [hN, hxR, abs_neg]
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [apply_ite (fun y : ℝ ↦ |y|)]]
    simp only [abs_one, abs_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    norm_num
  · -- disjoint visits: the absolute values add up
    have hab : ∀ j, |γ * x j - R s j| = γ * x j + R s j := by
      intro j
      rcases mul_eq_zero.1 (hdisj j) with h0 | h0
      · have : x j = 0 := h0
        rw [this, mul_zero, zero_sub, zero_add, abs_neg, abs_of_nonneg (hnn s j)]
      · rw [h0, sub_zero, add_zero, abs_of_nonneg (mul_nonneg hγ0 (hxnn j))]
    simp only [hN, hab]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hxsum, hsum]
    field_simp
    ring

/-! ### The smallest gap -/

omit [DecidableEq S] in
/-- **For a finite discounted decision process with $0 \le \gamma < 1$ and a deterministic
stationary policy $\pi$: if every gap $V_r(s) - Q_r(s, a)$ with $a \ne \pi(s)$ is at least $g$, then
$\pi$ is optimal for every reward within $(1 - \gamma) g / 2$ of $r$ at every state and action; and
for every $\varepsilon \ge 0$ above half of some gap, some reward within $\varepsilon$ of $r$ at
every state and action makes $\pi$ not optimal.** Let $M$ be a Markov decision process with a finite
set $S$ of states, a finite nonempty set $A$ of actions, real rewards $r(s, a)$ and transition
probabilities $P(s, a, t) \ge 0$ with $\sum_{t} P(s, a, t) = 1$, let $0 \le \gamma < 1$ and let
$\pi : S \to A$ be a deterministic stationary policy. For a reward $r'$ on $S \times A$, write
$V_{r'}$ for the value of $\pi$ for $r'$ and
$Q_{r'}(s, a) = r'(s, a) + \gamma \sum_t P(s, a, t) V_{r'}(t)$, and say that $\pi$ is optimal for
$r'$ when $V_{r'}$ equals the optimal value for $r'$ in every state. Then:

1. for every real $g$ with $g \le V_r(s) - Q_r(s, a)$ for all $s$ and all $a \ne \pi(s)$, $\pi$ is
   optimal for every reward $r'$ with $\lvert r'(s, a) - r(s, a) \rvert \le (1 - \gamma) g / 2$ for
   all $s$ and $a$;
2. for every state $s$, every action $a \ne \pi(s)$ and every $\varepsilon \ge 0$ with
   $V_r(s) - Q_r(s, a) < 2 \varepsilon$, there is a reward $r'$ with
   $\lvert r'(x, b) - r(x, b) \rvert \le \varepsilon$ for all $x$ and $b$ for which $\pi$ is not
   optimal.

Source: derived here. -/
theorem optimal_for_close_rewards_of_gap (π : S → A) :
    (∀ g : ℝ, (∀ s a, a ≠ π s →
        g ≤ policyValue M γ hM hγ0 hγ1 π s - qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a) →
      ∀ r : S → A → ℝ, (∀ s a, |r s a - M.reward s a| ≤ (1 - γ) * g / 2) →
        policyValue ⟨r, M.prob⟩ γ hM hγ0 hγ1 π = optimalValue ⟨r, M.prob⟩ γ hM hγ0 hγ1) ∧
    ∀ s a, a ≠ π s → ∀ ε, 0 ≤ ε →
      policyValue M γ hM hγ0 hγ1 π s - qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a < 2 * ε →
      ∃ r : S → A → ℝ, (∀ s a, |r s a - M.reward s a| ≤ ε) ∧
        policyValue ⟨r, M.prob⟩ γ hM hγ0 hγ1 π ≠ optimalValue ⟨r, M.prob⟩ γ hM hγ0 hγ1 := by
  classical
  have h1γ : 0 < 1 - γ := by linarith
  refine ⟨fun g hg r hr ↦ ?_, fun s a ha ε hε hlt ↦ ?_⟩
  · rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
    · exact funext fun s ↦ isEmptyElim s
    -- the radius `(1 - γ) g / 2` is nonnegative, since some reward lies within it
    have hε : 0 ≤ (1 - γ) * g / 2 :=
      (abs_nonneg _).trans (hr s₀ (Classical.arbitrary A))
    refine (optimal_for_close_rewards_iff hM hγ0 hγ1 π hε).2 (fun s a ha ↦ ?_) r hr
    have hN := (errorWeight_bounds hM hγ0 hγ1 π s a).2.2.1
    calc (1 - γ) * g / 2 * errorWeight M γ hM hγ0 hγ1 π s a
        ≤ (1 - γ) * g / 2 * (2 / (1 - γ)) := mul_le_mul_of_nonneg_left hN hε
      _ = g := by field_simp
      _ ≤ _ := hg s a ha
  · by_contra hno
    push Not at hno
    have h := (optimal_for_close_rewards_iff hM hγ0 hγ1 π hε).1 hno s a ha
    have hN := (errorWeight_bounds hM hγ0 hγ1 π s a).2.1
    nlinarith

/-! ### Both constants are reached -/

/-- **For a finite discounted decision process with $0 \le \gamma < 1$, a deterministic stationary
policy $\pi$ and $\varepsilon \ge 0$: when every action has the next-state law of the action of
$\pi$, $\pi$ is optimal for every reward within $\varepsilon$ of $r$ at every state and action
exactly when $2 \varepsilon$ is at most every gap; and when the action of $\pi$ stays at a state
$s$, an action $a$ moves from $s$ to another state $t$ at which the action of $\pi$ stays, and the
gap of $a$ at $s$ is the smallest gap, $\pi$ is optimal for every reward within $\varepsilon$
exactly when $\varepsilon$ is at most $(1 - \gamma)/2$ times this gap.** Let $M$ be a Markov
decision process with a finite set $S$ of states, a finite nonempty set $A$ of actions, real rewards
$r(s, a)$ and transition probabilities $P(s, a, t) \ge 0$ with $\sum_{t} P(s, a, t) = 1$, let
$0 \le \gamma < 1$ and let $\pi : S \to A$ be a deterministic stationary policy. For a reward $r'$
on $S \times A$, write $V_{r'}$ for the value of $\pi$ for $r'$ and
$Q_{r'}(s, a) = r'(s, a) + \gamma \sum_t P(s, a, t) V_{r'}(t)$, and say that $\pi$ is optimal for
$r'$ when $V_{r'}$ equals the optimal value for $r'$ in every state. Let
$R(t, j) = \sum_{n \ge 0} \gamma^n P_\pi^n(t, j)$, with $P_\pi(t, u) = P(t, \pi(t), u)$, be the
discounted visits to $j$ from $t$ under $\pi$, and
$N(s, a) = 1 + \sum_j \lvert \gamma \sum_t P(s, a, t) R(t, j) - R(s, j) \rvert$. Let
$\varepsilon \ge 0$, and say that $\pi$ is robust when it is optimal for every reward $r'$ with
$\lvert r'(x, b) - r(x, b) \rvert \le \varepsilon$ for all $x$ and $b$. Then:

1. if $P(x, b, u) = P(x, \pi(x), u)$ for all $x$, $b$ and $u$, then $\pi$ is robust if and only if
   $2 \varepsilon \le V_r(x) - Q_r(x, b)$ for all $x$ and all $b \ne \pi(x)$;
2. if $s \ne t$ are states and $a$ is an action such that $P(s, \pi(s), \cdot)$ is the point mass at
   $s$ and $P(s, a, \cdot)$ and $P(t, \pi(t), \cdot)$ are the point mass at $t$, then
   $N(s, a) = 2/(1 - \gamma)$; if moreover $V_r(s) - Q_r(s, a) \le V_r(x) - Q_r(x, b)$ for all $x$
   and all $b \ne \pi(x)$, then $\pi$ is robust if and only if
   $\varepsilon \le (1 - \gamma)(V_r(s) - Q_r(s, a))/2$.

Source: derived here. -/
theorem optimal_for_close_rewards_attained (π : S → A) {ε : ℝ} (hε : 0 ≤ ε) :
    ((∀ s a t, M.prob s a t = M.prob s (π s) t) →
      ((∀ r : S → A → ℝ, (∀ s a, |r s a - M.reward s a| ≤ ε) →
          policyValue ⟨r, M.prob⟩ γ hM hγ0 hγ1 π = optimalValue ⟨r, M.prob⟩ γ hM hγ0 hγ1) ↔
        ∀ s a, a ≠ π s → 2 * ε ≤
          policyValue M γ hM hγ0 hγ1 π s - qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a)) ∧
    ∀ s t a, s ≠ t → (∀ u, M.prob s (π s) u = if u = s then 1 else 0) →
      (∀ u, M.prob s a u = if u = t then 1 else 0) →
      (∀ u, M.prob t (π t) u = if u = t then 1 else 0) →
      errorWeight M γ hM hγ0 hγ1 π s a = 2 / (1 - γ) ∧
      ((∀ s' a', a' ≠ π s' →
          policyValue M γ hM hγ0 hγ1 π s - qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a ≤
            policyValue M γ hM hγ0 hγ1 π s' -
              qValue M γ (policyValue M γ hM hγ0 hγ1 π) s' a') →
        ((∀ r : S → A → ℝ, (∀ s a, |r s a - M.reward s a| ≤ ε) →
            policyValue ⟨r, M.prob⟩ γ hM hγ0 hγ1 π = optimalValue ⟨r, M.prob⟩ γ hM hγ0 hγ1) ↔
          ε ≤ (1 - γ) * (policyValue M γ hM hγ0 hγ1 π s -
            qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a) / 2)) := by
  have h1γ : 0 < 1 - γ := by linarith
  refine ⟨fun hsame ↦ ?_, fun s t a hst hs ha' ht ↦ ?_⟩
  · rw [optimal_for_close_rewards_iff hM hγ0 hγ1 π hε]
    refine forall_congr' fun s ↦ forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
    rw [(errorWeight_bounds hM hγ0 hγ1 π s a).2.2.2.1 (hsame s a), mul_comm]
  · -- `a` is not the action of `π`, since its next state differs
    have ha : a ≠ π s := by
      rintro rfl
      have h1 := hs s
      rw [ha' s] at h1
      simp [hst] at h1
    obtain ⟨-, -, hrec⟩ := discountedVisits_props hM hγ0 hγ1 π
    set R := discountedVisits M γ hM hγ0 hγ1 π with hR
    -- from an absorbing state `x` the visits are `1 / (1 - γ)` at `x` and `0` elsewhere
    have habs : ∀ x, (∀ u, M.prob x (π x) u = if u = x then 1 else 0) →
        ∀ j, R x j = (if x = j then 1 else 0) / (1 - γ) := by
      intro x hx j
      have h := hrec x j
      simp only [hx, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true] at h
      rw [eq_div_iff h1γ.ne']
      linarith
    have hNeq : errorWeight M γ hM hγ0 hγ1 π s a = 2 / (1 - γ) := by
      refine (errorWeight_bounds hM hγ0 hγ1 π s a).2.2.2.2 fun j ↦ ?_
      simp only [ha', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← hR, habs t ht j, habs s hs j]
      by_cases hj : s = j
      · subst hj
        simp [hst.symm]
      · simp [hj]
    refine ⟨hNeq, fun hmin ↦ ?_⟩
    constructor
    · intro h
      have := (optimal_for_close_rewards_iff hM hγ0 hγ1 π hε).1 h s a ha
      rw [hNeq] at this
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have h2 : ε * (2 / (1 - γ)) * (1 - γ) = ε * 2 := by field_simp
      nlinarith
    · intro hle r hr
      exact (optimal_for_close_rewards_of_gap hM hγ0 hγ1 π).1 _ hmin r
        fun x b ↦ (hr x b).trans hle

end Cslib.Algorithms.Lean.MarkovDecision.RewardError
