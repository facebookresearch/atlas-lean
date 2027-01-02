/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference

/-!
# Policies that differ at one state

For a finite discounted MDP, fix a stochastic policy `π` and a state `s₀`, and consider the
policies `π'` that agree with `π` at every state other than `s₀`. The difference `V^{π'} - V^π`
is the averaged advantage of `π'` at `s₀`, divided by a positive number that depends on `π'` only
through `π'(· | s₀)`, times the discounted number of visits `g` to `s₀` under `π`; so these values
lie on a line through `V^π`, and they are totally ordered. Over all such policies they fill the
segment between the values of two of them that play single actions at `s₀`, which bound all the
others at every state.

## Main statements

* `stochValue_sub_eq_div_mul_visits`: the line theorem.
* `image_stochValue_eq_segment`: the segment theorem.

## Implementation notes

By the performance difference identity `stochValue_sub_eq_mrpValue`, the difference
`V^{π'} - V^π` is the averaged advantage at `s₀` times the visits `g'` to `s₀` under `π'`. Off `s₀`,
`g'` solves the homogeneous Bellman equation of `π`, so `g' = θ g` with `θ = g'(s₀) / g(s₀)`, and
the equation of `g'` at `s₀` gives `θ (g(s₀) - γ ∑ a, π'(a | s₀) ∑ s', P(s₀, a, s') g(s')) = 1`.
The segment is reached by the intermediate value theorem along the mixtures of the two
extreme single-action policies, whose values move continuously with the mixing weight
(`tendsto_mrpValue_of_tendsto`).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Matrix Filter Topology StochasticPolicy Set Convexity

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

include hM hγ0 hγ1

/-! ### Visits to one state -/

-- The discounted number of visits to `s₀` is nonnegative.
private theorem visits_nonneg (ρ : StochasticPolicy S A) (s₀ s : S) :
    0 ≤ mrpValue (policyKernel M ρ) (policyKernel_mem hM ρ) hγ0 hγ1 (Pi.single s₀ 1) s :=
  mrpValue_nonneg (policyKernel_mem hM ρ) hγ0 hγ1 (Pi.single_nonneg.2 zero_le_one) s

-- The discounted number of visits to `s₀` from `s₀` is at least `1`.
private theorem one_le_visits (ρ : StochasticPolicy S A) (s₀ : S) :
    1 ≤ mrpValue (policyKernel M ρ) (policyKernel_mem hM ρ) hγ0 hγ1 (Pi.single s₀ 1) s₀ := by
  have h := mrpValue_eq (policyKernel_mem hM ρ) hγ0 hγ1 (Pi.single s₀ 1) s₀
  have hs : 0 ≤ γ * ∑ s', policyKernel M ρ s₀ s' *
      mrpValue (policyKernel M ρ) (policyKernel_mem hM ρ) hγ0 hγ1 (Pi.single s₀ 1) s' :=
    mul_nonneg hγ0 (sum_nonneg fun s' _ ↦ mul_nonneg
      (nonneg_of_mem_rowStochastic (policyKernel_mem hM ρ)) (visits_nonneg hM hγ0 hγ1 ρ s₀ s'))
  rw [Pi.single_eq_same] at h
  linarith

-- A function that solves the homogeneous Bellman equation of `ρ` off `s₀` is a multiple of the
-- visits to `s₀`.
private theorem eq_div_mul_visits (ρ : StochasticPolicy S A) (s₀ : S) {h : S → ℝ}
    (hh : ∀ s, s ≠ s₀ → h s = γ * ∑ s', policyKernel M ρ s s' * h s') (s : S) :
    h s = h s₀ / mrpValue (policyKernel M ρ) (policyKernel_mem hM ρ) hγ0 hγ1 (Pi.single s₀ 1) s₀ *
      mrpValue (policyKernel M ρ) (policyKernel_mem hM ρ) hγ0 hγ1 (Pi.single s₀ 1) s := by
  have hc : h = mrpValue (policyKernel M ρ) (policyKernel_mem hM ρ) hγ0 hγ1
      ((h s₀ - γ * ∑ s', policyKernel M ρ s₀ s' * h s') • Pi.single s₀ 1) := by
    refine eq_mrpValue (policyKernel_mem hM ρ) hγ0 hγ1 fun s ↦ ?_
    by_cases hs : s = s₀
    · subst hs
      simp
    · rw [hh s hs]
      simp [hs]
  have hg : ∀ s, h s = (h s₀ - γ * ∑ s', policyKernel M ρ s₀ s' * h s') *
      mrpValue (policyKernel M ρ) (policyKernel_mem hM ρ) hγ0 hγ1 (Pi.single s₀ 1) s := by
    intro s
    conv_lhs => rw [hc]
    rw [mrpValue_smul, Pi.smul_apply, smul_eq_mul]
  have hg0 := lt_of_lt_of_le one_pos (one_le_visits hM hγ0 hγ1 ρ s₀)
  obtain ⟨c, hc'⟩ : ∃ c, ∀ s, h s = c *
      mrpValue (policyKernel M ρ) (policyKernel_mem hM ρ) hγ0 hγ1 (Pi.single s₀ 1) s := ⟨_, hg⟩
  rw [hc' s, hc' s₀, mul_div_cancel_right₀ _ hg0.ne']

/-! ### Value differences -/

-- The averaged advantage written with action values.
private theorem sum_prob_mul_advantage_eq_qValue (ρ π' : StochasticPolicy S A) (s : S) :
    ∑ a, π'.prob s a * advantage hM hγ0 hγ1 ρ s a =
      ∑ a, π'.prob s a * qValue M γ (stochValue M γ hM hγ0 hγ1 ρ) s a -
        stochValue M γ hM hγ0 hγ1 ρ s := by
  simp only [advantage, stochQValue, mul_sub, sum_sub_distrib, ← sum_mul, π'.sum_prob, one_mul]

-- If `π'` agrees with `ρ` off `s₀`, then `V^{π'} - V^ρ` is the averaged advantage of `π'` over
-- `ρ` at `s₀` times the visits to `s₀` under `π'`.
private theorem stochValue_sub_eq_of_agree {ρ π' : StochasticPolicy S A} {s₀ : S}
    (hagree : ∀ s, s ≠ s₀ → ∀ a, π'.prob s a = ρ.prob s a) (s : S) :
    stochValue M γ hM hγ0 hγ1 π' s - stochValue M γ hM hγ0 hγ1 ρ s =
      (∑ a, π'.prob s₀ a * advantage hM hγ0 hγ1 ρ s₀ a) *
        mrpValue (policyKernel M π') (policyKernel_mem hM π') hγ0 hγ1 (Pi.single s₀ 1) s := by
  have h := congrFun (stochValue_sub_eq_mrpValue hM hγ0 hγ1 ρ π') s
  rw [Pi.sub_apply] at h
  have hr : (fun s ↦ ∑ a, π'.prob s a * advantage hM hγ0 hγ1 ρ s a) =
      (∑ a, π'.prob s₀ a * advantage hM hγ0 hγ1 ρ s₀ a) • Pi.single s₀ 1 := by
    funext s
    by_cases hs : s = s₀
    · subst hs
      simp
    · rw [Pi.smul_apply, Pi.single_eq_of_ne hs, smul_zero,
        sum_congr rfl fun a _ ↦ by rw [hagree s hs a]]
      exact sum_prob_mul_advantage hM hγ0 hγ1 ρ s
  rw [h, hr, mrpValue_smul, Pi.smul_apply, smul_eq_mul]

-- If `π'` agrees with `ρ` off `s₀`, then `V^{π'} - V^ρ` is a multiple of the visits to `s₀`
-- under `ρ`.
private theorem stochValue_sub_eq_div_mul {ρ π' : StochasticPolicy S A} {s₀ : S}
    (hagree : ∀ s, s ≠ s₀ → ∀ a, π'.prob s a = ρ.prob s a) (s : S) :
    stochValue M γ hM hγ0 hγ1 π' s - stochValue M γ hM hγ0 hγ1 ρ s =
      (stochValue M γ hM hγ0 hγ1 π' s₀ - stochValue M γ hM hγ0 hγ1 ρ s₀) /
        mrpValue (policyKernel M ρ) (policyKernel_mem hM ρ) hγ0 hγ1 (Pi.single s₀ 1) s₀ *
        mrpValue (policyKernel M ρ) (policyKernel_mem hM ρ) hγ0 hγ1 (Pi.single s₀ 1) s := by
  refine eq_div_mul_visits hM hγ0 hγ1 ρ s₀
    (h := fun s ↦ stochValue M γ hM hγ0 hγ1 π' s - stochValue M γ hM hγ0 hγ1 ρ s)
    (fun s hs ↦ ?_) s
  have h1 := mrpValue_eq (policyKernel_mem hM π') hγ0 hγ1 (policyReward M π') s
  have h2 := mrpValue_eq (policyKernel_mem hM ρ) hγ0 hγ1 (policyReward M ρ) s
  have hr : policyReward M π' s = policyReward M ρ s := by
    simp only [policyReward, hagree s hs]
  have hk : ∀ s', policyKernel M π' s s' = policyKernel M ρ s s' := fun s' ↦ by
    simp only [policyKernel, hagree s hs]
  simp only [hk, hr] at h1
  unfold stochValue
  simp only [mul_sub, sum_sub_distrib]
  linear_combination h1 - h2

-- If `π'` agrees with `ρ` off `s₀`, the visits to `s₀` under `π'` are those under `ρ` divided by
-- `g(s₀) - γ ∑ a, π'(a | s₀) ∑ s', P(s₀, a, s') g(s')`, which is positive, where `g` are the visits
-- to `s₀` under `ρ`.
private theorem visits_eq_div_of_agree {ρ π' : StochasticPolicy S A} {s₀ : S}
    (hagree : ∀ s, s ≠ s₀ → ∀ a, π'.prob s a = ρ.prob s a) :
    0 < mrpValue (policyKernel M ρ) (policyKernel_mem hM ρ) hγ0 hγ1 (Pi.single s₀ 1) s₀ -
        γ * ∑ a, π'.prob s₀ a * ∑ s', M.prob s₀ a s' *
          mrpValue (policyKernel M ρ) (policyKernel_mem hM ρ) hγ0 hγ1 (Pi.single s₀ 1) s' ∧
      ∀ s, mrpValue (policyKernel M π') (policyKernel_mem hM π') hγ0 hγ1 (Pi.single s₀ 1) s =
        mrpValue (policyKernel M ρ) (policyKernel_mem hM ρ) hγ0 hγ1 (Pi.single s₀ 1) s /
          (mrpValue (policyKernel M ρ) (policyKernel_mem hM ρ) hγ0 hγ1 (Pi.single s₀ 1) s₀ -
            γ * ∑ a, π'.prob s₀ a * ∑ s', M.prob s₀ a s' *
              mrpValue (policyKernel M ρ) (policyKernel_mem hM ρ) hγ0 hγ1 (Pi.single s₀ 1) s') := by
  have hg0 := lt_of_lt_of_le one_pos (one_le_visits hM hγ0 hγ1 ρ s₀)
  have hg'0 := lt_of_lt_of_le one_pos (one_le_visits hM hγ0 hγ1 π' s₀)
  have hk : ∀ s, s ≠ s₀ → ∀ s', policyKernel M π' s s' = policyKernel M ρ s s' :=
    fun s hs s' ↦ by simp only [policyKernel, hagree s hs]
  -- Off `s₀`, the visits under `π'` solve the homogeneous equation of `ρ`.
  have hline := eq_div_mul_visits hM hγ0 hγ1 ρ s₀
    (h := mrpValue (policyKernel M π') (policyKernel_mem hM π') hγ0 hγ1 (Pi.single s₀ 1))
    (fun s hs ↦ by
      have h := mrpValue_eq (policyKernel_mem hM π') hγ0 hγ1 (Pi.single s₀ 1) s
      rw [Pi.single_eq_of_ne hs, zero_add] at h
      rw [h]
      exact congrArg (γ * ·) (sum_congr rfl fun s' _ ↦ by rw [hk s hs s']))
  have hsum : ∀ f : S → ℝ, ∑ s', policyKernel M π' s₀ s' * f s' =
      ∑ a, π'.prob s₀ a * ∑ s', M.prob s₀ a s' * f s' := fun f ↦ by
    simp only [policyKernel, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have h0 := mrpValue_eq (policyKernel_mem hM π') hγ0 hγ1 (Pi.single s₀ 1) s₀
  rw [Pi.single_eq_same, hsum] at h0
  generalize mrpValue (policyKernel M π') (policyKernel_mem hM π') hγ0 hγ1 (Pi.single s₀ 1) = g'
    at *
  generalize mrpValue (policyKernel M ρ) (policyKernel_mem hM ρ) hγ0 hγ1 (Pi.single s₀ 1) = g at *
  set θ := g' s₀ / g s₀ with hθ
  have hθ0 : 0 < θ := div_pos hg'0 hg0
  have hinner : ∑ a, π'.prob s₀ a * ∑ s', M.prob s₀ a s' * g' s' =
      θ * ∑ a, π'.prob s₀ a * ∑ s', M.prob s₀ a s' * g s' := by
    simp only [hline, mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have hg's₀ : g' s₀ = θ * g s₀ := by rw [hθ, div_mul_cancel₀ _ hg0.ne']
  -- The equation of the visits under `π'` at `s₀` gives `θ D = 1`.
  have hθD : θ * (g s₀ - γ * ∑ a, π'.prob s₀ a * ∑ s', M.prob s₀ a s' * g s') = 1 := by
    rw [hinner] at h0
    linear_combination h0 - hg's₀
  have hD : 0 < g s₀ - γ * ∑ a, π'.prob s₀ a * ∑ s', M.prob s₀ a s' * g s' := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos hθ0.le (le_of_not_gt hneg)
    linarith
  refine ⟨hD, fun s ↦ ?_⟩
  rw [hline s, eq_div_iff hD.ne']
  linear_combination g s * hθD

/-- **Policies that differ at one state have values on a line.** Let a Markov decision process
have finitely many states, a finite set $\mathcal{A}$ of actions, real rewards $r(s, a)$ and
transition probabilities $P(s' \mid s, a)$, and let $0 \le \gamma < 1$. For a stochastic policy
$\pi$, which gives each state $s$ a probability vector $\pi(\cdot \mid s)$ on the actions, let
$V^\pi$ be its value, the unique solution of
$V^\pi(s) = \sum_a \pi(a \mid s)\, Q^\pi(s, a)$ with
$Q^\pi(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, V^\pi(s')$, and let
$P^\pi(s, s') = \sum_a \pi(a \mid s)\, P(s' \mid s, a)$. Fix a policy $\pi$ and a state $s_0$, and
let $g$ be the discounted number of visits to $s_0$ under $\pi$: the unique solution of
$g(s) = 1_{s_0}(s) + \gamma \sum_{s'} P^\pi(s, s')\, g(s')$, where $1_{s_0}(s)$ is $1$ for
$s = s_0$ and $0$ otherwise. Then:

1. $g(s) \ge 0$ for every state $s$, and $g(s_0) \ge 1$;
2. for every policy $\pi'$ with $\pi'(a \mid s) = \pi(a \mid s)$ for every action $a$ and every
   state $s \ne s_0$, the number
   $D = g(s_0) - \gamma \sum_a \pi'(a \mid s_0) \sum_{s'} P(s' \mid s_0, a)\, g(s')$ is positive and
   $$V^{\pi'}(s) - V^\pi(s) = \frac{\sum_a \pi'(a \mid s_0)\, Q^\pi(s_0, a) - V^\pi(s_0)}{D}\,
     g(s)$$
   for every state $s$: the difference $V^{\pi'} - V^\pi$ is a multiple of $g$ that depends on
   $\pi'$ only through $\pi'(\cdot \mid s_0)$, with the sign of the averaged advantage
   $\sum_a \pi'(a \mid s_0) Q^\pi(s_0, a) - V^\pi(s_0)$;
3. for any two such policies $\pi_1$ and $\pi_2$, either $V^{\pi_1}(s) \le V^{\pi_2}(s)$ for every
   state $s$, or $V^{\pi_2}(s) \le V^{\pi_1}(s)$ for every state $s$.

Source: derived here. Background: R. Dadashi, A. Ali Taïga, N. Le Roux, D. Schuurmans and
M. G. Bellemare, *The Value Function Polytope in Reinforcement Learning*, arXiv:1901.11524, 2019
(not read; unverified). -/
theorem stochValue_sub_eq_div_mul_visits (π : StochasticPolicy S A) (s₀ : S) :
    let g := mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1 (Pi.single s₀ 1)
    ((∀ s, 0 ≤ g s) ∧ 1 ≤ g s₀ ∧
      ∀ s, g s = (Pi.single s₀ (1 : ℝ) : S → ℝ) s + γ * ∑ s', policyKernel M π s s' * g s') ∧
    (∀ π' : StochasticPolicy S A, (∀ s, s ≠ s₀ → ∀ a, π'.prob s a = π.prob s a) →
      0 < g s₀ - γ * ∑ a, π'.prob s₀ a * ∑ s', M.prob s₀ a s' * g s' ∧
      ∀ s, stochValue M γ hM hγ0 hγ1 π' s - stochValue M γ hM hγ0 hγ1 π s =
        (∑ a, π'.prob s₀ a * qValue M γ (stochValue M γ hM hγ0 hγ1 π) s₀ a -
          stochValue M γ hM hγ0 hγ1 π s₀) /
          (g s₀ - γ * ∑ a, π'.prob s₀ a * ∑ s', M.prob s₀ a s' * g s') * g s) ∧
    ∀ π₁ π₂ : StochasticPolicy S A, (∀ s, s ≠ s₀ → ∀ a, π₁.prob s a = π.prob s a) →
      (∀ s, s ≠ s₀ → ∀ a, π₂.prob s a = π.prob s a) →
      stochValue M γ hM hγ0 hγ1 π₁ ≤ stochValue M γ hM hγ0 hγ1 π₂ ∨
        stochValue M γ hM hγ0 hγ1 π₂ ≤ stochValue M γ hM hγ0 hγ1 π₁ := by
  intro g
  refine ⟨⟨visits_nonneg hM hγ0 hγ1 π s₀, one_le_visits hM hγ0 hγ1 π s₀,
    mrpValue_eq (policyKernel_mem hM π) hγ0 hγ1 _⟩, fun π' hπ' ↦ ?_, fun π₁ π₂ h₁ h₂ ↦ ?_⟩
  · obtain ⟨hD, hvis⟩ := visits_eq_div_of_agree hM hγ0 hγ1 hπ'
    refine ⟨hD, fun s ↦ ?_⟩
    rw [stochValue_sub_eq_of_agree hM hγ0 hγ1 hπ' s, hvis s, sum_prob_mul_advantage_eq_qValue]
    ring
  · have h₂₁ : ∀ s, s ≠ s₀ → ∀ a, π₂.prob s a = π₁.prob s a := fun s hs a ↦ by
      rw [h₂ s hs a, h₁ s hs a]
    have hline := stochValue_sub_eq_div_mul hM hγ0 hγ1 h₂₁
    have hg0 := lt_of_lt_of_le one_pos (one_le_visits hM hγ0 hγ1 π₁ s₀)
    rcases le_total 0 (stochValue M γ hM hγ0 hγ1 π₂ s₀ - stochValue M γ hM hγ0 hγ1 π₁ s₀) with
      hc | hc
    · refine Or.inl fun s ↦ ?_
      have := hline s
      have := mul_nonneg (div_nonneg hc hg0.le) (visits_nonneg hM hγ0 hγ1 π₁ s₀ s)
      linarith
    · refine Or.inr fun s ↦ ?_
      have := hline s
      have := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hc hg0.le)
        (visits_nonneg hM hγ0 hγ1 π₁ s₀ s)
      linarith

/-! ### The segment -/

omit [Fintype S] [Fintype A] hM hγ0 hγ1 in
-- The policy that plays `a` at `s₀` and follows `π` elsewhere.
private theorem update_single_prob [DecidableEq A] (π : StochasticPolicy S A) (s₀ : S) (a : A)
    (s : S) (b : A) : prob (Function.update π s₀ (StdSimplex.single a)) s b =
      if s = s₀ then (if b = a then 1 else 0) else π.prob s b := by
  by_cases hs : s = s₀
  · subst hs
    simp [prob, StdSimplex.single, Finsupp.single_apply, eq_comm]
  · simp [prob, hs]

-- Relative to the policy that plays `u` at `s₀`, the averaged advantage at `s₀` of a policy that
-- agrees with `π` off `s₀` has the sign of the change of the value at `s₀`, and the advantage of
-- each action `a` has the sign of the change made by playing `a` at `s₀`.
private theorem sign_facts (π : StochasticPolicy S A) (s₀ : S) (u : A)
    {π' : StochasticPolicy S A} (hπ' : ∀ s, s ≠ s₀ → ∀ a, π'.prob s a = π.prob s a) :
    (stochValue M γ hM hγ0 hγ1 π' s₀ -
        stochValue M γ hM hγ0 hγ1 (Function.update π s₀ (StdSimplex.single u)) s₀ =
      (∑ a, π'.prob s₀ a *
        advantage hM hγ0 hγ1 (Function.update π s₀ (StdSimplex.single u)) s₀ a) *
        mrpValue (policyKernel M π') (policyKernel_mem hM π') hγ0 hγ1 (Pi.single s₀ 1) s₀) ∧
    ∀ a, ∃ G > 0,
      stochValue M γ hM hγ0 hγ1 (Function.update π s₀ (StdSimplex.single a)) s₀ -
        stochValue M γ hM hγ0 hγ1 (Function.update π s₀ (StdSimplex.single u)) s₀ =
      advantage hM hγ0 hγ1 (Function.update π s₀ (StdSimplex.single u)) s₀ a * G := by
  classical
  set ρ : StochasticPolicy S A := Function.update π s₀ (StdSimplex.single u)
  have hagree : ∀ b : A, ∀ s, s ≠ s₀ → ∀ a,
      prob (Function.update π s₀ (StdSimplex.single b)) s a = ρ.prob s a := fun b s hs a ↦ by
    simp only [ρ, update_single_prob, hs, ↓reduceIte]
  have hπρ : ∀ s, s ≠ s₀ → ∀ a, π'.prob s a = ρ.prob s a := fun s hs a ↦ by
    simp only [hπ' s hs a, ρ, update_single_prob, hs, ↓reduceIte]
  refine ⟨stochValue_sub_eq_of_agree hM hγ0 hγ1 hπρ s₀, fun a ↦ ⟨_,
    lt_of_lt_of_le one_pos (one_le_visits hM hγ0 hγ1
      (Function.update π s₀ (StdSimplex.single a)) s₀), ?_⟩⟩
  have h := stochValue_sub_eq_of_agree hM hγ0 hγ1 (hagree a) s₀
  simp only [update_single_prob, ↓reduceIte, ite_mul, one_mul, zero_mul, sum_ite_eq',
    Finset.mem_univ] at h
  exact h

/-- **Policies that differ at one state have values on a segment.** Let a Markov decision process
have finitely many states, a finite set $\mathcal{A}$ of actions, real rewards $r(s, a)$ and
transition probabilities $P(s' \mid s, a)$, and let $0 \le \gamma < 1$. For a
stochastic policy $\pi$, which gives each state $s$ a probability vector $\pi(\cdot \mid s)$ on
the actions, let $V^\pi$ be its value, the unique solution of
$V^\pi(s) = \sum_a \pi(a \mid s) \bigl(r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\,
V^\pi(s')\bigr)$. Fix a policy $\pi$ and a state $s_0$, let $\mathcal{P}$ be the set of
policies $\pi'$ with $\pi'(a \mid s) = \pi(a \mid s)$ for every action $a$ and every state
$s \ne s_0$, and for an action $a$ let $\pi_a \in \mathcal{P}$ be the policy that plays $a$ with
probability $1$ at $s_0$ and agrees with $\pi$ elsewhere. Then there are two actions $\ell$ and
$u$ such that:

1. $V^{\pi_\ell}(s) \le V^{\pi'}(s) \le V^{\pi_u}(s)$ for every policy $\pi' \in \mathcal{P}$
   and every state $s$;
2. the set $\{V^{\pi'} : \pi' \in \mathcal{P}\}$ of value functions is the segment
   $\{(1 - t) V^{\pi_\ell} + t V^{\pi_u} : 0 \le t \le 1\}$.

Source: derived here. Background: R. Dadashi, A. Ali Taïga, N. Le Roux, D. Schuurmans and
M. G. Bellemare, *The Value Function Polytope in Reinforcement Learning*, arXiv:1901.11524, 2019
(not read; unverified). -/
theorem image_stochValue_eq_segment (π : StochasticPolicy S A) (s₀ : S) :
    ∃ ℓ u : A,
      (∀ π' : StochasticPolicy S A, (∀ s, s ≠ s₀ → ∀ a, π'.prob s a = π.prob s a) →
        stochValue M γ hM hγ0 hγ1 (Function.update π s₀ (StdSimplex.single ℓ)) ≤
            stochValue M γ hM hγ0 hγ1 π' ∧
          stochValue M γ hM hγ0 hγ1 π' ≤
            stochValue M γ hM hγ0 hγ1 (Function.update π s₀ (StdSimplex.single u))) ∧
      (fun π' ↦ stochValue M γ hM hγ0 hγ1 π') ''
          {π' : StochasticPolicy S A | ∀ s, s ≠ s₀ → ∀ a, π'.prob s a = π.prob s a} =
        segment ℝ (stochValue M γ hM hγ0 hγ1 (Function.update π s₀ (StdSimplex.single ℓ)))
          (stochValue M γ hM hγ0 hγ1 (Function.update π s₀ (StdSimplex.single u))) := by
  classical
  have : Nonempty A := (π s₀).nonempty
  set pol : A → StochasticPolicy S A := fun a ↦ Function.update π s₀ (StdSimplex.single a)
  set V := stochValue M γ hM hγ0 hγ1
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image univ (fun a ↦ V (pol a) s₀) univ_nonempty
  obtain ⟨ℓ, -, hℓ⟩ := Finset.exists_min_image univ (fun a ↦ V (pol a) s₀) univ_nonempty
  refine ⟨ℓ, u, ?_⟩
  have hpolagree : ∀ a, ∀ s, s ≠ s₀ → ∀ b, (pol a).prob s b = π.prob s b := fun a s hs b ↦ by
    simp only [pol, update_single_prob, hs, ↓reduceIte]
  -- Upper and lower bounds at `s₀`.
  have hup : ∀ π' : StochasticPolicy S A, (∀ s, s ≠ s₀ → ∀ a, π'.prob s a = π.prob s a) →
      V π' s₀ ≤ V (pol u) s₀ := by
    intro π' hπ'
    obtain ⟨h, hadv⟩ := sign_facts hM hγ0 hγ1 π s₀ u hπ'
    have hle : ∀ a, advantage hM hγ0 hγ1 (pol u) s₀ a ≤ 0 := fun a ↦ by
      obtain ⟨G, hG, hGa⟩ := hadv a
      by_contra hpos
      have := mul_pos (lt_of_not_ge hpos) hG
      linarith [hu a (mem_univ a)]
    have hs : ∑ a, π'.prob s₀ a * advantage hM hγ0 hγ1 (pol u) s₀ a ≤ 0 :=
      sum_nonpos fun a _ ↦ mul_nonpos_of_nonneg_of_nonpos (π'.prob_nonneg s₀ a) (hle a)
    have := mul_nonpos_of_nonpos_of_nonneg hs (visits_nonneg hM hγ0 hγ1 π' s₀ s₀)
    linarith
  have hlow : ∀ π' : StochasticPolicy S A, (∀ s, s ≠ s₀ → ∀ a, π'.prob s a = π.prob s a) →
      V (pol ℓ) s₀ ≤ V π' s₀ := by
    intro π' hπ'
    obtain ⟨h, hadv⟩ := sign_facts hM hγ0 hγ1 π s₀ ℓ hπ'
    have hge : ∀ a, 0 ≤ advantage hM hγ0 hγ1 (pol ℓ) s₀ a := fun a ↦ by
      obtain ⟨G, hG, hGa⟩ := hadv a
      by_contra hneg
      have := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hG
      linarith [hℓ a (mem_univ a)]
    have hs : 0 ≤ ∑ a, π'.prob s₀ a * advantage hM hγ0 hγ1 (pol ℓ) s₀ a :=
      sum_nonneg fun a _ ↦ mul_nonneg (π'.prob_nonneg s₀ a) (hge a)
    have := mul_nonneg hs (visits_nonneg hM hγ0 hγ1 π' s₀ s₀)
    linarith
  -- Every value is determined by its value at `s₀`.
  set g := mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1 (Pi.single s₀ 1)
  have hg0 : 0 < g s₀ := lt_of_lt_of_le one_pos (one_le_visits hM hγ0 hγ1 π s₀)
  have hline : ∀ π' : StochasticPolicy S A, (∀ s, s ≠ s₀ → ∀ a, π'.prob s a = π.prob s a) →
      ∀ s, V π' s = V π s + (V π' s₀ - V π s₀) / g s₀ * g s := fun π' hπ' s ↦ by
    have := stochValue_sub_eq_div_mul hM hγ0 hγ1 hπ' s
    linarith
  -- The bounds at every state.
  have hbounds : ∀ π' : StochasticPolicy S A, (∀ s, s ≠ s₀ → ∀ a, π'.prob s a = π.prob s a) →
      V (pol ℓ) ≤ V π' ∧ V π' ≤ V (pol u) := fun π' hπ' ↦ by
    have hgs := visits_nonneg hM hγ0 hγ1 π s₀
    refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
    · rw [hline (pol ℓ) (hpolagree ℓ) s, hline π' hπ' s]
      have h := mul_nonneg (div_nonneg (sub_nonneg.2 (hlow π' hπ')) hg0.le) (hgs s)
      have e : (V π' s₀ - V π s₀) / g s₀ * g s - (V (pol ℓ) s₀ - V π s₀) / g s₀ * g s =
          (V π' s₀ - V (pol ℓ) s₀) / g s₀ * g s := by ring
      linarith
    · rw [hline (pol u) (hpolagree u) s, hline π' hπ' s]
      have h := mul_nonneg (div_nonneg (sub_nonneg.2 (hup π' hπ')) hg0.le) (hgs s)
      have e : (V (pol u) s₀ - V π s₀) / g s₀ * g s - (V π' s₀ - V π s₀) / g s₀ * g s =
          (V (pol u) s₀ - V π' s₀) / g s₀ * g s := by ring
      linarith
  refine ⟨hbounds, ?_⟩
  -- The mixtures of the two extreme policies.
  have hmixagree : ∀ t : Icc (0 : ℝ) 1, ∀ s, s ≠ s₀ → ∀ a,
      (mix t.1 t.2.1 t.2.2 (pol ℓ) (pol u)).prob s a = π.prob s a := fun t s hs a ↦ by
    rw [mix_prob, hpolagree ℓ s hs, hpolagree u s hs]
    ring
  have hmixℓ : ∀ t : Icc (0 : ℝ) 1, ∀ s, s ≠ s₀ → ∀ a,
      (mix t.1 t.2.1 t.2.2 (pol ℓ) (pol u)).prob s a = (pol ℓ).prob s a := fun t s hs a ↦ by
    rw [hmixagree t s hs a, hpolagree ℓ s hs]
  have hF : ∀ t : Icc (0 : ℝ) 1, V (mix t.1 t.2.1 t.2.2 (pol ℓ) (pol u)) s₀ =
      V (pol ℓ) s₀ + t.1 * (∑ a, (pol u).prob s₀ a * advantage hM hγ0 hγ1 (pol ℓ) s₀ a) *
        mrpValue (policyKernel M (mix t.1 t.2.1 t.2.2 (pol ℓ) (pol u))) (policyKernel_mem hM _)
          hγ0 hγ1 (Pi.single s₀ 1) s₀ := fun t ↦ by
    have h := stochValue_sub_eq_of_agree hM hγ0 hγ1 (hmixℓ t) s₀
    rw [sum_mix_prob_mul_advantage] at h
    linarith
  have hcont : Continuous fun t : Icc (0 : ℝ) 1 ↦ V (mix t.1 t.2.1 t.2.2 (pol ℓ) (pol u)) s₀ := by
    have hG : Continuous fun t : Icc (0 : ℝ) 1 ↦
        mrpValue (policyKernel M (mix t.1 t.2.1 t.2.2 (pol ℓ) (pol u))) (policyKernel_mem hM _)
          hγ0 hγ1 (Pi.single s₀ 1) s₀ := by
      rw [continuous_iff_continuousAt]
      intro t₀
      refine tendsto_mrpValue_of_tendsto (fun t ↦ policyKernel_mem hM _) (policyKernel_mem hM _)
        hγ0 hγ1 (fun s s' ↦ ?_) _ s₀
      simp only [policyKernel_mix]
      exact (by fun_prop : Continuous fun t : Icc (0 : ℝ) 1 ↦
        (1 - (t : ℝ)) * policyKernel M (pol ℓ) s s' + t * policyKernel M (pol u) s s').tendsto t₀
    rw [funext hF]
    exact continuous_const.add ((continuous_subtype_val.mul continuous_const).mul hG)
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hivt := intermediate_value_univ (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)
    ⟨1, zero_le_one, le_rfl⟩ hcont
  have hF0 : V (mix 0 le_rfl zero_le_one (pol ℓ) (pol u)) s₀ = V (pol ℓ) s₀ := by
    rw [hF ⟨0, le_rfl, zero_le_one⟩]
    simp
  have hmix1 : mix 1 zero_le_one le_rfl (pol ℓ) (pol u) = pol u :=
    funext fun s ↦ StdSimplex.ext (by simp [mix])
  have hF1 : V (mix 1 zero_le_one le_rfl (pol ℓ) (pol u)) s₀ = V (pol u) s₀ := by rw [hmix1]
  ext w
  constructor
  · rintro ⟨π', hπ', rfl⟩
    rw [segment_eq_image']
    have h1 := hlow π' hπ'
    have h2 := hup π' hπ'
    rcases eq_or_lt_of_le (h1.trans h2) with heq | hlt
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hx : V π' s₀ = V (pol ℓ) s₀ := le_antisymm (heq ▸ h2) h1
      funext s
      simp only [zero_smul, add_zero]
      rw [hline (pol ℓ) (hpolagree ℓ) s, hline π' hπ' s, hx]
    · refine ⟨(V π' s₀ - V (pol ℓ) s₀) / (V (pol u) s₀ - V (pol ℓ) s₀),
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      have hne : V (pol u) s₀ - V (pol ℓ) s₀ ≠ 0 := by linarith
      funext s
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [hline (pol ℓ) (hpolagree ℓ) s, hline (pol u) (hpolagree u) s, hline π' hπ' s]
      field_simp
      ring
  · intro hw
    rw [segment_eq_image'] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    have hle : V (pol ℓ) s₀ ≤ V (pol u) s₀ := hlow (pol u) (hpolagree u)
    obtain ⟨τ, hτ⟩ := hivt (show V (pol ℓ) s₀ + t * (V (pol u) s₀ - V (pol ℓ) s₀) ∈
        Icc (V (mix 0 le_rfl zero_le_one (pol ℓ) (pol u)) s₀)
          (V (mix 1 zero_le_one le_rfl (pol ℓ) (pol u)) s₀) by
      rw [hF0, hF1]
      constructor <;> nlinarith [ht.1, ht.2])
    refine ⟨mix τ.1 τ.2.1 τ.2.2 (pol ℓ) (pol u), hmixagree τ, ?_⟩
    simp only at hτ
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [hline _ (hmixagree τ) s, hτ, hline (pol ℓ) (hpolagree ℓ) s, hline (pol u) (hpolagree u) s]
    field_simp
    ring

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
