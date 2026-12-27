/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.DiscountedLP
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# A policy that covers every policy

Before any reward is known, an agent collects data with one policy. Later any policy may have to be
judged from these data, and at each state $s$ this costs the factor $d^\pi(s)/d(s)$, where $d^\pi$
and $d$ are the discounted visits of the judged policy and of the collecting one. Which policy
visits the states well enough for all others? A natural choice is the policy whose visit law has
the greatest entropy. It can fail badly; a policy with the greatest product of the visits does not.
The process is a finite Markov decision process with a discount $0 \le \gamma < 1$ and nonnegative
start weights, and the policies are stationary and randomized.

## Results

* `stateVisits`: the discounted visit $d^\pi(s)$ of a state, the sum over the actions of the
  discounted state–action occupancy.
* `covering_policy`: with at least one action, some policy $\pi^*$ maximizes $\prod_s d^\pi(s)$,
  and it visits every state if some policy does; a policy $\pi^*$ that visits every state maximizes
  the product exactly when $\sum_s d^\pi(s)/d^{\pi^*}(s) \le S$ for every policy $\pi$, with $S$
  the number of states; then $d^\pi(s) \le S\, d^{\pi^*}(s)$ for every policy and every state. No
  policy has a smaller bound for this sum, since it is $S$ for the policy itself.
* `rareStateMDP`: a process with $S = m + 3$ states, in which the state $b$ is reached only through
  an action that leads to it with probability $1/(2k)$.
* `maxEntropy_misses_rare_state`: in that process, for $0 < \gamma < 1$, the visit law of every
  policy in closed form, and every policy of greatest entropy of the visit law takes the action that
  can reach $b$ with probability at most $k/m^k$, so that it visits $b$ at most $k/m^k$ times as
  much as the policy that always takes that action.

In the example, for $k \ge 1$, the policy that always takes the action towards the rare state $b$
visits $b$ at least $m^k/k$ times as much as every policy of greatest entropy, and by the first
theorem at most $S = m + 3$ times as much as a policy of greatest product. The same proof gives the
factor $S$ times the number of actions for the visits of state–action pairs (not formalized).
Nothing is claimed on how to find such a policy without knowing the process, or on sampling errors.

## Implementation notes

The occupancies of the policies are the feasible flows of `DiscountedLP.DualFeasible`, a compact
convex set: `DiscountedLP.dualFeasible_occupancy_div` and `DiscountedLP.occupancy_div_eq_of_factor`,
with any row where a state has no mass. The maximizer is found on the flows, and the equivalence
moves from the maximizing flow towards another one. The product is used rather than the sum of
logarithms, so that a zero visit plays no role. The visit law of the example comes from an explicit
flow, and the entropy is compared with the mean value theorem.

## References

* J. Kiefer and J. Wolfowitz, *The equivalence of two extremum problems*, Canadian Journal of
  Mathematics 12, 1960, 363–366 (not read; unverified)
* E. Hazan, S. Kakade, K. Singh and A. Van Soest, *Provably Efficient Maximum Entropy Exploration*,
  ICML 2019 (not read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.CoveringPolicy

open Finset Filter Topology DiscountedLP
open Real (negMulLog log exp)

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- **Discounted visits of a state.** Let $M$ be a Markov decision process with finitely many states
and actions and transition probabilities $P(s, a, s')$, let $0 \le \gamma < 1$ be a discount, $\mu$
start weights on the states and $\pi$ a stationary randomized policy, which takes the action $a$ in
the state $s$ with probability $\pi(a \mid s)$. The discounted visit of a state $s$ is

$$d^\pi(s) = (1-\gamma) \sum_{n \ge 0} \gamma^n \sum_{s_0} \mu(s_0) P_\pi(S_n = s \mid S_0 = s_0),$$

the sum over the actions of the discounted state–action occupancy. When $\mu$ is a probability law,
so is $d^\pi$.

Source: introduced here. -/
noncomputable def stateVisits (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (μ : S → ℝ) (π : S → A → ℝ) (hπ : IsRowStochastic π) (s : S) : ℝ :=
  ∑ a, occupancy M γ hM hγ0 hγ1 π hπ μ (s, a)

omit [DecidableEq S] in
-- If the products of the factors `v s + t (v' s - v s)`, for `0 ≤ t ≤ 1`, are largest at `t = 0`
-- and `v` is positive, then the sum of the ratios `v' s / v s` is at most the number of factors.
private theorem sum_div_le_card_of_max {v v' : S → ℝ} (hv : ∀ s, 0 < v s)
    (hmax : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∏ s, (v s + t * (v' s - v s)) ≤ ∏ s, v s) :
    ∑ s, v' s / v s ≤ Fintype.card S := by
  classical
  by_contra hlt
  push Not at hlt
  set G : ℝ → ℝ := fun t => ∏ s, (v s + t * (v' s - v s)) with hG
  have hder : HasDerivAt G (∑ s, (∏ j ∈ univ.erase s, (v j + 0 * (v' j - v j))) •
      (1 * (v' s - v s))) 0 :=
    HasDerivAt.fun_finsetProd fun s _ => ((hasDerivAt_id' 0).mul_const _).const_add _
  have hD : 0 < ∑ s, (∏ j ∈ univ.erase s, (v j + 0 * (v' j - v j))) • (1 * (v' s - v s)) := by
    have he : ∀ s, (∏ j ∈ univ.erase s, (v j + 0 * (v' j - v j))) • (1 * (v' s - v s)) =
        (∏ j, v j) * (v' s / v s - 1) := by
      intro s
      have hm := mul_prod_erase univ v (mem_univ s)
      simp only [zero_mul, add_zero, one_mul, smul_eq_mul]
      rw [← hm]
      field_simp [(hv s).ne']
    rw [sum_congr rfl fun s _ => he s, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
      nsmul_eq_mul, mul_one]
    exact mul_pos (prod_pos fun s _ => hv s) (sub_pos.mpr hlt)
  have hslope := hder.tendsto_slope_zero_right
  obtain ⟨t, ht, htI⟩ := ((hslope.eventually (lt_mem_nhds hD)).and
    (Ioo_mem_nhdsGT zero_lt_one)).exists
  simp only [zero_add, smul_eq_mul] at ht
  have hG0 : G 0 = ∏ s, v s := by simp [hG]
  have hpos : 0 < G t - G 0 := by
    have := mul_pos htI.1 ht
    rwa [← mul_assoc, mul_inv_cancel₀ htI.1.ne', one_mul] at this
  have := hmax t htI.1.le htI.2.le
  rw [← hG0] at this
  linarith

omit [DecidableEq S] in
-- If the ratios `v' s / v s` of nonnegative numbers to positive ones sum to at most their
-- number, then the product of the `v'` is at most that of the `v`.
private theorem prod_le_prod_of_sum_div_le {v v' : S → ℝ} (hv : ∀ s, 0 < v s)
    (hv' : ∀ s, 0 ≤ v' s) (h : ∑ s, v' s / v s ≤ Fintype.card S) : ∏ s, v' s ≤ ∏ s, v s := by
  by_cases h0 : ∃ s, v' s = 0
  · obtain ⟨s, hs⟩ := h0
    rw [prod_eq_zero (mem_univ s) hs]
    exact prod_nonneg fun s _ => (hv s).le
  push Not at h0
  have hz : ∀ s, 0 < v' s / v s := fun s => div_pos ((hv' s).lt_of_ne (h0 s).symm) (hv s)
  have hlog : Real.log (∏ s, v' s / v s) ≤ 0 := by
    rw [Real.log_prod fun s _ => (hz s).ne']
    calc ∑ s, Real.log (v' s / v s) ≤ ∑ s, (v' s / v s - 1) :=
          sum_le_sum fun s _ => Real.log_le_sub_one_of_pos (hz s)
      _ ≤ 0 := by
          rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
          linarith
  have hle := (Real.log_nonpos_iff (prod_nonneg fun s _ => (hz s).le)).1 hlog
  have heq : ∏ s, v' s = (∏ s, v' s / v s) * ∏ s, v s := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun s _ => by field_simp [(hv s).ne']
  rw [heq]
  exact mul_le_of_le_one_left (prod_nonneg fun s _ => (hv s).le) hle

-- Visits are nonnegative for nonnegative initial weights.
private theorem stateVisits_nonneg {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) {π : S → A → ℝ} (hπ : IsRowStochastic π)
    (s : S) : 0 ≤ stateVisits M γ hM hγ0 hγ1 μ π hπ s :=
  sum_nonneg fun a _ => occupancy_nonneg hM hγ0 hγ1 hπ hμ (s, a)

omit [DecidableEq S] in
-- A convex combination of two feasible flows is a feasible flow.
private theorem dualFeasible_mix {M : MDP S A ℝ} {γ : ℝ} {μ : S → ℝ} {d d' : S × A → ℝ}
    (hd : DualFeasible M γ μ d) (hd' : DualFeasible M γ μ d') {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : DualFeasible M γ μ (fun p => (1 - t) * d p + t * d' p) := by
  refine ⟨fun p => add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hd.1 p))
    (mul_nonneg ht0 (hd'.1 p)), fun s => ?_⟩
  have h1 := hd.2 s
  have h2 := hd'.2 s
  simp only [mul_add, sum_add_distrib, ← mul_sum, mul_left_comm _ (1 - t), mul_left_comm _ t]
  linear_combination (1 - t) * h1 + t * h2

-- Every feasible flow is `1 / (1 - γ)` times the occupancy of the policy whose rows are those
-- of the flow divided by their sums, with the rows of `π₀` where a row sum is zero.
private theorem exists_policy_of_dualFeasible {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {μ : S → ℝ} {d : S × A → ℝ} (hd : DualFeasible M γ μ d)
    {π₀ : S → A → ℝ} (hπ₀ : IsRowStochastic π₀) :
    ∃ (π : S → A → ℝ) (hπ : IsRowStochastic π),
      ∀ s, stateVisits M γ hM hγ0 hγ1 μ π hπ s = (1 - γ) * ∑ a, d (s, a) := by
  classical
  let x : S → ℝ := fun s => ∑ b, d (s, b)
  let π : S → A → ℝ := fun s a => if x s = 0 then π₀ s a else d (s, a) / x s
  have hx0 : ∀ s, 0 ≤ x s := fun s => sum_nonneg fun b _ => hd.1 _
  have hπ : IsRowStochastic π := by
    refine ⟨fun s a => ?_, fun s => ?_⟩
    · by_cases h : x s = 0
      · simp only [π, h, ↓reduceIte]; exact hπ₀.1 s a
      · simp only [π, h, ↓reduceIte]; exact div_nonneg (hd.1 _) (hx0 s)
    · by_cases h : x s = 0
      · simp only [π, h, ↓reduceIte]; exact hπ₀.2 s
      · simp only [π, h, ↓reduceIte, div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ h
  have hfac : ∀ s a, d (s, a) = x s * π s a := by
    intro s a
    by_cases h : x s = 0
    · have hz : d (s, a) = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun b _ => hd.1 (s, b))).1 h a (mem_univ a)
      simp [h, hz]
    · simp only [π, h, ↓reduceIte]
      field_simp
  refine ⟨π, hπ, fun s => ?_⟩
  have h := occupancy_div_eq_of_factor hM hγ0 hγ1 hπ hd x hfac
  have h1 : (1 - γ) ≠ 0 := sub_ne_zero.mpr hγ1.ne'
  rw [stateVisits, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← h (s, a)]
  field_simp

/-- **For nonnegative start weights and at least one action, some policy maximizes the product of
the discounted visits of the states, and it visits every state if some policy does; a policy that
visits every state maximizes this product exactly when, for every policy, the sum over the states
of the ratios of the visits is at most the number $|S|$ of states, and then every policy visits
each state at most $|S|$ times as much as this one.** Let $M$ be a Markov decision process with a
finite set $S$ of states, a finite set of actions and transition probabilities, let
$0 \le \gamma < 1$ be a discount and $\mu \ge 0$ start weights. For a stationary randomized policy
$\pi$ let $d^\pi(s)$ be the discounted visit of the state $s$. Then:

1. if there is an action, some policy $\pi^*$ maximizes $\prod_{s} d^\pi(s)$ over all policies
   $\pi$, and if some policy $\pi_1$ has $d^{\pi_1}(s) > 0$ for every state $s$, then
   $d^{\pi^*}(s) > 0$ for every state $s$;
2. a policy $\pi^*$ with $d^{\pi^*}(s) > 0$ for every state $s$ maximizes $\prod_s d^\pi(s)$ if and
   only if $\sum_s d^\pi(s)/d^{\pi^*}(s) \le |S|$ for every policy $\pi$;
3. if such a policy $\pi^*$ maximizes the product, then $d^\pi(s) \le |S|\, d^{\pi^*}(s)$ for every
   policy $\pi$ and every state $s$.

Source: derived here. Background: J. Kiefer and J. Wolfowitz, *The equivalence of two extremum
problems*, Canadian Journal of Mathematics 12, 1960, 363–366 (not read; unverified); E. Hazan, S.
Kakade, K. Singh and A. Van Soest, *Provably Efficient Maximum Entropy Exploration*, ICML 2019 (not
read; unverified). -/
theorem covering_policy {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) :
    (Nonempty A → ∃ (π : S → A → ℝ) (hπ : IsRowStochastic π),
      (∀ π' (hπ' : IsRowStochastic π'), ∏ s, stateVisits M γ hM hγ0 hγ1 μ π' hπ' s ≤
        ∏ s, stateVisits M γ hM hγ0 hγ1 μ π hπ s) ∧
      ((∃ (π₁ : S → A → ℝ) (hπ₁ : IsRowStochastic π₁),
          ∀ s, 0 < stateVisits M γ hM hγ0 hγ1 μ π₁ hπ₁ s) →
        ∀ s, 0 < stateVisits M γ hM hγ0 hγ1 μ π hπ s)) ∧
    (∀ π (hπ : IsRowStochastic π), (∀ s, 0 < stateVisits M γ hM hγ0 hγ1 μ π hπ s) →
      ((∀ π' (hπ' : IsRowStochastic π'), ∏ s, stateVisits M γ hM hγ0 hγ1 μ π' hπ' s ≤
          ∏ s, stateVisits M γ hM hγ0 hγ1 μ π hπ s) ↔
        ∀ π' (hπ' : IsRowStochastic π'), ∑ s, stateVisits M γ hM hγ0 hγ1 μ π' hπ' s /
          stateVisits M γ hM hγ0 hγ1 μ π hπ s ≤ Fintype.card S)) ∧
    (∀ π (hπ : IsRowStochastic π), (∀ s, 0 < stateVisits M γ hM hγ0 hγ1 μ π hπ s) →
      (∀ π' (hπ' : IsRowStochastic π'), ∏ s, stateVisits M γ hM hγ0 hγ1 μ π' hπ' s ≤
          ∏ s, stateVisits M γ hM hγ0 hγ1 μ π hπ s) →
      ∀ π' (hπ' : IsRowStochastic π') s, stateVisits M γ hM hγ0 hγ1 μ π' hπ' s ≤
        Fintype.card S * stateVisits M γ hM hγ0 hγ1 μ π hπ s) := by
  classical
  -- the visits of a policy are `1 - γ` times the row sums of its feasible flow
  have hflow : ∀ (π : S → A → ℝ) (hπ : IsRowStochastic π) s,
      stateVisits M γ hM hγ0 hγ1 μ π hπ s =
        (1 - γ) * ∑ a, occupancy M γ hM hγ0 hγ1 π hπ μ (s, a) / (1 - γ) := by
    intro π hπ s
    have h1 : (1 - γ) ≠ 0 := sub_ne_zero.mpr hγ1.ne'
    rw [stateVisits, mul_sum]
    exact sum_congr rfl fun a _ => by field_simp
  -- moving from one policy towards another along their flows
  have hmix : ∀ (π : S → A → ℝ) (hπ : IsRowStochastic π) (π' : S → A → ℝ)
      (hπ' : IsRowStochastic π') (t : ℝ), 0 ≤ t → t ≤ 1 →
      ∃ (ρ : S → A → ℝ) (hρ : IsRowStochastic ρ), ∀ s, stateVisits M γ hM hγ0 hγ1 μ ρ hρ s =
        stateVisits M γ hM hγ0 hγ1 μ π hπ s + t * (stateVisits M γ hM hγ0 hγ1 μ π' hπ' s -
          stateVisits M γ hM hγ0 hγ1 μ π hπ s) := by
    intro π hπ π' hπ' t ht0 ht1
    have hd := dualFeasible_occupancy_div hM hγ0 hγ1 hπ hμ
    have hd' := dualFeasible_occupancy_div hM hγ0 hγ1 hπ' hμ
    obtain ⟨ρ, hρ, hv⟩ := exists_policy_of_dualFeasible hM hγ0 hγ1
      (dualFeasible_mix hd hd' ht0 ht1) hπ
    refine ⟨ρ, hρ, fun s => ?_⟩
    rw [hv, hflow π hπ, hflow π' hπ', sum_add_distrib, ← mul_sum, ← mul_sum]
    ring
  refine ⟨fun hA => ?_, fun π hπ hpos => ⟨fun hmax π' hπ' => ?_, fun h π' hπ' => ?_⟩,
    fun π hπ hpos hmax π' hπ' s => ?_⟩
  · -- (i) a maximizer over the compact set of feasible flows
    obtain ⟨π₀, hπ₀⟩ : ∃ π₀ : S → A → ℝ, IsRowStochastic π₀ :=
      ⟨detPolicy fun _ => Classical.arbitrary A, isRowStochastic_detPolicy _⟩
    set K : Set (S × A → ℝ) := {d | DualFeasible M γ μ d} with hKdef
    have hKc : IsCompact K := by
      refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · have hK : K = (⋂ p, {d : S × A → ℝ | 0 ≤ d p}) ∩
            ⋂ t, {d | (∑ a, d (t, a)) - γ * ∑ p, M.prob p.1 p.2 t * d p = μ t} := by
          ext d
          simp [K, DualFeasible, Set.mem_iInter]
        rw [hK]
        exact (isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)).inter
          (isClosed_iInter fun t => isClosed_eq (by fun_prop) continuous_const)
      · refine isBounded_iff_forall_norm_le.2 ⟨(∑ s, μ s) / (1 - γ), fun d hd => ?_⟩
        have hR : ∑ p, d p = (∑ s, μ s) / (1 - γ) := hd.total_mass hM hγ1
        refine (pi_norm_le_iff_of_nonneg (hR ▸ sum_nonneg fun p _ => hd.1 p)).2 fun p => ?_
        rw [Real.norm_of_nonneg (hd.1 p), ← hR]
        exact single_le_sum (fun q _ => hd.1 q) (mem_univ p)
    have hKne : K.Nonempty := ⟨_, dualFeasible_occupancy_div hM hγ0 hγ1 hπ₀ hμ⟩
    obtain ⟨d₀, hd₀, hmax⟩ := hKc.exists_isMaxOn hKne
      (f := fun d : S × A → ℝ => ∏ s, ∑ a, d (s, a)) (by fun_prop)
    obtain ⟨π, hπ, hv⟩ := exists_policy_of_dualFeasible hM hγ0 hγ1 hd₀ hπ₀
    have hle : ∀ (π' : S → A → ℝ) (hπ' : IsRowStochastic π'),
        ∏ s, stateVisits M γ hM hγ0 hγ1 μ π' hπ' s ≤ ∏ s, stateVisits M γ hM hγ0 hγ1 μ π hπ s := by
      intro π' hπ'
      simp only [hflow π' hπ', hv, prod_mul_distrib]
      exact mul_le_mul_of_nonneg_left
        (hmax (dualFeasible_occupancy_div hM hγ0 hγ1 hπ' hμ))
        (prod_nonneg fun _ _ => sub_nonneg.mpr hγ1.le)
    refine ⟨π, hπ, hle, fun ⟨π₁, hπ₁, h₁⟩ s => ?_⟩
    refine lt_of_le_of_ne (stateVisits_nonneg hM hγ0 hγ1 hμ hπ s) fun h0 => ?_
    have := (prod_pos fun s _ => h₁ s).trans_le (hle π₁ hπ₁)
    rw [prod_eq_zero (mem_univ s) h0.symm] at this
    exact lt_irrefl 0 this
  · -- (ii), the bound from the maximum
    exact sum_div_le_card_of_max hpos
      fun t ht0 ht1 => by
        obtain ⟨ρ, hρ, hv⟩ := hmix π hπ π' hπ' t ht0 ht1
        simpa only [hv] using hmax ρ hρ
  · -- (ii), the maximum from the bound
    exact prod_le_prod_of_sum_div_le hpos (stateVisits_nonneg hM hγ0 hγ1 hμ hπ') (h π' hπ')
  · -- (iii)
    have hsum := sum_div_le_card_of_max hpos
      fun t ht0 ht1 => by
        obtain ⟨ρ, hρ, hv⟩ := hmix π hπ π' hπ' t ht0 ht1
        simpa only [hv] using hmax ρ hρ
    have hterm := (single_le_sum (fun s _ => div_nonneg
      (stateVisits_nonneg hM hγ0 hγ1 hμ hπ' s) (hpos s).le) (mem_univ s)).trans hsum
    exact (div_le_iff₀ (hpos s)).1 hterm

/-- **A process with a rare state.** For natural numbers $m$ and $k$, this Markov decision process
has $S = m + 3$ states, a start state, a state $c$, a state $b$ and $m$ other states, and two
actions. From the start, the first action leads to $c$ with probability $1/2$ and to each of the $m$
other states with probability $1/(2m)$; the second action leads to $b$ with probability $q = 1/(2k)$
and to $c$ with probability $1 - q$. Every state other than the start is absorbing, whatever the
action, and every reward is $0$. With $u/0 = 0$, for $k = 0$ the state $b$ is never reached, and the
transitions are probabilities when $m \ge 1$.

Source: introduced here. -/
noncomputable def rareStateMDP (m k : ℕ) : MDP (Fin 3 ⊕ Fin m) (Fin 2) ℝ where
  reward _ _ := 0
  prob s a s' :=
    if s = Sum.inl 0 then
      (if a = 0 then Sum.elim ![0, 1 / 2, 0] (fun _ => 1 / (2 * m)) s'
        else Sum.elim ![0, 1 - 1 / (2 * k), 1 / (2 * k)] (fun _ => 0) s')
    else if s' = s then 1 else 0

-- The probability `1 / (2 k)` is at most `1 / 2`, with `1 / 0 = 0`.
private theorem half_le_one_sub_inv_two_mul (k : ℕ) : (1 : ℝ) / (2 * k) ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

-- The transitions of the example are probabilities.
theorem rareStateMDP_stochastic {m k : ℕ} (hm : 1 ≤ m) : (rareStateMDP m k).Stochastic := by
  have hq := half_le_one_sub_inv_two_mul k
  have hq' : (k : ℝ)⁻¹ * 2⁻¹ ≤ 1 / 2 := by rw [← mul_inv_rev, ← one_div]; exact hq
  have hq0 : (0 : ℝ) ≤ 1 / (2 * k) := by positivity
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  refine ⟨fun s a t => ?_, fun s a => ?_⟩
  · by_cases hs : s = Sum.inl 0
    · subst hs
      rcases t with t | t
      · fin_cases a <;> fin_cases t <;> simp [rareStateMDP]
        linarith
      · fin_cases a <;> simp [rareStateMDP]
    · simp only [rareStateMDP, hs, ↓reduceIte]
      split_ifs <;> norm_num
  · by_cases hs : s = Sum.inl 0
    · subst hs
      fin_cases a
      · simp [rareStateMDP, Fintype.sum_sum_type, Fin.sum_univ_three]
        field_simp
        norm_num
      · simp [rareStateMDP, Fintype.sum_sum_type, Fin.sum_univ_three]
    · simp [rareStateMDP, hs]

-- The entropy of the law after the first step of the example, when the second action has the
-- probability `w`.
private noncomputable def stepEntropy (m k : ℕ) (w : ℝ) : ℝ :=
  negMulLog ((1 - w) / 2 + w * (1 - 1 / (2 * k))) + negMulLog (w * (1 / (2 * k))) +
    m * negMulLog ((1 - w) / (2 * m))

-- Past `k / m ^ k` the entropy of the law after the first step strictly decreases.
private theorem stepEntropy_lt {m k : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw0 : (k : ℝ) / m ^ k < w)
    (hw1 : w ≤ 1) : stepEntropy m k w < stepEntropy m k (k / m ^ k) := by
  set w₀ : ℝ := k / m ^ k with hw₀
  set q : ℝ := 1 / (2 * k) with hqdef
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hq := half_le_one_sub_inv_two_mul k
  have hq0 : 0 ≤ q := by positivity
  have hw₀0 : 0 ≤ w₀ := by positivity
  set c : ℝ → ℝ := fun x => (1 - x) / 2 + x * (1 - q) with hc
  set H' : ℝ → ℝ := fun x => (1 / 2 - q) * (-log (c x) - 1) + q * (-log (x * q) - 1) +
    m * (-(1 / (2 * m)) * (-log ((1 - x) / (2 * m)) - 1)) with hH'
  -- the derivative inside the unit interval
  have hder : ∀ x, 0 < x → x < 1 → HasDerivAt (stepEntropy m k) (H' x) x := by
    intro x hx0 hx1
    have hcx : 0 < c x := by simp only [hc]; nlinarith
    have h1 : HasDerivAt (fun y => negMulLog (c y)) ((-log (c x) - 1) * (1 / 2 - q)) x := by
      have := (Real.hasDerivAt_negMulLog hcx.ne').comp (h := c) x
        ((((hasDerivAt_id' x).const_sub 1).div_const 2).add ((hasDerivAt_id' x).mul_const (1 - q)))
      exact this.congr_deriv (by ring)
    have h2 : HasDerivAt (fun y => negMulLog (y * q)) ((-log (x * q) - 1) * q) x := by
      rcases hq0.lt_or_eq with hqp | hq0'
      · have := (Real.hasDerivAt_negMulLog (mul_pos hx0 hqp).ne').comp (h := fun y => y * q) x
          ((hasDerivAt_id' x).mul_const q)
        exact this.congr_deriv (by ring)
      · rw [← hq0']
        simpa using hasDerivAt_const x (0 : ℝ)
    have h3 : HasDerivAt (fun y => negMulLog ((1 - y) / (2 * m)))
        ((-log ((1 - x) / (2 * m)) - 1) * (-1 / (2 * m))) x := by
      have := (Real.hasDerivAt_negMulLog (div_pos (sub_pos.mpr hx1) (by positivity)).ne').comp
        (h := fun y => (1 - y) / (2 * m)) x (((hasDerivAt_id' x).const_sub 1).div_const (2 * m))
      exact this.congr_deriv (by ring)
    have := (h1.add h2).add (h3.const_mul (m : ℝ))
    convert this using 1
    · funext y
      simp [stepEntropy, hc, hqdef]
    · simp only [hH']
      ring
  -- the derivative is negative past `w₀`
  have hneg : ∀ x, w₀ < x → x < 1 → H' x < 0 := by
    intro x hx0 hx1
    have hx0' : 0 < x := hw₀0.trans_lt hx0
    have hcx : 1 / 2 ≤ c x := by simp only [hc]; nlinarith
    have hH : H' x = -(1 / 2 - q) * log (c x) - q * log (x * q) +
        1 / 2 * log ((1 - x) / (2 * m)) := by
      simp only [hH']
      field_simp
      ring
    rw [hH, Real.log_div (sub_pos.mpr hx1).ne' (by positivity),
      Real.log_mul two_ne_zero hm0.ne']
    have hl1 : log (1 - x) < 0 := Real.log_neg (sub_pos.mpr hx1) (by linarith)
    have hl2 : 0 ≤ log 2 + log (c x) := by
      rw [← Real.log_mul two_ne_zero (by linarith)]
      exact Real.log_nonneg (by linarith)
    have hlc := mul_nonneg (sub_nonneg.mpr hq) hl2
    rcases Nat.eq_zero_or_pos k with hk | hk
    · -- `k = 0`: the state `b` is never reached
      subst hk
      have hq' : q = 0 := by simp [hqdef]
      have hlt : log ((1 - x) / (2 * m)) < log (c x) := by
        refine Real.log_lt_log (div_pos (sub_pos.mpr hx1) (by positivity)) ?_
        rw [div_lt_iff₀ (by positivity)]
        simp only [hc, hq']
        nlinarith
      rw [Real.log_div (sub_pos.mpr hx1).ne' (by positivity),
        Real.log_mul two_ne_zero hm0.ne'] at hlt
      simp only [hq', sub_zero, zero_mul]
      nlinarith
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hqk : q * k = 1 / 2 := by simp only [hqdef]; field_simp
      have hqp : 0 < q := by positivity
      have hmk : (0 : ℝ) < m ^ k := by positivity
      have hxq : 1 / (2 * m ^ k) < x * q := by
        have h := mul_lt_mul_of_pos_right hx0 hqp
        calc 1 / (2 * m ^ k) = w₀ * q := by
              simp only [hw₀, hqdef]; field_simp
          _ < x * q := h
      have hL := Real.log_lt_log (by positivity) hxq
      rw [one_div, Real.log_inv, Real.log_mul two_ne_zero hmk.ne', Real.log_pow] at hL
      have hqL := mul_lt_mul_of_pos_left hL hqp
      have hkm : q * (k * log m) = 1 / 2 * log m := by rw [← mul_assoc, hqk]
      nlinarith
  -- the mean value theorem
  have hcont : Continuous (stepEntropy m k) := by
    unfold stepEntropy
    fun_prop (disch := exact Real.continuous_negMulLog)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (stepEntropy m k) H' hw0
    hcont.continuousOn fun x hx => hder x (hw₀0.trans_lt hx.1) (hx.2.trans_le hw1)
  have hslope := hneg ξ hξ.1 (hξ.2.trans_le hw1)
  rw [hξeq, div_neg_iff] at hslope
  rcases hslope with ⟨_, h⟩ | ⟨h, _⟩
  · linarith
  · linarith

/-- **In the process with a rare state, for $m \ge 1$ and $0 < \gamma < 1$, the policies of greatest
entropy of the visit law take the action that can reach $b$ with probability at most $k/m^k$, so
that they visit $b$ at most $k/m^k$ times as much as the policy that always takes it.** Consider the
process with a rare state, with $m \ge 1$ other states and $q = 1/(2k)$, started at the start state,
and a discount $0 < \gamma < 1$. For a stationary randomized policy $\pi$ let $w$ be the probability
with which it takes the second action at the start, and $d^\pi$ its discounted visit law. Then:

1. $d^\pi$ gives $1 - \gamma$ to the start, $\gamma((1 - w)/2 + w(1 - q))$ to $c$, $\gamma w q$ to
   $b$ and $\gamma (1 - w)/(2m)$ to each of the $m$ other states;
2. if $\pi$ maximizes the entropy $-\sum_s d^\pi(s) \log d^\pi(s)$ of the visit law over all
   policies, with $0 \log 0 = 0$, then $w \le k/m^k$ and $m^k\, d^\pi(b) \le k\, d^\sigma(b)$, where
   $\sigma$ always takes the second action and $d^\sigma(b) = \gamma q$.

The process is meant for $k \ge 1$ and $m \ge 2$; the statement also holds for $m = 1$, where
the bound $k/m^k$ says nothing if $k \ge 1$, and for $k = 0$, where $b$ is never reached.

Source: derived here. Background: E. Hazan, S. Kakade, K. Singh and A. Van Soest, *Provably
Efficient Maximum Entropy Exploration*, ICML 2019 (not read; unverified). -/
theorem maxEntropy_misses_rare_state {m k : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∀ (π : Fin 3 ⊕ Fin m → Fin 2 → ℝ) (hπ : IsRowStochastic π),
      stateVisits (rareStateMDP m k) γ (rareStateMDP_stochastic hm) hγ0.le hγ1
          (fun s => if s = Sum.inl 0 then 1 else 0) π hπ (Sum.inl 0) = 1 - γ ∧
      stateVisits (rareStateMDP m k) γ (rareStateMDP_stochastic hm) hγ0.le hγ1
          (fun s => if s = Sum.inl 0 then 1 else 0) π hπ (Sum.inl 1) =
        γ * ((1 - π (Sum.inl 0) 1) / 2 + π (Sum.inl 0) 1 * (1 - 1 / (2 * k))) ∧
      stateVisits (rareStateMDP m k) γ (rareStateMDP_stochastic hm) hγ0.le hγ1
          (fun s => if s = Sum.inl 0 then 1 else 0) π hπ (Sum.inl 2) =
        γ * π (Sum.inl 0) 1 / (2 * k) ∧
      ∀ i, stateVisits (rareStateMDP m k) γ (rareStateMDP_stochastic hm) hγ0.le hγ1
          (fun s => if s = Sum.inl 0 then 1 else 0) π hπ (Sum.inr i) =
        γ * (1 - π (Sum.inl 0) 1) / (2 * m)) ∧
    ∀ (π : Fin 3 ⊕ Fin m → Fin 2 → ℝ) (hπ : IsRowStochastic π),
      (∀ π' (hπ' : IsRowStochastic π'),
        ∑ s, negMulLog (stateVisits (rareStateMDP m k) γ (rareStateMDP_stochastic hm) hγ0.le hγ1
          (fun s => if s = Sum.inl 0 then 1 else 0) π' hπ' s) ≤
        ∑ s, negMulLog (stateVisits (rareStateMDP m k) γ (rareStateMDP_stochastic hm) hγ0.le hγ1
          (fun s => if s = Sum.inl 0 then 1 else 0) π hπ s)) →
      π (Sum.inl 0) 1 ≤ k / m ^ k ∧
      m ^ k * stateVisits (rareStateMDP m k) γ (rareStateMDP_stochastic hm) hγ0.le hγ1
          (fun s => if s = Sum.inl 0 then 1 else 0) π hπ (Sum.inl 2) ≤
        k * stateVisits (rareStateMDP m k) γ (rareStateMDP_stochastic hm) hγ0.le hγ1
          (fun s => if s = Sum.inl 0 then 1 else 0) (detPolicy fun _ => 1)
          (isRowStochastic_detPolicy _) (Sum.inl 2) := by
  classical
  set M := rareStateMDP m k with hMdef
  have hM := rareStateMDP_stochastic (k := k) hm
  set μ₀ : Fin 3 ⊕ Fin m → ℝ := fun s => if s = Sum.inl 0 then 1 else 0 with hμ₀
  have hγ1' : (1 - γ) ≠ 0 := sub_ne_zero.mpr hγ1.ne'
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  -- the visit law of a policy: the start once, then `γ` times the law after the first step
  have hvis : ∀ (π : Fin 3 ⊕ Fin m → Fin 2 → ℝ) (hπ : IsRowStochastic π) (t : Fin 3 ⊕ Fin m),
      stateVisits M γ hM hγ0.le hγ1 μ₀ π hπ t =
        if t = Sum.inl 0 then 1 - γ else γ * stateKernel M π (Sum.inl 0) t := by
    intro π hπ t
    set x : Fin 3 ⊕ Fin m → ℝ := fun s =>
      if s = Sum.inl 0 then 1 else γ * stateKernel M π (Sum.inl 0) s / (1 - γ) with hx
    have hK : ∀ s, s ≠ Sum.inl 0 → ∀ t, stateKernel M π s t = if t = s then 1 else 0 := by
      intro s hs t
      simp only [stateKernel, hMdef, rareStateMDP, hs, ↓reduceIte]
      split_ifs <;> simp [hπ.2 s]
    have hK0 : stateKernel M π (Sum.inl 0) (Sum.inl 0) = 0 := by
      simp [stateKernel, hMdef, rareStateMDP]
    have hKnn : ∀ s t, 0 ≤ stateKernel M π s t := (isRowStochastic_stateKernel hM hπ).1
    have hd : DualFeasible M γ μ₀ (fun p => x p.1 * π p.1 p.2) := by
      refine ⟨fun p => mul_nonneg ?_ (hπ.1 _ _), fun t => ?_⟩
      · simp only [hx]
        split_ifs
        · norm_num
        · exact div_nonneg (mul_nonneg hγ0.le (hKnn _ _)) (sub_nonneg.mpr hγ1.le)
      · have hin : ∑ p : (Fin 3 ⊕ Fin m) × Fin 2, M.prob p.1 p.2 t * (x p.1 * π p.1 p.2) =
            ∑ s, x s * stateKernel M π s t := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun s _ => ?_
          simp only [stateKernel, mul_sum]
          exact sum_congr rfl fun a _ => by ring
        have hrest : ∑ s ∈ {Sum.inl 0}ᶜ, x s * stateKernel M π s t =
            if t = Sum.inl 0 then 0 else x t := by
          rw [sum_congr rfl fun s hs => by rw [hK s (by simpa using hs) t]]
          simp only [mul_ite, mul_one, mul_zero]
          rw [sum_ite_eq]
          by_cases ht : t = Sum.inl 0 <;> simp [ht]
        have hrowt : ∑ a, x t * π t a = x t := by rw [← mul_sum, hπ.2, mul_one]
        rw [hin, Fintype.sum_eq_add_sum_compl (Sum.inl 0), hrest]
        simp only [hrowt]
        by_cases ht : t = Sum.inl 0
        · subst ht
          simp [hx, hμ₀, hK0]
        · simp only [hx, hμ₀, ht, ↓reduceIte]
          field_simp
          ring
    have hocc := occupancy_div_eq_of_factor hM hγ0.le hγ1 hπ hd x (fun s a => rfl)
    have ha : ∀ a, occupancy M γ hM hγ0.le hγ1 π hπ μ₀ (t, a) = (1 - γ) * (x t * π t a) := by
      intro a
      rw [← hocc (t, a)]
      field_simp
      rfl
    rw [stateVisits, sum_congr rfl fun a _ => ha a, ← mul_sum, ← mul_sum, hπ.2, mul_one]
    by_cases ht : t = Sum.inl 0
    · simp [hx, ht]
    · simp only [hx, ht, ↓reduceIte]
      field_simp
  -- the visit law in closed form
  have hval : ∀ (π : Fin 3 ⊕ Fin m → Fin 2 → ℝ) (hπ : IsRowStochastic π),
      stateVisits M γ hM hγ0.le hγ1 μ₀ π hπ (Sum.inl 0) = 1 - γ ∧
      stateVisits M γ hM hγ0.le hγ1 μ₀ π hπ (Sum.inl 1) =
        γ * ((1 - π (Sum.inl 0) 1) / 2 + π (Sum.inl 0) 1 * (1 - 1 / (2 * k))) ∧
      stateVisits M γ hM hγ0.le hγ1 μ₀ π hπ (Sum.inl 2) = γ * π (Sum.inl 0) 1 / (2 * k) ∧
      ∀ i, stateVisits M γ hM hγ0.le hγ1 μ₀ π hπ (Sum.inr i) =
        γ * (1 - π (Sum.inl 0) 1) / (2 * m) := by
    intro π hπ
    have hrow : π (Sum.inl 0) 0 = 1 - π (Sum.inl 0) 1 := by
      have := hπ.2 (Sum.inl 0)
      rw [Fin.sum_univ_two] at this
      linarith
    refine ⟨by simp [hvis], ?_, ?_, fun i => ?_⟩ <;> rw [hvis] <;>
      simp [-mul_eq_mul_left_iff, stateKernel, hMdef, rareStateMDP, Fin.sum_univ_two, hrow] <;>
      ring
  -- the entropy of the visit law is a constant plus `γ` times that after the first step
  have hent : ∀ (π : Fin 3 ⊕ Fin m → Fin 2 → ℝ) (hπ : IsRowStochastic π),
      ∑ s, negMulLog (stateVisits M γ hM hγ0.le hγ1 μ₀ π hπ s) =
        negMulLog (1 - γ) + negMulLog γ + γ * stepEntropy m k (π (Sum.inl 0) 1) := by
    intro π hπ
    obtain ⟨h0, h1, h2, h3⟩ := hval π hπ
    set w := π (Sum.inl 0) 1
    have h2' : stateVisits M γ hM hγ0.le hγ1 μ₀ π hπ (Sum.inl 2) = γ * (w * (1 / (2 * k))) := by
      rw [h2]; ring
    have h3' : ∀ i, stateVisits M γ hM hγ0.le hγ1 μ₀ π hπ (Sum.inr i) =
        γ * ((1 - w) / (2 * m)) := fun i => by rw [h3 i]; ring
    rw [Fintype.sum_sum_type, Fin.sum_univ_three]
    simp only [h0, h1, h2', h3', Real.negMulLog_mul, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, stepEntropy]
    have hsum : (1 - w) / 2 + w * (1 - 1 / (2 * k)) + w * (1 / (2 * k)) +
        m * ((1 - w) / (2 * m)) = 1 := by
      field_simp
      ring
    linear_combination negMulLog γ * hsum
  refine ⟨fun π hπ => hval π hπ, fun π hπ hmax => ?_⟩
  set w := π (Sum.inl 0) 1 with hwdef
  have hw1 : w ≤ 1 := by
    have := hπ.2 (Sum.inl 0)
    rw [Fin.sum_univ_two] at this
    linarith [hπ.1 (Sum.inl 0) 0]
  have hmk : (0 : ℝ) < m ^ k := by positivity
  have hw : w ≤ k / m ^ k := by
    by_contra hlt
    push Not at hlt
    set w₀ : ℝ := k / m ^ k
    have hw₀0 : 0 ≤ w₀ := by positivity
    let π₀ : Fin 3 ⊕ Fin m → Fin 2 → ℝ := fun _ a => if a = 1 then w₀ else 1 - w₀
    have hπ₀ : IsRowStochastic π₀ := by
      refine ⟨fun s a => ?_, fun s => ?_⟩
      · simp only [π₀]
        split_ifs <;> linarith
      · simp [π₀, Fin.sum_univ_two]
    have h := hmax π₀ hπ₀
    rw [hent, hent] at h
    have hlt' := stepEntropy_lt hm hlt hw1
    have : π₀ (Sum.inl 0) 1 = w₀ := by simp [π₀]
    rw [this] at h
    nlinarith
  refine ⟨hw, ?_⟩
  rw [(hval π hπ).2.2.1, (hval _ _).2.2.1]
  have hw' : m ^ k * w ≤ k := by
    rw [le_div_iff₀ hmk] at hw
    linarith
  have hdet : detPolicy (fun _ => (1 : Fin 2)) (Sum.inl 0 : Fin 3 ⊕ Fin m) 1 = 1 := by
    simp [detPolicy]
  rw [hdet]
  calc (m : ℝ) ^ k * (γ * w / (2 * k)) = (m ^ k * w) * (γ / (2 * k)) := by ring
    _ ≤ k * (γ / (2 * k)) := mul_le_mul_of_nonneg_right hw' (by positivity)
    _ = k * (γ * 1 / (2 * k)) := by ring

end Cslib.Algorithms.Lean.MarkovDecision.CoveringPolicy
