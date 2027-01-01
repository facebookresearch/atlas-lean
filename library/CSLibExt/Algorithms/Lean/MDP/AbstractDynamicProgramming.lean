/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Abstract dynamic programming: error bounds of approximate value and policy iteration

The error bounds of approximate value iteration and approximate policy iteration use only two
properties of the model: monotonicity and contraction. This module states them once for the
abstract model of Bertsekas, written with rewards to be maximized: finitely many states $s$, a
nonempty set $A_s$ of controls at each state, of any size, and a real number $H(s, a, J)$ for each
state $s$, control $a \in A_s$ and real function $J$ on the states, monotone in $J$ and a
contraction of modulus $\alpha < 1$ for the sup norm with weights $\xi > 0$. The optimality
operator $(TJ)(s)$ is the least upper bound of $H(s, a, J)$ over the controls, which need not be
attained.

* `abstractDP_greedy_le`: the fixed points $J^*$ of $T$ and $J_\pi$ of each policy exist and are
  unique, $J_\pi \le J^*$, and a policy that is greedy within $\delta \xi$ for a function within
  $\varepsilon \xi$ of $J^*$ loses at most $(2\alpha\varepsilon + \delta)\xi/(1 - \alpha)$.
* `abstractDP_iteration_le`: bounds at every step and in the limit for approximate value
  iteration with its greedy policies, and for approximate policy iteration.

The discounted Markov decision process is the case
$H(s, a, J) = r(s, a) + \gamma \sum_y P(y \mid s, a) J(y)$, $\xi = 1$, $\alpha = \gamma$. The
bounds for approximate value iteration (`ApproximateValueIteration`), for greedy policies
(`GreedyPolicyBound`) and for approximate policy iteration at every step and in the limit
(`ApproximatePolicyIteration`) are special cases; the tests derive the last one from the second
theorem. Two-player zero-sum stochastic games are treated in `StochasticGameApproximation`.

## References

* [D. P. Bertsekas, *Abstract Dynamic Programming*, third edition][bertsekas2022abstract]
* D. P. Bertsekas, *Approximate policy iteration: a survey and some new methods*, Journal of
  Control Theory and Applications 9(3), 310–335, 2011 (not read; unverified)
* R. Munos, *Performance Bounds in Lp-norm for Approximate Value Iteration*, SIAM Journal on
  Control and Optimization 46(2), 541–561, 2007 (not read; unverified)
* S. P. Singh and R. C. Yee, *An upper bound on the loss from approximate optimal-value
  functions*, Machine Learning 16, 1994 (not read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset Filter Topology

variable {S : Type*} {A : S → Type*}

/-! ### The model -/

-- A monotone contractive model on finitely many states: for each state `s` a set `A s` of
-- controls and a map `H s a J`, monotone in the function `J` on the states, and a contraction
-- of modulus `α` for the sup norm weighted by `ξ > 0`; for `J = 0` the values over the controls
-- are bounded above.
@[nolint docBlame]
structure IsContractiveModel (H : (s : S) → A s → (S → ℝ) → ℝ) (ξ : S → ℝ) (α : ℝ) : Prop where
  weight_pos : ∀ s, 0 < ξ s
  nonneg : 0 ≤ α
  lt_one : α < 1
  mono : ∀ s a {J J' : S → ℝ}, J ≤ J' → H s a J ≤ H s a J'
  contract : ∀ s a (J J' : S → ℝ) (c : ℝ), (∀ t, |J t - J' t| ≤ c * ξ t) →
    |H s a J - H s a J'| ≤ α * c * ξ s
  bddAbove : ∀ s, BddAbove (Set.range fun a : A s => H s a 0)

-- The optimality operator: the least upper bound of `H s a J` over the controls `a`.
@[nolint docBlame]
noncomputable def abstractBellman (H : (s : S) → A s → (S → ℝ) → ℝ) (J : S → ℝ) (s : S) : ℝ :=
  ⨆ a : A s, H s a J

-- The operator of a policy `π`, which picks the control `π s` at every state `s`.
@[nolint docBlame]
def abstractPolicyBellman (H : (s : S) → A s → (S → ℝ) → ℝ) (π : (s : S) → A s) (J : S → ℝ)
    (s : S) : ℝ :=
  H s (π s) J

/-! ### Basic inequalities -/

variable {H : (s : S) → A s → (S → ℝ) → ℝ} {ξ : S → ℝ} {α : ℝ}

-- Monotonicity and contraction give the one-sided bound `J ≤ J' + c ξ ⟹ H J ≤ H J' + α c ξ`.
private theorem IsContractiveModel.le_add (hH : IsContractiveModel H ξ α) (s : S) (a : A s)
    {J J' : S → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ t, J t ≤ J' t + c * ξ t) :
    H s a J ≤ H s a J' + α * c * ξ s := by
  have h1 := hH.mono s a (J := J) (J' := fun t => J' t + c * ξ t) h
  have h2 := hH.contract s a (fun t => J' t + c * ξ t) J' c fun t => by
    rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hc (hH.weight_pos t).le)]
  linarith [(abs_le.1 h2).2]

-- The values over the controls are bounded above for every `J`.
private theorem IsContractiveModel.bddAbove_range [Finite S] (hH : IsContractiveModel H ξ α)
    (s : S) (J : S → ℝ) : BddAbove (Set.range fun a : A s => H s a J) := by
  have := Fintype.ofFinite S
  obtain ⟨B, hB⟩ := hH.bddAbove s
  set c := ∑ t, |J t| / ξ t
  have hc : 0 ≤ c := sum_nonneg fun t _ => div_nonneg (abs_nonneg _) (hH.weight_pos t).le
  refine ⟨B + α * c * ξ s, ?_⟩
  rintro _ ⟨a, rfl⟩
  have h := hH.le_add s a (J' := 0) hc fun t => by
    have hξ := hH.weight_pos t
    have h1 : |J t| / ξ t ≤ c :=
      single_le_sum (f := fun t => |J t| / ξ t) (fun t _ => div_nonneg (abs_nonneg _)
        (hH.weight_pos t).le) (mem_univ t)
    have h2 : |J t| ≤ c * ξ t := by rwa [div_le_iff₀ hξ] at h1
    simp only [Pi.zero_apply, zero_add]
    exact (le_abs_self _).trans h2
  have := hB ⟨a, rfl⟩
  linarith

-- A policy's operator is at most the optimality operator.
private theorem IsContractiveModel.policy_le [Finite S] (hH : IsContractiveModel H ξ α)
    (π : (s : S) → A s) (J : S → ℝ) (s : S) :
    abstractPolicyBellman H π J s ≤ abstractBellman H J s :=
  le_ciSup (hH.bddAbove_range s J) (π s)

-- The one-sided bound for the optimality operator.
private theorem IsContractiveModel.bellman_le_add [Finite S] [∀ s, Nonempty (A s)]
    (hH : IsContractiveModel H ξ α) {J J' : S → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t, J t ≤ J' t + c * ξ t) (s : S) :
    abstractBellman H J s ≤ abstractBellman H J' s + α * c * ξ s :=
  ciSup_le fun a => by
    have h1 := hH.le_add s a hc h
    have h2 := le_ciSup (hH.bddAbove_range s J') a
    simp only [abstractBellman]
    linarith

-- An operator `G` with the one-sided bound and a fixed point `J₀`: from `J ≤ G J + c ξ`,
-- `J ≤ J₀ + c / (1 - α) ξ`, and from `G J ≤ J + c ξ`, `J₀ ≤ J + c / (1 - α) ξ`.
private theorem le_fixed_add [Finite S] {G : (S → ℝ) → S → ℝ} (hξ : ∀ s, 0 < ξ s) (hα0 : 0 ≤ α)
    (hα : α < 1)
    (hG : ∀ (J J' : S → ℝ) (c : ℝ), 0 ≤ c → (∀ t, J t ≤ J' t + c * ξ t) →
      ∀ s, G J s ≤ G J' s + α * c * ξ s) {J₀ : S → ℝ} (h₀ : G J₀ = J₀) {J : S → ℝ} {c : ℝ}
    (hc : 0 ≤ c) :
    ((∀ t, J t ≤ G J t + c * ξ t) → ∀ s, J s ≤ J₀ s + c / (1 - α) * ξ s) ∧
      ((∀ t, G J t ≤ J t + c * ξ t) → ∀ s, J₀ s ≤ J s + c / (1 - α) * ξ s) := by
  have := Fintype.ofFinite S
  have h1α : 0 < 1 - α := by linarith
  -- the largest weighted gap, and its positive part
  have key : ∀ (U W : S → ℝ), (∀ (m : ℝ), 0 ≤ m → (∀ t, U t ≤ W t + m * ξ t) →
      ∀ t, U t ≤ W t + (α * m + c) * ξ t) → ∀ s, U s ≤ W s + c / (1 - α) * ξ s := by
    intro U W hstep s
    have hne : (univ : Finset S).Nonempty := ⟨s, mem_univ s⟩
    set m := max (univ.sup' hne fun t => (U t - W t) / ξ t) 0
    have hm0 : 0 ≤ m := le_max_right _ _
    have hUW : ∀ t, U t ≤ W t + m * ξ t := fun t => by
      have h := le_sup' (fun t => (U t - W t) / ξ t) (mem_univ t)
      have h' : (U t - W t) / ξ t ≤ m := h.trans (le_max_left _ _)
      rw [div_le_iff₀ (hξ t)] at h'
      linarith
    have hm : m ≤ α * m + c := by
      refine max_le (sup'_le _ _ fun t _ => ?_) (by nlinarith)
      rw [div_le_iff₀ (hξ t)]
      linarith [hstep m hm0 hUW t]
    have hmc : m ≤ c / (1 - α) := by rw [le_div_iff₀ h1α]; linarith
    linarith [hUW s, mul_le_mul_of_nonneg_right hmc (hξ s).le]
  refine ⟨fun h => key J J₀ fun m hm hJ t => ?_, fun h => key J₀ J fun m hm hJ t => ?_⟩
  · have := hG J J₀ m hm hJ t
    rw [h₀] at this
    linarith [h t]
  · have := hG J₀ J m hm hJ t
    rw [h₀] at this
    linarith [h t]

-- An operator with the one-sided bound has exactly one fixed point.
private theorem exists_unique_fixed [Finite S] {G : (S → ℝ) → S → ℝ} (hξ : ∀ s, 0 < ξ s)
    (hα0 : 0 ≤ α) (hα : α < 1) (hG : ∀ (J J' : S → ℝ) (c : ℝ), 0 ≤ c → (∀ t, J t ≤ J' t + c * ξ t) →
      ∀ s, G J s ≤ G J' s + α * c * ξ s) : ∃! J : S → ℝ, G J = J := by
  have := Fintype.ofFinite S
  -- the conjugate of `G` by the weights is a contraction for the sup distance
  set Φ : (S → ℝ) → S → ℝ := fun u s => G (fun t => u t * ξ t) s / ξ s
  have hΦ : ContractingWith α.toNNReal Φ := by
    refine ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal α hα0]; exact hα,
      LipschitzWith.of_dist_le_mul fun u u' => ?_⟩
    rw [Real.coe_toNNReal α hα0]
    refine (dist_pi_le_iff (mul_nonneg hα0 dist_nonneg)).2 fun s => ?_
    have hd : ∀ t, |u t - u' t| ≤ dist u u' := fun t => by
      rw [← Real.dist_eq]; exact dist_le_pi_dist u u' t
    have h1 := hG (fun t => u t * ξ t) (fun t => u' t * ξ t) (dist u u') dist_nonneg
      (fun t => by nlinarith [(abs_le.1 (hd t)).2, hξ t]) s
    have h2 := hG (fun t => u' t * ξ t) (fun t => u t * ξ t) (dist u u') dist_nonneg
      (fun t => by nlinarith [(abs_le.1 (hd t)).1, hξ t]) s
    rw [Real.dist_eq, abs_le]
    simp only [Φ]
    rw [← sub_div, le_div_iff₀ (hξ s), div_le_iff₀ (hξ s)]
    constructor <;> nlinarith
  set u := ContractingWith.fixedPoint Φ hΦ
  have hu : Φ u = u := ContractingWith.fixedPoint_isFixedPt hΦ
  refine ⟨fun t => u t * ξ t, funext fun s => ?_, fun J hJ => ?_⟩
  · have := congrFun hu s
    simp only [Φ] at this
    rw [div_eq_iff (hξ s).ne'] at this
    exact this
  · funext s
    have hle := fun J₁ J₂ (h₁ : G J₁ = J₁) (h₂ : G J₂ = J₂) =>
      (le_fixed_add hξ hα0 hα hG h₂ (J := J₁) le_rfl).1 fun t => by rw [h₁, zero_mul, add_zero]
    have hfix : G (fun t => u t * ξ t) = fun t => u t * ξ t := funext fun s => by
      have := congrFun hu s
      simp only [Φ] at this
      rw [div_eq_iff (hξ s).ne'] at this
      exact this
    have a := hle J _ hJ hfix s
    have b := hle _ J hfix hJ s
    simp only [zero_div, zero_mul, add_zero] at a b
    exact le_antisymm a b

-- The one-step bound behind both theorems: if `|J - J*| ≤ ε ξ` and `T_π J ≥ T J - δ ξ`, then
-- `J* ≤ J_π + (2 α ε + δ) / (1 - α) ξ`.
private theorem IsContractiveModel.optimal_le_policy_add [Finite S] [∀ s, Nonempty (A s)]
    (hH : IsContractiveModel H ξ α) {π : (s : S) → A s} {Jstar Jπ J : S → ℝ} {ε δ : ℝ}
    (hstar : abstractBellman H Jstar = Jstar) (hπ : abstractPolicyBellman H π Jπ = Jπ)
    (hJ : ∀ t, |J t - Jstar t| ≤ ε * ξ t)
    (hg : ∀ t, abstractBellman H J t - δ * ξ t ≤ abstractPolicyBellman H π J t) (s : S) :
    Jstar s ≤ Jπ s + (2 * α * ε + δ) / (1 - α) * ξ s := by
  have hξs := hH.weight_pos s
  have hε : 0 ≤ ε := by
    have := (abs_nonneg _).trans (hJ s)
    exact nonneg_of_mul_nonneg_left this hξs
  have hδ : 0 ≤ δ := by
    have h1 := hg s
    have h2 := hH.policy_le π J s
    have : 0 ≤ δ * ξ s := by linarith
    exact nonneg_of_mul_nonneg_left this hξs
  have hc : 0 ≤ 2 * α * ε + δ := by have := hH.nonneg; positivity
  have hstep : ∀ t, Jstar t ≤ abstractPolicyBellman H π Jstar t + (2 * α * ε + δ) * ξ t := by
    intro t
    have h1 := hH.bellman_le_add hε (J := Jstar) (J' := J)
      (fun t => by linarith [(abs_le.1 (hJ t)).1]) t
    have h2 := hg t
    have h3 := hH.le_add t (π t) hε (J := J) (J' := Jstar)
      (fun t => by linarith [(abs_le.1 (hJ t)).2])
    have h4 := congrFun hstar t
    simp only [abstractPolicyBellman] at h2 h3 ⊢
    linarith
  exact (le_fixed_add hH.weight_pos hH.nonneg hH.lt_one
    (fun J J' c hc h t => hH.le_add t (π t) hc h) hπ hc).1 hstep s

/-! ### One step -/

/-- **Monotone contractive models: fixed points and an approximately greedy policy.** Let $S$ be
a finite set of states, for each state $s$ let $A_s$ be a nonempty set of controls, and for each
state $s$, control $a \in A_s$ and real function $J$ on the states let $H(s, a, J)$ be a real
number. Let $\xi$ be a positive function on the states and $0 \le \alpha < 1$. Assume:
* monotonicity: if $J \le J'$ in every state, then $H(s, a, J) \le H(s, a, J')$;
* contraction: if $c$ is a real and $|J(t) - J'(t)| \le c\,\xi(t)$ in every state $t$, then
  $|H(s, a, J) - H(s, a, J')| \le \alpha c\,\xi(s)$;
* for every state $s$, the numbers $H(s, a, 0)$ with $a \in A_s$ are bounded above.

Let $(TJ)(s)$ be the least upper bound of $H(s, a, J)$ over $a \in A_s$. A policy $\pi$ chooses
a control $\pi(s) \in A_s$ at every state $s$, and $(T_\pi J)(s) = H(s, \pi(s), J)$. Then:
1. $T$ has exactly one fixed point $J^*$, and for every policy $\pi$ the operator $T_\pi$ has
   exactly one fixed point $J_\pi$;
2. $J_\pi(s) \le J^*(s)$ for every policy $\pi$ and every state $s$;
3. if $\pi$ is a policy, $J$ a real function on the states and $\varepsilon$, $\delta$ reals
   with $|J(s) - J^*(s)| \le \varepsilon\,\xi(s)$ and
   $(T_\pi J)(s) \ge (TJ)(s) - \delta\,\xi(s)$ in every state $s$, then
   $J^*(s) - J_\pi(s) \le \frac{2\alpha\varepsilon + \delta}{1 - \alpha}\,\xi(s)$ in every
   state $s$.

Source: [D. P. Bertsekas, *Abstract Dynamic Programming*, third edition (Section 2.1,
Proposition 2.1.1(a), p. 55, and Proposition 2.1.2, p. 57; Section 2.3.1, proof of
Proposition 2.3.2, p. 69)][bertsekas2022abstract] (read: Sections 2.1 to 2.4). Item 1 is
Proposition 2.1.1(a), item 2 is Proposition 2.1.2, and item 3 is the bound on the policies in the
proof of Proposition 2.3.2; for $\delta = 0$ item 3 is Eq. (2.6) of Proposition 2.2.1, p. 61.
There costs are minimized, the states form any set, $0 < \alpha < 1$, $TJ$ is assumed bounded
for the weights, and the bounds are stated in the weighted sup norm. The proofs here use the
one-sided inequalities of Propositions 2.1.3 and 2.1.4, p. 59. For discounted Markov decision
processes and $\delta = 0$, item 3 is also equation (2.3) of R. Munos, *Performance Bounds in
Lp-norm for Approximate Value Iteration*, SIAM Journal on Control and Optimization 46(2), 541–561,
2007 (not read; unverified), and the bound of S. P. Singh and R. C. Yee, *An upper bound on the
loss from approximate optimal-value functions*, Machine Learning 16, 1994 (not read;
unverified). -/
theorem abstractDP_greedy_le [Finite S] [∀ s, Nonempty (A s)] (hH : IsContractiveModel H ξ α) :
    (∃! J : S → ℝ, abstractBellman H J = J) ∧
    (∀ π : (s : S) → A s, ∃! J : S → ℝ, abstractPolicyBellman H π J = J) ∧
    (∀ (π : (s : S) → A s) (Jstar Jπ : S → ℝ), abstractBellman H Jstar = Jstar →
      abstractPolicyBellman H π Jπ = Jπ → Jπ ≤ Jstar) ∧
    ∀ (π : (s : S) → A s) (Jstar Jπ J : S → ℝ) (ε δ : ℝ), abstractBellman H Jstar = Jstar →
      abstractPolicyBellman H π Jπ = Jπ → (∀ t, |J t - Jstar t| ≤ ε * ξ t) →
      (∀ t, abstractBellman H J t - δ * ξ t ≤ abstractPolicyBellman H π J t) →
      ∀ s, Jstar s - Jπ s ≤ (2 * α * ε + δ) / (1 - α) * ξ s := by
  refine ⟨exists_unique_fixed hH.weight_pos hH.nonneg hH.lt_one
      fun J J' c hc h t => hH.bellman_le_add hc h t,
    fun π => exists_unique_fixed hH.weight_pos hH.nonneg hH.lt_one
      fun J J' c hc h t => hH.le_add t (π t) hc h,
    fun π Jstar Jπ hstar hπ s => ?_,
    fun π Jstar Jπ J ε δ hstar hπ hJ hg s => ?_⟩
  · have h := (le_fixed_add hH.weight_pos hH.nonneg hH.lt_one
      (fun J J' c hc h t => hH.bellman_le_add hc h t) hstar (J := Jπ) le_rfl).1 fun t => by
        have := hH.policy_le π Jπ t
        rw [congrFun hπ t] at this
        linarith
    simpa using h s
  · linarith [hH.optimal_le_policy_add hstar hπ hJ hg s]

/-! ### Iterations -/

/-- **Monotone contractive models: approximate value iteration and approximate policy
iteration.** Let $S$ be a finite set of states, for each state $s$ let $A_s$ be a nonempty set
of controls, and for each state $s$, control $a \in A_s$ and real function $J$ on the states let
$H(s, a, J)$ be a real number. Let $\xi$ be a positive function on the states and
$0 \le \alpha < 1$. Assume:
* monotonicity: if $J \le J'$ in every state, then $H(s, a, J) \le H(s, a, J')$;
* contraction: if $c$ is a real and $|J(t) - J'(t)| \le c\,\xi(t)$ in every state $t$, then
  $|H(s, a, J) - H(s, a, J')| \le \alpha c\,\xi(s)$;
* for every state $s$, the numbers $H(s, a, 0)$ with $a \in A_s$ are bounded above.

Let $(TJ)(s)$ be the least upper bound of $H(s, a, J)$ over $a \in A_s$. A policy $\pi$ chooses
a control $\pi(s) \in A_s$ at every state $s$, and $(T_\pi J)(s) = H(s, \pi(s), J)$. Let $J^*$
be the fixed point of $T$ and, for each policy $\pi$, $J_\pi$ the fixed point of $T_\pi$.
1. Approximate value iteration. Let $J_0, J_1, \dots$ be real functions on the states and
   $\varepsilon$, $e_0$ reals with $|J_{k+1}(s) - (TJ_k)(s)| \le \varepsilon\,\xi(s)$ for every
   $k$ and $|J_0(s) - J^*(s)| \le e_0\,\xi(s)$, in every state $s$. Then
   $|J_k(s) - J^*(s)| \le d_k\,\xi(s)$ for every $k$ and every state $s$, where
   $d_k = \alpha^k e_0 + (1 - \alpha^k)\varepsilon/(1 - \alpha)$. If moreover
   $\pi_0, \pi_1, \dots$ are policies and $\delta$ is a real with
   $(T_{\pi_k} J_k)(s) \ge (TJ_k)(s) - \delta\,\xi(s)$ for every $k$ and every state $s$, then
   $J^*(s) - J_{\pi_k}(s) \le \frac{2\alpha d_k + \delta}{1 - \alpha}\,\xi(s)$ for every $k$
   and every state $s$, and for every $\eta > 0$ there is a $k_0$ such that
   $J^*(s) - J_{\pi_k}(s) \le
   \bigl(\frac{2\alpha\varepsilon + (1 - \alpha)\delta}{(1 - \alpha)^2} + \eta\bigr)\xi(s)$ for
   every $k \ge k_0$ and every state $s$.
2. Approximate policy iteration. Let $\pi_0, \pi_1, \dots$ be policies, $J_0, J_1, \dots$ real
   functions on the states and $\varepsilon$, $\delta$, $e_0$ reals with
   $|J_k(s) - J_{\pi_k}(s)| \le \varepsilon\,\xi(s)$ and
   $(T_{\pi_{k+1}} J_k)(s) \ge (TJ_k)(s) - \delta\,\xi(s)$ for every $k$, and
   $J^*(s) - J_{\pi_0}(s) \le e_0\,\xi(s)$, in every state $s$. Then
   $J^*(s) - J_{\pi_k}(s) \le \bigl(\alpha^k e_0 + (1 - \alpha^k) \cdot
   \frac{2\alpha\varepsilon + \delta}{(1 - \alpha)^2}\bigr)\xi(s)$ for every $k$ and every state
   $s$, and for every $\eta > 0$ there is a $k_0$ such that
   $J^*(s) - J_{\pi_k}(s) \le
   \bigl(\frac{2\alpha\varepsilon + \delta}{(1 - \alpha)^2} + \eta\bigr)\xi(s)$ for every
   $k \ge k_0$ and every state $s$.

Source: [D. P. Bertsekas, *Abstract Dynamic Programming*, third edition (Section 2.3.1,
Proposition 2.3.2 and its proof, pp. 68–69; Section 2.4.1, Propositions 2.4.3 and 2.4.4 and
their proofs, pp. 73–75)][bertsekas2022abstract] (read: Sections 2.1 to 2.4). The limits are
Eqs. (2.19) and (2.20) of Proposition 2.3.2 and Eq. (2.24) of Proposition 2.4.3, there for costs
to be minimized, any set of states, $0 < \alpha < 1$ and the weighted sup norm. The bounds for
every $k$ are derived here: in item 1 from the contraction of $T$, as in Eq. (2.21), and the
bound on the policies in the proof of Proposition 2.3.2; in item 2 by applying the one-step bound
Eq. (2.25) of Proposition 2.4.4 $k$ times. For discounted Markov decision processes and
$\delta = 0$, the limit in item 1 is also equation (2.2) of R. Munos, *Performance Bounds in
Lp-norm for Approximate Value Iteration*, SIAM Journal on Control and Optimization 46(2), 541–561,
2007 (not read; unverified), and the limit in item 2 is also Eq. (42) of D. P. Bertsekas,
*Approximate policy iteration: a survey and some new methods*, Journal of Control Theory and
Applications 9(3), 310–335, 2011 (not read; unverified). -/
theorem abstractDP_iteration_le [Finite S] [∀ s, Nonempty (A s)] (hH : IsContractiveModel H ξ α) :
    (∀ (J : ℕ → S → ℝ) (Jstar : S → ℝ) (ε e₀ : ℝ), abstractBellman H Jstar = Jstar →
      (∀ k t, |J (k + 1) t - abstractBellman H (J k) t| ≤ ε * ξ t) →
      (∀ t, |J 0 t - Jstar t| ≤ e₀ * ξ t) →
      (∀ k t, |J k t - Jstar t| ≤ (α ^ k * e₀ + (1 - α ^ k) * ε / (1 - α)) * ξ t) ∧
      ∀ (π : ℕ → (s : S) → A s) (Jπ : ℕ → S → ℝ) (δ : ℝ),
        (∀ k, abstractPolicyBellman H (π k) (Jπ k) = Jπ k) →
        (∀ k t, abstractBellman H (J k) t - δ * ξ t ≤ abstractPolicyBellman H (π k) (J k) t) →
        (∀ k t, Jstar t - Jπ k t ≤
          (2 * α * (α ^ k * e₀ + (1 - α ^ k) * ε / (1 - α)) + δ) / (1 - α) * ξ t) ∧
        ∀ η > 0, ∀ᶠ k in atTop, ∀ t,
          Jstar t - Jπ k t ≤ ((2 * α * ε + (1 - α) * δ) / (1 - α) ^ 2 + η) * ξ t) ∧
    ∀ (π : ℕ → (s : S) → A s) (Jπ J : ℕ → S → ℝ) (Jstar : S → ℝ) (ε δ e₀ : ℝ),
      abstractBellman H Jstar = Jstar → (∀ k, abstractPolicyBellman H (π k) (Jπ k) = Jπ k) →
      (∀ k t, |J k t - Jπ k t| ≤ ε * ξ t) →
      (∀ k t, abstractBellman H (J k) t - δ * ξ t ≤ abstractPolicyBellman H (π (k + 1)) (J k) t) →
      (∀ t, Jstar t - Jπ 0 t ≤ e₀ * ξ t) →
      (∀ k t, Jstar t - Jπ k t ≤
        (α ^ k * e₀ + (1 - α ^ k) * (2 * α * ε + δ) / (1 - α) ^ 2) * ξ t) ∧
      ∀ η > 0, ∀ᶠ k in atTop, ∀ t,
        Jstar t - Jπ k t ≤ ((2 * α * ε + δ) / (1 - α) ^ 2 + η) * ξ t := by
  have hα0 := hH.nonneg
  have hα1 := hH.lt_one
  have h1α : 0 < 1 - α := by linarith
  have hpow : Tendsto (fun k : ℕ => α ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1
  have hTG : ∀ (J J' : S → ℝ) (c : ℝ), 0 ≤ c → (∀ t, J t ≤ J' t + c * ξ t) →
      ∀ s, abstractBellman H J s ≤ abstractBellman H J' s + α * c * ξ s :=
    fun J J' c hc h s => hH.bellman_le_add hc h s
  refine ⟨fun J Jstar ε e₀ hstar hJ h0 => ?_, fun π Jπ J Jstar ε δ e₀ hstar hπ hJ hg h0 => ?_⟩
  · -- approximate value iteration
    set d : ℕ → ℝ := fun k => α ^ k * e₀ + (1 - α ^ k) * ε / (1 - α) with hd
    have hdist : ∀ k t, |J k t - Jstar t| ≤ d k * ξ t := by
      intro k t
      have hξt := hH.weight_pos t
      have he₀ : 0 ≤ e₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h0 t)) hξt
      have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hJ 0 t)) hξt
      have hdk : ∀ k, 0 ≤ d k := fun k => by
        have : 0 ≤ 1 - α ^ k := by linarith [pow_le_one₀ hα0 hα1.le (n := k)]
        simp only [hd]
        positivity
      clear hξt
      induction k generalizing t with
      | zero => simpa [hd] using h0 t
      | succ k ih =>
        have hup := hTG (J k) Jstar (d k) (hdk k) (fun t => by linarith [(abs_le.1 (ih t)).2]) t
        have hlo := hTG Jstar (J k) (d k) (hdk k) (fun t => by linarith [(abs_le.1 (ih t)).1]) t
        have hfix := congrFun hstar t
        have hrec : d (k + 1) = ε + α * d k := by simp only [hd, pow_succ]; field_simp; ring
        rw [hfix] at hup hlo
        have := abs_le.1 (hJ k t)
        rw [hrec, abs_le]
        constructor <;> nlinarith
    refine ⟨hdist, fun π Jπ δ hπ hg => ?_⟩
    have hbound : ∀ k t, Jstar t - Jπ k t ≤ (2 * α * d k + δ) / (1 - α) * ξ t := fun k t => by
      linarith [hH.optimal_le_policy_add hstar (hπ k) (hdist k) (hg k) t]
    refine ⟨hbound, fun η hη => ?_⟩
    have hlim : Tendsto (fun k => (2 * α * d k + δ) / (1 - α)) atTop
        (𝓝 ((2 * α * ε + (1 - α) * δ) / (1 - α) ^ 2)) := by
      have h := ((((hpow.mul_const e₀).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).mul_const
        ε |>.div_const (1 - α))).const_mul (2 * α)).add_const δ).div_const (1 - α)
      convert h using 2
      field_simp
      ring
    filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη))] with k hk t
    exact (hbound k t).trans (mul_le_mul_of_nonneg_right hk.le (hH.weight_pos t).le)
  · -- approximate policy iteration
    set c := 2 * α * ε + δ
    set E : ℕ → ℝ := fun k => α ^ k * e₀ + (1 - α ^ k) * c / (1 - α) ^ 2 with hE
    have hstepE : ∀ k t, Jstar t - Jπ k t ≤ E k * ξ t := by
      intro k t
      have hξt := hH.weight_pos t
      have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hJ 0 t)) hξt
      have hδ : 0 ≤ δ := by
        have h1 := hg 0 t
        have h2 := hH.policy_le (π 1) (J 0) t
        exact nonneg_of_mul_nonneg_left (by linarith) hξt
      have he₀ : 0 ≤ e₀ := by
        have h1 := h0 t
        have h2 := (abstractDP_greedy_le hH).2.2.1 (π 0) Jstar (Jπ 0) hstar (hπ 0) t
        exact nonneg_of_mul_nonneg_left (by linarith) hξt
      have hc : 0 ≤ c := by positivity
      have hEk : ∀ k, 0 ≤ E k := fun k => by
        have : 0 ≤ 1 - α ^ k := by linarith [pow_le_one₀ hα0 hα1.le (n := k)]
        simp only [hE]
        positivity
      set β := c / (1 - α)
      have hβ : 0 ≤ β := div_nonneg hc h1α.le
      clear hξt
      induction k generalizing t with
      | zero => simpa [hE] using h0 t
      | succ k ih =>
        -- `T J_{π_k} ≤ T_{π_{k+1}} J_{π_k} + c ξ`
        have hkey : ∀ t, abstractBellman H (Jπ k) t ≤
            abstractPolicyBellman H (π (k + 1)) (Jπ k) t + c * ξ t := fun t => by
          have h1 := hTG (Jπ k) (J k) ε hε (fun t => by linarith [(abs_le.1 (hJ k t)).1]) t
          have h2 := hg k t
          have h3 := hH.le_add t (π (k + 1) t) hε (J := J k) (J' := Jπ k)
            (fun t => by linarith [(abs_le.1 (hJ k t)).2])
          simp only [abstractPolicyBellman] at h2 h3 ⊢
          simp only [c]
          linarith
        -- one step loses at most `β`
        have hloss : ∀ t, Jπ k t ≤ Jπ (k + 1) t + β * ξ t :=
          (le_fixed_add hH.weight_pos hα0 hα1
            (fun J J' c hc h t => hH.le_add t (π (k + 1) t) hc h) (hπ (k + 1)) hc).1
            fun t => by
              have h1 := hH.policy_le (π k) (Jπ k) t
              rw [congrFun (hπ k) t] at h1
              have h2 := hkey t
              simp only [abstractPolicyBellman] at h2 ⊢
              linarith
        have h1 := hTG Jstar (Jπ k) (E k) (hEk k) (fun t => by linarith [ih t]) t
        have h2 := hkey t
        have h3 := hH.le_add t (π (k + 1) t) hβ (J := Jπ k) (J' := Jπ (k + 1)) hloss
        have h4 := congrFun hstar t
        have h5 := congrFun (hπ (k + 1)) t
        simp only [abstractPolicyBellman] at h2 h5
        have hrec : E (k + 1) = α * E k + β := by
          simp only [hE, β, pow_succ]; field_simp; ring
        have hαβ : α * β + c = β := by simp only [β]; field_simp; ring
        have hm : α * β * ξ t + c * ξ t = β * ξ t := by
          calc α * β * ξ t + c * ξ t = (α * β + c) * ξ t := by ring
            _ = β * ξ t := by rw [hαβ]
        rw [hrec]
        nlinarith
    refine ⟨hstepE, fun η hη => ?_⟩
    have hlim : Tendsto E atTop (𝓝 ((2 * α * ε + δ) / (1 - α) ^ 2)) := by
      have h := (hpow.mul_const e₀).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).mul_const
        c |>.div_const ((1 - α) ^ 2))
      convert h using 2
      simp [c]
    filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη))] with k hk t
    exact (hstepE k t).trans (mul_le_mul_of_nonneg_right hk.le (hH.weight_pos t).le)

end Cslib.Algorithms.Lean.MarkovDecision
