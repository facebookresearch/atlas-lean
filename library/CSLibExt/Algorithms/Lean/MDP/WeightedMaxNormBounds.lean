/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import CSLibExt.MachineLearning.StochasticApproximation.AsyncIteration
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Approximate dynamic programming in a weighted maximum norm

The error bounds of approximate value and policy iteration are usually stated for discounted
processes in the sup norm. They hold more generally for finite undiscounted models with a nonempty
set of actions and transition weights $p(s, a, y) \ge 0$ of any row sums, provided that for a
positive $\xi$ and $0 \le \beta < 1$, $\sum_y p(s, a, y) \xi(y) \le \beta \xi(s)$ for all $s, a$.
For the greedy bound alone, it suffices to assume $\beta < 1$: the displayed condition forces $\beta
\ge 0$ when there is a state, and all norms vanish when there are no states. Write $\|u\|_\xi =
\max_s |u(s)| / \xi(s)$ ($0$ when there are no states). This is the setting of D. P. Bertsekas,
*Abstract Dynamic Programming*, 3rd edition, Athena Scientific, 2022, Chapter 2 (not read;
unverified), which includes stochastic shortest path problems in which every policy is proper, pp.
54–55 (not read; unverified). That application is not formalized here. Discounted processes are the
case $p = \gamma P$, $\xi = 1$, $\beta = \gamma$.

* `weightedMaxNorm_sub_le_of_greedy`: a rule greedy for $J$ up to $\varepsilon'$ has loss at most
  $(2\beta \|V^* - J\|_\xi + \varepsilon')/(1 - \beta)$.
* `weightedMaxNorm_approximateDynamicProgramming_le`: finite-time bounds for approximate value and
  policy iteration, and bounds on the limit superior of the policy loss of $(2\beta\varepsilon/(1 -
  \beta) + \varepsilon')/(1 - \beta)$ for approximate value iteration and $(2\beta\varepsilon +
  \varepsilon')/(1 - \beta)^2$ for approximate policy iteration.

The proofs use one-sided bounds: if $V - W \le m \xi$ pointwise with $m \ge 0$, then $B V - B W \le
\beta m \xi$ pointwise for the Bellman optimality operator and for each policy Bellman operator $B$.

## References

* D. P. Bertsekas, *Abstract Dynamic Programming*, 3rd edition, Athena Scientific, 2022, Chapter 2:
  Proposition 2.2.1, equation (2.6), p. 61; Proposition 2.3.2, equation (2.20), p. 68, and its
  proof, pp. 68–69; Proposition 2.4.3, equation (2.24), p. 73; Proposition 2.4.4, equation (2.25),
  p. 74; the examples of pp. 54–55 (not read; unverified).
* R. Munos, *Performance Bounds in Lp-norm for Approximate Value Iteration*, SIAM Journal on
  Control and Optimization 46(2), 541–561, 2007, equations (2.2) and (2.3) (not read;
  unverified).
* D. P. Bertsekas, *Approximate policy iteration: a survey and some new methods*, Journal of
  Control Theory and Applications 9(3), 310–335, 2011, Section 3, equation (42) (not read;
  unverified).
* S. P. Singh and R. C. Yee, *An Upper Bound on the Loss from Approximate Optimal-Value
  Functions*, Machine Learning 16(3), 227–233, 1994 (not read; unverified).
* D. P. Bertsekas and J. N. Tsitsiklis, *Neuro-Dynamic Programming*, Athena Scientific, 1996
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {ξ : S → ℝ} {β : ℝ}
  (hp : ∀ s a y, 0 ≤ M.prob s a y) (hξ : ∀ s, 0 < ξ s)
  (hcontr : ∀ s a, ∑ y, M.prob s a y * ξ y ≤ β * ξ s)

/-! ### One-sided bounds -/

section OneSided

include hp hcontr

omit [Fintype A] [Nonempty A] in
-- If `V - W ≤ m ξ` with `m ≥ 0`, then `Q_V(s, a) - Q_W(s, a) ≤ β m ξ(s)`.
private theorem qValue_sub_le {V W : S → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ y, V y - W y ≤ m * ξ y) (s : S) (a : A) :
    qValue M 1 V s a - qValue M 1 W s a ≤ β * m * ξ s := by
  have he : qValue M 1 V s a - qValue M 1 W s a = ∑ y, M.prob s a y * (V y - W y) := by
    simp only [qValue, one_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [he]
  calc _ ≤ ∑ y, M.prob s a y * (m * ξ y) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hp s a y)
    _ = m * ∑ y, M.prob s a y * ξ y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ m * (β * ξ s) := mul_le_mul_of_nonneg_left (hcontr s a) hm
    _ = β * m * ξ s := by ring

omit [Fintype A] [Nonempty A] in
-- The same for the Bellman operator of a rule.
private theorem policyBellman_one_sub_le (π : S → A) {V W : S → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ y, V y - W y ≤ m * ξ y) (s : S) :
    policyBellman M 1 π V s - policyBellman M 1 π W s ≤ β * m * ξ s :=
  qValue_sub_le hp hcontr hm h s (π s)

-- The same for the Bellman optimality operator.
private theorem bellman_one_sub_le {V W : S → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ y, V y - W y ≤ m * ξ y) (s : S) :
    bellman M 1 V s - bellman M 1 W s ≤ β * m * ξ s := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (qValue M 1 V s)
  have h1 : bellman M 1 V s = qValue M 1 V s a := ha
  have h2 : qValue M 1 W s a ≤ bellman M 1 W s := Finset.le_sup' (qValue M 1 W s)
    (Finset.mem_univ a)
  linarith [qValue_sub_le hp hcontr hm h s a]

end OneSided

/-! ### Weighted norms -/

section Norms

include hξ

omit [Fintype S] [Fintype A] [Nonempty A] in
-- A bound on the weighted norm of `V - W` bounds `V - W` and `W - V` by multiples of `ξ`.
private theorem sub_le_of_weightedMaxNorm_le [Finite S] {V W : S → ℝ} {m : ℝ}
    (h : weightedMaxNorm ξ (V - W) ≤ m) (y : S) :
    V y - W y ≤ m * ξ y ∧ W y - V y ≤ m * ξ y := by
  have h1 := abs_le_mul_weightedMaxNorm hξ (V - W) y
  have h2 : ξ y * weightedMaxNorm ξ (V - W) ≤ ξ y * m := mul_le_mul_of_nonneg_left h (hξ y).le
  rw [Pi.sub_apply] at h1
  constructor <;> linarith [le_abs_self (V y - W y), neg_abs_le (V y - W y)]

omit [Fintype S] [Fintype A] [Nonempty A] in
-- The weighted norm of the positive part of `V - W` bounds `V - W` by a multiple of `ξ`.
private theorem sub_le_posPart [Finite S] (V W : S → ℝ) (y : S) :
    V y - W y ≤ weightedMaxNorm ξ (fun s => max (V s - W s) 0) * ξ y := by
  have h := abs_le_mul_weightedMaxNorm hξ (fun s => max (V s - W s) 0) y
  rw [abs_of_nonneg (le_max_right _ _)] at h
  linarith [le_max_left (V y - W y) 0]

omit [Fintype S] [Fintype A] [Nonempty A] in
-- A bound on `V - W` by a nonnegative multiple of `ξ` bounds the positive part.
private theorem posPart_le {V W : S → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ y, V y - W y ≤ ξ y * r) :
    weightedMaxNorm ξ (fun s => max (V s - W s) 0) ≤ r :=
  weightedMaxNorm_le hξ hr fun y => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (h y) (mul_nonneg (hξ y).le hr)

end Norms

include hp hξ hcontr

omit [Fintype A] [Nonempty A] in
-- With at least one state, the contraction condition forces `0 ≤ β`.
private theorem beta_nonneg [Nonempty A] [Nonempty S] : 0 ≤ β := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have h := hcontr s (Classical.arbitrary A)
  have h0 : 0 ≤ ∑ y, M.prob s (Classical.arbitrary A) y * ξ y :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hp _ _ _) (hξ y).le
  exact (mul_nonneg_iff_of_pos_right (hξ s)).1 (h0.trans h)

/-! ### One greedy step -/

/-- **If nonnegative transition weights satisfy $\sum_y p(s, a, y)\xi(y) \le \beta\xi(s)$ for every
state and action, with $\xi > 0$ and $\beta < 1$, a decision rule greedy up to $\varepsilon'$ for an
estimate $J$ loses at most $(2\beta \|V^* - J\|_\xi + \varepsilon')/(1 - \beta)$ in the weighted
maximum norm.**

Let $M$ be a Markov decision process with a finite set of states $S$, a nonempty finite set of
actions, real rewards $r(s, a)$ and nonnegative transition weights $p(s, a, y)$, with any row sums
(a missing mass is a probability of termination). Let $\xi$ be a positive function on the states and
$\beta < 1$ a real number with $\sum_y p(s, a, y)\, \xi(y) \le \beta\, \xi(s)$ for all states $s$
and actions $a$. Write $\|u\|_\xi = \max_s |u(s)| / \xi(s)$ ($0$ when there are no states), $T$ for
the undiscounted Bellman optimality operator
$(TV)(s) = \max_a \bigl(r(s, a) + \sum_y p(s, a, y) V(y)\bigr)$ and $T_\pi$ for the Bellman operator
of a decision rule $\pi$, a map from states to actions. Let $V^*$ and $V^\pi$ be real functions on
the states with $T V^* = V^*$ and $T_\pi V^\pi = V^\pi$, and let $J$ be a real function on the
states with $\|TJ - T_\pi J\|_\xi \le \varepsilon'$: the rule $\pi$ is greedy for $J$ up to
$\varepsilon'$. Then
$$\|V^* - V^\pi\|_\xi \le \frac{2\beta \|V^* - J\|_\xi + \varepsilon'}{1 - \beta}.$$

Source: the bound is D. P. Bertsekas, *Abstract Dynamic Programming*, 3rd edition, Athena
Scientific, 2022, Proposition 2.2.1, equation (2.6), p. 61, and, with the term $\varepsilon'$, the
proof of Proposition 2.3.2, pp. 68–69 (not read; unverified), there for every monotone model that is
a contraction in a weighted sup norm (Assumptions 2.1.1 and 2.1.2), which the conditions $p \ge 0$
and $\sum_y p(s, a, y)\, \xi(y) \le \beta\, \xi(s)$ give. For a discounted process ($p = \gamma P$
with $P$ stochastic, $\xi = 1$, $\beta = \gamma$) and $\varepsilon' = 0$ it is also R. Munos,
*Performance Bounds in Lp-norm for Approximate Value Iteration*, SIAM Journal on Control and
Optimization 46(2), 541–561, 2007, equation (2.3) (not read; unverified), and, for a rule chosen
among the greedy ones, S. P. Singh and R. C. Yee, *An Upper Bound on the Loss from Approximate
Optimal-Value Functions*, Machine Learning 16(3), 227–233, 1994 (not read; unverified). D. P.
Bertsekas and J. N. Tsitsiklis, *Neuro-Dynamic Programming*, Athena Scientific, 1996 (not read;
unverified), also contains error bounds of this type. -/
theorem weightedMaxNorm_sub_le_of_greedy {Vs Vπ J : S → ℝ} {π : S → A} {ε' : ℝ} (hβ1 : β < 1)
    (hVs : bellman M 1 Vs = Vs) (hVπ : policyBellman M 1 π Vπ = Vπ)
    (hgreedy : weightedMaxNorm ξ (bellman M 1 J - policyBellman M 1 π J) ≤ ε') :
    weightedMaxNorm ξ (Vs - Vπ) ≤ (2 * β * weightedMaxNorm ξ (Vs - J) + ε') / (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  have hε' : 0 ≤ ε' := (weightedMaxNorm_nonneg hξ _).trans hgreedy
  rcases isEmpty_or_nonempty S with hS | hS
  · simp only [weightedMaxNorm, Real.iSup_of_isEmpty, mul_zero, zero_add]
    positivity
  have hβ0 : 0 ≤ β := beta_nonneg hp hξ hcontr
  set e := weightedMaxNorm ξ (Vs - J)
  set d := weightedMaxNorm ξ (Vs - Vπ)
  have he0 : 0 ≤ e := weightedMaxNorm_nonneg hξ _
  have hd0 : 0 ≤ d := weightedMaxNorm_nonneg hξ _
  have hVJ := sub_le_of_weightedMaxNorm_le hξ (le_refl e)
  have hVV := sub_le_of_weightedMaxNorm_le hξ (le_refl d)
  have hg := sub_le_of_weightedMaxNorm_le hξ hgreedy
  have hpt : ∀ s, |(Vs - Vπ) s| ≤ ξ s * (2 * β * e + ε' + β * d) := fun s => by
    have hVs' := congrFun hVs s
    have hVπ' := congrFun hVπ s
    have h1 := bellman_one_sub_le hp hcontr he0 (fun y => (hVJ y).1) s
    have h2 := (hg s).1
    have h3 := policyBellman_one_sub_le hp hcontr π he0 (fun y => (hVJ y).2) s
    have h4 := policyBellman_one_sub_le hp hcontr π hd0 (fun y => (hVV y).1) s
    have h5 := policyBellman_one_sub_le hp hcontr π hd0 (fun y => (hVV y).2) s
    have h6 := policyBellman_le_bellman (M := M) (γ := 1) π Vs s
    simp only [Pi.sub_apply] at h2 ⊢
    have hξs := (hξ s).le
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hβ0 he0, mul_nonneg hξs (mul_nonneg hβ0 he0),
      mul_nonneg hξs hε']
  have hdle : d ≤ 2 * β * e + ε' + β * d := weightedMaxNorm_le hξ (by positivity) hpt
  rw [le_div_iff₀ h1β]
  linarith

/-! ### The two methods -/

omit hp hξ hcontr [Fintype S] [Fintype A] [Nonempty A] in
-- Unrolling `x (k + 1) ≤ β x k + (1 - β) c`.
private theorem le_of_succ_le {x : ℕ → ℝ} {c : ℝ} (hβ0 : 0 ≤ β)
    (h : ∀ k, x (k + 1) ≤ β * x k + (1 - β) * c) : ∀ k, x k ≤ β ^ k * x 0 + (1 - β ^ k) * c
  | 0 => by simp
  | k + 1 => by
    have ih := le_of_succ_le hβ0 h k
    calc x (k + 1) ≤ β * x k + (1 - β) * c := h k
      _ ≤ β * (β ^ k * x 0 + (1 - β ^ k) * c) + (1 - β) * c := by gcongr
      _ = β ^ (k + 1) * x 0 + (1 - β ^ (k + 1)) * c := by ring

omit hp hξ hcontr [Fintype S] [Fintype A] [Nonempty A] in
-- A nonnegative sequence below a convergent one has its limit superior below the limit.
private theorem limsup_le_of_le_of_tendsto {f g : ℕ → ℝ} {b : ℝ} (hf : ∀ k, 0 ≤ f k)
    (hle : ∀ k, f k ≤ g k) (hg : Tendsto g atTop (𝓝 b)) : limsup f atTop ≤ b := by
  have hlow : IsCoboundedUnder (· ≤ ·) atTop f := isCoboundedUnder_le_of_le atTop hf
  refine le_of_forall_pos_le_add fun η hη => limsup_le_of_le hlow ?_
  filter_upwards [hg.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη))] with k hk
  exact (hle k).trans hk.le

-- A solution of `T_π V = V` lies below a solution of `T V = V`.
private theorem le_of_policyBellman_eq {Vs V : S → ℝ} {π : S → A} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hVs : bellman M 1 Vs = Vs) (hV : policyBellman M 1 π V = V) (s : S) : V s ≤ Vs s := by
  set n := weightedMaxNorm ξ (fun s => max (V s - Vs s) 0)
  have hn0 : 0 ≤ n := weightedMaxNorm_nonneg hξ _
  have hpt : ∀ y, V y - Vs y ≤ ξ y * (β * n) := fun y => by
    have h1 := bellman_one_sub_le hp hcontr hn0 (fun y => sub_le_posPart hξ V Vs y) y
    have h2 := policyBellman_le_bellman (M := M) (γ := 1) π V y
    rw [congrFun hV y] at h2
    rw [congrFun hVs y] at h1
    linarith
  have hn : n ≤ β * n := posPart_le hξ (by positivity) hpt
  have hn' : n = 0 := le_antisymm (by nlinarith) hn0
  have h0 : V s - Vs s ≤ n * ξ s := sub_le_posPart hξ V Vs s
  rw [hn', zero_mul] at h0
  linarith

-- One step of approximate policy iteration.
private theorem weightedMaxNorm_sub_le_succ {Vs V V' J : S → ℝ} {π π' : S → A} {ε ε' : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hVs : bellman M 1 Vs = Vs) (hV : policyBellman M 1 π V = V)
    (hV' : policyBellman M 1 π' V' = V') (hJ : weightedMaxNorm ξ (J - V) ≤ ε)
    (hgreedy : weightedMaxNorm ξ (bellman M 1 J - policyBellman M 1 π' J) ≤ ε') :
    weightedMaxNorm ξ (Vs - V') ≤
      β * weightedMaxNorm ξ (Vs - V) + (2 * β * ε + ε') / (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  have hε : 0 ≤ ε := (weightedMaxNorm_nonneg hξ _).trans hJ
  have hε' : 0 ≤ ε' := (weightedMaxNorm_nonneg hξ _).trans hgreedy
  set b := 2 * β * ε + ε'
  have hb : 0 ≤ b := by positivity
  have hJV := sub_le_of_weightedMaxNorm_le hξ hJ
  have hg := sub_le_of_weightedMaxNorm_le hξ hgreedy
  -- The rule `π'` is greedy for `V` up to `b`.
  have hTV : ∀ s, bellman M 1 V s ≤ policyBellman M 1 π' V s + b * ξ s := fun s => by
    have h1 := bellman_one_sub_le hp hcontr hε (fun y => (hJV y).2) s
    have h2 := (hg s).1
    have h3 := policyBellman_one_sub_le hp hcontr π' hε (fun y => (hJV y).1) s
    simp only [b]
    linarith
  -- The new value is not much worse than the old one.
  set m := weightedMaxNorm ξ (fun s => max (V s - V' s) 0)
  have hm0 : 0 ≤ m := weightedMaxNorm_nonneg hξ _
  have hmV := sub_le_posPart hξ V V'
  have hm : m ≤ b / (1 - β) := by
    have hpt : ∀ y, V y - V' y ≤ ξ y * (β * m + b) := fun y => by
      have h1 := policyBellman_le_bellman (M := M) (γ := 1) π V y
      rw [congrFun hV y] at h1
      have h2 := policyBellman_one_sub_le hp hcontr π' hm0 hmV y
      rw [congrFun hV' y] at h2
      have := hTV y
      nlinarith
    have hle : m ≤ β * m + b := posPart_le hξ (by positivity) hpt
    rw [le_div_iff₀ h1β]
    linarith
  -- The loss of the new rule.
  set e := weightedMaxNorm ξ (Vs - V)
  have he0 : 0 ≤ e := weightedMaxNorm_nonneg hξ _
  have hsV := sub_le_of_weightedMaxNorm_le hξ (le_refl e)
  have hpt : ∀ s, |(Vs - V') s| ≤ ξ s * (β * e + b / (1 - β)) := fun s => by
    have h1 := bellman_one_sub_le hp hcontr he0 (fun y => (hsV y).1) s
    rw [congrFun hVs s] at h1
    have h2 := hTV s
    have h3 := policyBellman_one_sub_le hp hcontr π' hm0 hmV s
    rw [congrFun hV' s] at h3
    have h4 := le_of_policyBellman_eq hp hξ hcontr hβ0 hβ1 hVs hV' s
    have h5 : β * m * ξ s ≤ β * (b / (1 - β)) * ξ s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hβ0) (hξ s).le
    have h6 : b + β * (b / (1 - β)) = b / (1 - β) := by
      field_simp
      ring
    have h7 : 0 ≤ ξ s * (β * e + b / (1 - β)) :=
      mul_nonneg (hξ s).le (add_nonneg (mul_nonneg hβ0 he0) (div_nonneg hb h1β.le))
    have h8 : ξ s * (β * e + b / (1 - β)) =
        β * e * ξ s + b * ξ s + β * (b / (1 - β)) * ξ s := by
      field_simp
      ring
    rw [Pi.sub_apply, abs_le]
    constructor
    · linarith
    · linarith
  exact weightedMaxNorm_le hξ (add_nonneg (mul_nonneg hβ0 he0) (div_nonneg hb h1β.le)) hpt

/-- **If nonnegative transition weights contract a weighted maximum norm by a factor
$0 \le \beta < 1$, approximate value and policy iteration with step errors $\varepsilon$ and
greedy errors $\varepsilon'$ have the finite-time and asymptotic error bounds of the discounted
case in that norm.**

Let $M$ be a Markov decision process with a finite set of states $S$, a nonempty finite set of
actions, real rewards $r(s, a)$ and nonnegative transition weights $p(s, a, y)$, with any row sums.
Let $\xi$ be a positive function on the states and $0 \le \beta < 1$ with
$\sum_y p(s, a, y)\, \xi(y) \le \beta\, \xi(s)$ for all states $s$ and actions $a$. Write
$\|u\|_\xi = \max_s |u(s)| / \xi(s)$ ($0$ when there are no states), $T$ for the undiscounted
Bellman optimality operator $(TV)(s) = \max_a \bigl(r(s, a) + \sum_y p(s, a, y) V(y)\bigr)$ and
$T_\pi$ for the Bellman operator of a decision rule $\pi$. Let $V^*$ be a real function on the
states with $TV^* = V^*$, let $\varepsilon, \varepsilon'$ be real, let $J_0, J_1, \dots$ be real
functions on the states, let $\pi_0, \pi_1, \dots$ be decision rules, and let $U_0, U_1, \dots$ be
real functions on the states with $T_{\pi_k} U_k = U_k$ for every $k$: $U_k$ is the value of
$\pi_k$.

1. Approximate value iteration: if $\|J_{k+1} - T J_k\|_\xi \le \varepsilon$ and
   $\|T J_k - T_{\pi_k} J_k\|_\xi \le \varepsilon'$ for every $k$, then for every $k$,
   $\|V^* - U_k\|_\xi$ is at most
   $\bigl(2\beta (\beta^k \|V^* - J_0\|_\xi + (1 - \beta^k)\, \varepsilon / (1 - \beta)) +
   \varepsilon'\bigr) / (1 - \beta)$, and
   $\limsup_k \|V^* - U_k\|_\xi \le (2\beta\varepsilon/(1 - \beta) + \varepsilon')/(1 - \beta)$.
2. Approximate policy iteration: if $\|J_k - U_k\|_\xi \le \varepsilon$ and
   $\|T J_k - T_{\pi_{k+1}} J_k\|_\xi \le \varepsilon'$ for every $k$, then for every $k$,
   $\|V^* - U_k\|_\xi \le \beta^k \|V^* - U_0\|_\xi + (1 - \beta^k)
   (2\beta\varepsilon + \varepsilon')/(1 - \beta)^2$, and
   $\limsup_k \|V^* - U_k\|_\xi \le (2\beta\varepsilon + \varepsilon')/(1 - \beta)^2$.

Source: the asymptotic bound of item 1 and the value iteration step are D. P. Bertsekas, *Abstract
Dynamic Programming*, 3rd edition, Athena Scientific, 2022, Proposition 2.3.2, equation (2.20), p.
68, and equation (2.21) in its proof, pp. 68–69; the asymptotic bound of item 2 is Proposition
2.4.3, equation (2.24), p. 73, with the policy iteration step of Proposition 2.4.4, equation (2.25),
p. 74 (not read; unverified). These results are stated there for monotone models that are
contractions in a weighted sup norm (Assumptions 2.1.1 and 2.1.2), which the conditions $p \ge 0$
and $\sum_y p(s, a, y)\, \xi(y) \le \beta\, \xi(s)$ give. For a discounted process ($p = \gamma P$
with $P$ stochastic, $\xi = 1$, $\beta = \gamma$) and $\varepsilon' = 0$, the asymptotic bound of
item 1 is also R. Munos, *Performance Bounds in Lp-norm for Approximate Value Iteration*, SIAM
Journal on Control and Optimization 46(2), 541–561, 2007, equation (2.2) (not read; unverified), and
that of item 2 is D. P. Bertsekas, *Approximate policy iteration: a survey and some new methods*,
Journal of Control Theory and Applications 9(3), 310–335, 2011, equation (42) (not read;
unverified). D. P. Bertsekas and J. N. Tsitsiklis, *Neuro-Dynamic Programming*, Athena Scientific,
1996 (not read; unverified), also contains error bounds of this type. Derived here: the finite-time
bounds of items 1 and 2, by unrolling the one-step inequalities. -/
theorem weightedMaxNorm_approximateDynamicProgramming_le {Vs : S → ℝ} {ε ε' : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hVs : bellman M 1 Vs = Vs) :
    (∀ (J U : ℕ → S → ℝ) (π : ℕ → S → A), (∀ k, policyBellman M 1 (π k) (U k) = U k) →
      (∀ k, weightedMaxNorm ξ (J (k + 1) - bellman M 1 (J k)) ≤ ε) →
      (∀ k, weightedMaxNorm ξ (bellman M 1 (J k) - policyBellman M 1 (π k) (J k)) ≤ ε') →
      (∀ k, weightedMaxNorm ξ (Vs - U k) ≤ (2 * β * (β ^ k * weightedMaxNorm ξ (Vs - J 0) +
        (1 - β ^ k) * (ε / (1 - β))) + ε') / (1 - β)) ∧
      limsup (fun k => weightedMaxNorm ξ (Vs - U k)) atTop ≤
        (2 * β * (ε / (1 - β)) + ε') / (1 - β)) ∧
    (∀ (J U : ℕ → S → ℝ) (π : ℕ → S → A), (∀ k, policyBellman M 1 (π k) (U k) = U k) →
      (∀ k, weightedMaxNorm ξ (J k - U k) ≤ ε) →
      (∀ k, weightedMaxNorm ξ (bellman M 1 (J k) - policyBellman M 1 (π (k + 1)) (J k)) ≤
        ε') →
      (∀ k, weightedMaxNorm ξ (Vs - U k) ≤ β ^ k * weightedMaxNorm ξ (Vs - U 0) +
        (1 - β ^ k) * ((2 * β * ε + ε') / (1 - β) ^ 2)) ∧
      limsup (fun k => weightedMaxNorm ξ (Vs - U k)) atTop ≤
        (2 * β * ε + ε') / (1 - β) ^ 2) := by
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  have hpow : Tendsto (fun k : ℕ => β ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  refine ⟨fun J U π hU hstep hgreedy => ?_, fun J U π hU hJ hgreedy => ?_⟩
  · -- Approximate value iteration.
    have hε : 0 ≤ ε := (weightedMaxNorm_nonneg hξ _).trans (hstep 0)
    have hrec : ∀ k, weightedMaxNorm ξ (Vs - J (k + 1)) ≤
        β * weightedMaxNorm ξ (Vs - J k) + (1 - β) * (ε / (1 - β)) := fun k => by
      rw [mul_div_cancel₀ _ h1β.ne']
      set e := weightedMaxNorm ξ (Vs - J k)
      have he0 : 0 ≤ e := weightedMaxNorm_nonneg hξ _
      have hVJ := sub_le_of_weightedMaxNorm_le hξ (le_refl e)
      have hs := sub_le_of_weightedMaxNorm_le hξ (hstep k)
      refine weightedMaxNorm_le hξ (by positivity) fun s => ?_
      have h1 := bellman_one_sub_le hp hcontr he0 (fun y => (hVJ y).1) s
      have h2 := bellman_one_sub_le hp hcontr he0 (fun y => (hVJ y).2) s
      rw [congrFun hVs s] at h1 h2
      have h3 := hs s
      simp only [Pi.sub_apply] at h3 ⊢
      rw [abs_le]
      constructor <;> nlinarith [h3.1, h3.2]
    have hJk : ∀ k, weightedMaxNorm ξ (Vs - J k) ≤
        β ^ k * weightedMaxNorm ξ (Vs - J 0) + (1 - β ^ k) * (ε / (1 - β)) :=
      le_of_succ_le (x := fun k => weightedMaxNorm ξ (Vs - J k)) hβ0 hrec
    have hbound : ∀ k, weightedMaxNorm ξ (Vs - U k) ≤ (2 * β * (β ^ k *
        weightedMaxNorm ξ (Vs - J 0) + (1 - β ^ k) * (ε / (1 - β))) + ε') / (1 - β) := fun k =>
      (weightedMaxNorm_sub_le_of_greedy hp hξ hcontr hβ1 hVs (hU k) (hgreedy k)).trans
        (by gcongr; exact hJk k)
    refine ⟨hbound, limsup_le_of_le_of_tendsto (fun k => weightedMaxNorm_nonneg hξ _) hbound ?_⟩
    have := (((hpow.mul_const (weightedMaxNorm ξ (Vs - J 0))).add
      ((hone.sub hpow).mul_const (ε / (1 - β)))).const_mul (2 * β)).add_const ε'
    simpa only [zero_mul, sub_zero, one_mul, zero_add] using this.div_const (1 - β)
  · -- Approximate policy iteration.
    have hstep : ∀ k, weightedMaxNorm ξ (Vs - U (k + 1)) ≤ β * weightedMaxNorm ξ (Vs - U k) +
        (1 - β) * ((2 * β * ε + ε') / (1 - β) ^ 2) := fun k => by
      have h := weightedMaxNorm_sub_le_succ hp hξ hcontr hβ0 hβ1 hVs (hU k) (hU (k + 1)) (hJ k)
        (hgreedy k)
      have hc : (1 - β) * ((2 * β * ε + ε') / (1 - β) ^ 2) = (2 * β * ε + ε') / (1 - β) := by
        field_simp
      rwa [hc]
    have hbound : ∀ k, weightedMaxNorm ξ (Vs - U k) ≤ β ^ k * weightedMaxNorm ξ (Vs - U 0) +
        (1 - β ^ k) * ((2 * β * ε + ε') / (1 - β) ^ 2) :=
      le_of_succ_le (x := fun k => weightedMaxNorm ξ (Vs - U k)) hβ0 hstep
    refine ⟨hbound, limsup_le_of_le_of_tendsto (fun k => weightedMaxNorm_nonneg hξ _) hbound ?_⟩
    have := (hpow.mul_const (weightedMaxNorm ξ (Vs - U 0))).add
      ((hone.sub hpow).mul_const ((2 * β * ε + ε') / (1 - β) ^ 2))
    simpa only [zero_mul, sub_zero, one_mul, zero_add] using this

end Cslib.Algorithms.Lean.MarkovDecision
