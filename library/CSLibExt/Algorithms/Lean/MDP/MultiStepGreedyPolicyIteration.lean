/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIteration
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Multi-step greedy policy iteration

Policy iteration with `h`-step lookahead evaluates the current policy `πₖ`, then takes for `πₖ₊₁`
a policy that is greedy for `T^{h-1} V^{πₖ}`: it plays the first action of a best plan of `h`
steps with terminal value `V^{πₖ}`. For `h = 1` this is policy iteration. Over the setting of
`ValueIteration.lean` (finite states and actions, stochastic transitions, real rewards,
`0 ≤ γ < 1`):

* `optimalValue_sub_policyValue_multiStepPI_le`: with an evaluation error `ε` and an error `ε'`
  in the lookahead step, the loss `V* - V^{πₖ}` is at most
  `γ ^ (h k) ‖V* - V^{π₀}‖ + (1 - γ ^ (h k)) (2 γ ^ h ε + ε') / ((1 - γ) (1 - γ ^ h))` in every
  state, and its lim sup in sup norm is at most `(2 γ ^ h ε + ε') / ((1 - γ) (1 - γ ^ h))`. With
  `ε = ε' = 0` the rate is `γ ^ h`; for `h = 1` and `ε' = 0` the lim sup bound is the bound
  `2 γ ε / (1 - γ) ^ 2` of `limsup_dist_optimalValue_policyValue_le`.
* `kappaGreedy_policyImprovement`: the geometric version. For `κ ∈ [0, 1]`, `T_κ W` is the
  optimal value of the process `kappaMDP M γ κ W` with rewards
  `r(s, a) + γ (1 - κ) Σ_y P(y | s, a) W(y)` and discount `κ γ`. It is a contraction of modulus
  `ξ = γ (1 - κ) / (1 - κ γ)` with fixed point `V*`, and a policy greedy for that process at
  `W = V^π` improves on `π` and is `ξ` times closer to optimal.

## References

* Y. Efroni, G. Dalal, B. Scherrer and S. Mannor, *Beyond the One-Step Greedy Approach in
  Reinforcement Learning*, Proceedings of the 35th International Conference on Machine Learning,
  PMLR 80 (2018), 1387–1396.
* Y. Efroni, G. Dalal, B. Scherrer and S. Mannor, *Multiple-Step Greedy Policies in Approximate
  and Online Reinforcement Learning*, Advances in Neural Information Processing Systems 31 (2018).
* Y. Efroni, G. Dalal, B. Scherrer and S. Mannor, *How to Combine Tree-Search Methods in
  Reinforcement Learning*, Proceedings of the AAAI Conference on Artificial Intelligence 33(01)
  (2019), 3494–3501.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

/-! ### Depth `h` -/

section Depth

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
include hM hγ0 hγ1

omit hγ1 in
-- `n` steps of value iteration multiply a uniform bound on a difference by `γ ^ n`.
private theorem abs_valueIteration_sub_le {V W : S → ℝ} {d : ℝ} (h : ∀ s, |V s - W s| ≤ d) :
    ∀ (n : ℕ) (s : S),
      |valueIteration M γ n V s - valueIteration M γ n W s| ≤ γ ^ n * d
  | 0, s => by simpa [valueIteration] using h s
  | n + 1, s => by
    simp only [valueIteration, Function.iterate_succ_apply']
    have := abs_bellman_sub_le hM hγ0 (abs_valueIteration_sub_le h n) s
    simp only [valueIteration] at this
    rw [pow_succ', mul_assoc]
    exact this

-- Value iteration from the value of a policy increases.
private theorem valueIteration_policyValue_le (π : S → A) :
    ∀ n : ℕ, valueIteration M γ n (policyValue M γ hM hγ0 hγ1 π) ≤
      bellman M γ (valueIteration M γ n (policyValue M γ hM hγ0 hγ1 π))
  | 0 => by
    have h := policyBellman_le_bellman (M := M) (γ := γ) π (policyValue M γ hM hγ0 hγ1 π)
    rwa [policyBellman_policyValue hM hγ0 hγ1] at h
  | n + 1 => by
    simp only [valueIteration, Function.iterate_succ_apply'] at *
    exact bellman_mono hM hγ0 (valueIteration_policyValue_le π n)

-- One step: a policy `π'` that is `(n + 1)`-step greedy within `ε'` for an estimate `V` within
-- `ε` of the value of `π` loses at most
-- `γ ^ (n + 1) ‖V* - V^π‖ + (2 γ ^ (n + 1) ε + ε') / (1 - γ)`.
private theorem optimalValue_sub_policyValue_step_le {π π' : S → A} {V : S → ℝ} {ε ε' : ℝ}
    (n : ℕ) (hV : ∀ s, |V s - policyValue M γ hM hγ0 hγ1 π s| ≤ ε)
    (hπ' : ∀ s, bellman M γ (valueIteration M γ n V) s - ε' ≤
      policyBellman M γ π' (valueIteration M γ n V) s) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π' s ≤
      γ ^ (n + 1) * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) +
        (2 * γ ^ (n + 1) * ε + ε') / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  -- `U = T^n V^π` and `Ub = T^n V`
  have h1 := abs_valueIteration_sub_le hM hγ0 hV n
  have h2 := abs_policyBellman_sub_le hM hγ0 π' h1
  have h3 := abs_bellman_sub_le hM hγ0 h1
  have hck : (2 * γ ^ (n + 1) * ε + ε') + γ * ((2 * γ ^ (n + 1) * ε + ε') / (1 - γ)) =
      (2 * γ ^ (n + 1) * ε + ε') / (1 - γ) := by field_simp; ring
  -- `T_{π'} U ≥ T U - c`
  have hT : ∀ s, bellman M γ (valueIteration M γ n (policyValue M γ hM hγ0 hγ1 π)) s -
      (2 * γ ^ (n + 1) * ε + ε') ≤
        policyBellman M γ π' (valueIteration M γ n (policyValue M γ hM hγ0 hγ1 π)) s :=
    fun s => by
      have := hπ' s
      have := (abs_le.1 (h2 s)).2
      have := (abs_le.1 (h3 s)).1
      rw [pow_succ']
      linarith
  set c := 2 * γ ^ (n + 1) * ε + ε'
  set k := c / (1 - γ)
  set U := valueIteration M γ n (policyValue M γ hM hγ0 hγ1 π)
  -- `U - k ≤ V^{π'}`
  have hsub : (fun s => U s - k) ≤ policyValue M γ hM hγ0 hγ1 π' := by
    refine le_policyValue_of_le_policyBellman hM hγ0 hγ1 π' fun s => ?_
    have h4 := policyBellman_sub_le hM hγ0 π' (V := U) (W := fun s => U s - k) (m := k)
      (fun s' => by simp) s
    have h5 := hT s
    have h6 := valueIteration_policyValue_le hM hγ0 hγ1 π n s
    linarith
  have hq : ∀ s, policyBellman M γ π' U s - γ * k ≤ policyValue M γ hM hγ0 hγ1 π' s :=
    fun s => by
      have h4 := policyBellman_sub_le hM hγ0 π' (V := U) (W := policyValue M γ hM hγ0 hγ1 π')
        (m := k) (fun s' => by linarith [hsub s']) s
      have h5 := congrFun (policyBellman_policyValue hM hγ0 hγ1 π') s
      linarith
  -- `V* = T^{n+1} V*` and `T^{n+1}` is a `γ ^ (n + 1)`-contraction
  have hfix : valueIteration M γ (n + 1) (optimalValue M γ hM hγ0 hγ1) =
      optimalValue M γ hM hγ0 hγ1 :=
    Function.iterate_fixed (bellman_optimalValue hM hγ0 hγ1) (n + 1)
  have hd := abs_valueIteration_sub_le hM hγ0
    (d := dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π)) (fun s => by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) s)
    (n + 1) s
  rw [hfix] at hd
  have hU : valueIteration M γ (n + 1) (policyValue M γ hM hγ0 hγ1 π) s = bellman M γ U s := by
    simp only [U, valueIteration, Function.iterate_succ_apply']
  rw [hU] at hd
  have := (abs_le.1 hd).2
  have := hT s
  have := hq s
  linarith

end Depth

/-- **Multi-step greedy policy iteration with errors.** Let $S$ and $\mathcal A$ be finite sets of
states and actions, $\mathcal A$ nonempty, with real rewards $r(s, a)$ and transition probabilities
$P(y \mid s, a)$, and let $0 \le \gamma < 1$. For a function $V$ on the states let
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_y P(y \mid s, a) V(y)\bigr)$, and for a
deterministic policy $\pi$ let
$(T_\pi V)(s) = r(s, \pi(s)) + \gamma \sum_y P(y \mid s, \pi(s)) V(y)$. The value $V^\pi$ of $\pi$
is the fixed point of $T_\pi$, the optimal value $V^*$ is the fixed point of $T$, and
$\lVert V \rVert_\infty = \max_s |V(s)|$, which is $0$ when there is no state. Let $T^j$ denote
$j$ applications of $T$.

Fix a depth $h \ge 1$ and two reals $\varepsilon$ and $\varepsilon'$. Let $\pi_0, \pi_1, \dots$ be
deterministic policies and $V_0, V_1, \dots$ functions on the states such that, for every $k$
and every state $s$, $|V_k(s) - V^{\pi_k}(s)| \le \varepsilon$ and
$(T_{\pi_{k+1}} T^{h-1} V_k)(s) \ge (T^h V_k)(s) - \varepsilon'$. So $V_k$ estimates the value of
$\pi_k$, and $\pi_{k+1}$ plays, within $\varepsilon'$, the first action of a best plan of $h$
steps with terminal value $V_k$. Let $c = (2 \gamma^h \varepsilon + \varepsilon') / (1 - \gamma)$.
Then:
1. for every $k$ and every state $s$,
   $V^*(s) - V^{\pi_{k+1}}(s) \le \gamma^h \lVert V^* - V^{\pi_k} \rVert_\infty + c$;
2. for every $k$ and every state $s$,
   $V^*(s) - V^{\pi_k}(s) \le \gamma^{hk} \lVert V^* - V^{\pi_0} \rVert_\infty +
   (1 - \gamma^{hk})\, c / (1 - \gamma^h)$;
3. if there is at least one state, then
   $\limsup_{k \to \infty} \lVert V^* - V^{\pi_k} \rVert_\infty \le c / (1 - \gamma^h)$.

With $\varepsilon = \varepsilon' = 0$ the loss decreases at the rate $\gamma^h$. With $h = 1$
and $\varepsilon' = 0$ the bound of item 3 is $2 \gamma \varepsilon / (1 - \gamma)^2$.

Source: derived here, except for item 3 and one case of item 1. Item 3 is Theorem 4 of Y. Efroni, G.
Dalal, B. Scherrer and S. Mannor, *How to Combine Tree-Search Methods in Reinforcement Learning*,
Proceedings of the AAAI Conference on Artificial Intelligence 33(01) (2019), 3494–3501, for its
method hλ-PI with $\lambda = 1$, whose evaluation step gives the value of the new policy up to an
error $\varepsilon$ (read: Section 6, with Definition 2, Algorithm 3, Theorem 4 and its proof, and
Section 7, arXiv:1809.01843v2). There the errors are assumed nonnegative, and the finite bound of
that theorem starts from the initial estimate shifted by a constant; item 2, and item 1 with errors,
are derived here. With $\varepsilon = \varepsilon' = 0$, item 1 is, in sup norm, Lemma 2 of Y.
Efroni, G. Dalal, B. Scherrer and S. Mannor, *Beyond the One-Step Greedy Approach in Reinforcement
Learning*, Proceedings of the 35th International Conference on Machine Learning, PMLR 80 (2018),
1387–1396 (read: Lemma 2 and its proof, arXiv:1802.03654v3). With $h = 1$ and $\varepsilon' = 0$,
item 3 is also the asymptotic error bound of approximate policy iteration of D. P. Bertsekas,
*Approximate policy iteration: a survey and some new methods*, J. Control Theory Appl. 9(3) (2011),
310–335, Section 3, Eq. (42) (not read; unverified). Background: Y. Efroni, G. Dalal, B. Scherrer
and S. Mannor, *Multiple-Step Greedy Policies in Approximate and Online Reinforcement Learning*,
Advances in Neural Information Processing Systems 31 (2018) (read: Theorem 1 and the statements of
Section 6, arXiv:1805.07956v2). -/
theorem optimalValue_sub_policyValue_multiStepPI_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {h : ℕ} (hh : 1 ≤ h) {π : ℕ → S → A} {V : ℕ → S → ℝ} {ε ε' : ℝ}
    (hV : ∀ k s, |V k s - policyValue M γ hM hγ0 hγ1 (π k) s| ≤ ε)
    (hπ : ∀ k s, bellman M γ (valueIteration M γ (h - 1) (V k)) s - ε' ≤
      policyBellman M γ (π (k + 1)) (valueIteration M γ (h - 1) (V k)) s) :
    (∀ k s, optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (π (k + 1)) s ≤
      γ ^ h * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (π k)) +
        (2 * γ ^ h * ε + ε') / (1 - γ)) ∧
    (∀ k s, optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (π k) s ≤
      γ ^ (h * k) * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (π 0)) +
        (1 - γ ^ (h * k)) * (2 * γ ^ h * ε + ε') / ((1 - γ) * (1 - γ ^ h))) ∧
    (Nonempty S → limsup (fun k => dist (optimalValue M γ hM hγ0 hγ1)
        (policyValue M γ hM hγ0 hγ1 (π k))) atTop ≤
      (2 * γ ^ h * ε + ε') / ((1 - γ) * (1 - γ ^ h))) := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hπ
  set Vs := optimalValue M γ hM hγ0 hγ1
  set Vp : ℕ → S → ℝ := fun k => policyValue M γ hM hγ0 hγ1 (π k)
  set c := 2 * γ ^ (n + 1) * ε + ε'
  set C := c / (1 - γ)
  set q := γ ^ (n + 1)
  have h1γ : 0 < 1 - γ := by linarith
  have hq0 : 0 ≤ q := pow_nonneg hγ0 _
  have hq1 : q < 1 := pow_lt_one₀ hγ0 hγ1 (by omega)
  have h1q : 0 < 1 - q := by linarith
  have hstep : ∀ k s, Vs s - Vp (k + 1) s ≤ q * dist Vs (Vp k) + C := fun k s =>
    optimalValue_sub_policyValue_step_le hM hγ0 hγ1 n (hV k) (hπ k) s
  -- with a state, the errors are nonnegative and the distances follow a recursion
  have hrec : Nonempty S → (0 ≤ C) ∧
      ∀ k, dist Vs (Vp k) ≤ q ^ k * dist Vs (Vp 0) + (1 - q ^ k) * C / (1 - q) := by
    intro hS
    obtain ⟨s₀⟩ := hS
    have hε : 0 ≤ ε := (abs_nonneg _).trans (hV 0 s₀)
    have hε' : 0 ≤ ε' := by
      have := hπ 0 s₀
      have := policyBellman_le_bellman (M := M) (γ := γ) (π 1) (valueIteration M γ n (V 0)) s₀
      linarith
    have hC : 0 ≤ C := div_nonneg (by positivity) h1γ.le
    refine ⟨hC, fun k => ?_⟩
    induction k with
    | zero => simp
    | succ k ih =>
      have hd : dist Vs (Vp (k + 1)) ≤ q * dist Vs (Vp k) + C := by
        refine (dist_pi_le_iff (by positivity)).2 fun s => ?_
        have := policyValue_le_optimalValue hM hγ0 hγ1 (π (k + 1)) s
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        exact hstep k s
      calc dist Vs (Vp (k + 1)) ≤ q * dist Vs (Vp k) + C := hd
        _ ≤ q * (q ^ k * dist Vs (Vp 0) + (1 - q ^ k) * C / (1 - q)) + C := by gcongr
        _ = q ^ (k + 1) * dist Vs (Vp 0) + (1 - q ^ (k + 1)) * C / (1 - q) := by
          field_simp
          ring
  have hCc : ∀ x : ℝ, x * C / (1 - q) = x * c / ((1 - γ) * (1 - q)) := fun x => by
    simp only [C]; field_simp
  refine ⟨fun k s => hstep k s, fun k s => ?_, fun hS => ?_⟩
  · obtain ⟨-, hk⟩ := hrec ⟨s⟩
    rw [pow_mul, ← hCc]
    calc Vs s - Vp k s ≤ dist Vs (Vp k) := (le_abs_self _).trans (by
          rw [← Real.dist_eq]; exact dist_le_pi_dist Vs (Vp k) s)
      _ ≤ _ := hk k
  · obtain ⟨hC, hk⟩ := hrec hS
    have hbound : ∀ k, dist Vs (Vp k) ≤ q ^ k * dist Vs (Vp 0) + C / (1 - q) := fun k => by
      refine (hk k).trans ?_
      have : (1 - q ^ k) * C / (1 - q) ≤ C / (1 - q) := by
        rw [mul_div_assoc]
        exact mul_le_of_le_one_left (div_nonneg hC h1q.le)
          (by linarith [pow_nonneg hq0 k])
      linarith
    have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun k => dist Vs (Vp k)) :=
      isCoboundedUnder_le_of_le atTop fun k => dist_nonneg
    have heq : C / (1 - q) = c / ((1 - γ) * (1 - q)) := by
      simpa using hCc 1
    rw [← heq]
    refine le_of_forall_pos_le_add fun η hη => limsup_le_of_le hcob ?_
    have ht : Tendsto (fun k => q ^ k * dist Vs (Vp 0)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (dist Vs (Vp 0))
    filter_upwards [ht.eventually (gt_mem_nhds hη)] with k hk'
    linarith [hbound k]

/-! ### Geometric depth -/

-- The process looked at by a `κ`-greedy step from `W`: the transitions of `M` and the rewards
-- `r(s, a) + γ (1 - κ) Σ_y P(y | s, a) W(y)`. It is used with the discount `κ γ`.
@[nolint docBlame]
noncomputable def kappaMDP (M : MDP S A ℝ) (γ κ : ℝ) (W : S → ℝ) : MDP S A ℝ where
  reward s a := M.reward s a + γ * (1 - κ) * ∑ y, M.prob s a y * W y
  prob := M.prob

-- `T_κ W`: the optimal value of `kappaMDP M γ κ W` with the discount `κ γ`.
@[nolint docBlame]
noncomputable def kappaBellman (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (W : S → ℝ) : S → ℝ :=
  optimalValue (kappaMDP M γ κ W) (κ * γ) hM (mul_nonneg hκ0 hγ0)
    (lt_of_le_of_lt (mul_le_of_le_one_left hγ0 hκ1) hγ1)

omit [Fintype A] [Nonempty A] in
-- A Q-value of `kappaMDP M γ κ W` with discount `κ γ` at `V` is a Q-value of `M` with discount
-- `γ` at `(1 - κ) W + κ V`.
private theorem qValue_kappaMDP (κ : ℝ) (W V : S → ℝ) (s : S) :
    qValue (kappaMDP M γ κ W) (κ * γ) V s = qValue M γ (fun y => (1 - κ) * W y + κ * V y) s := by
  funext a
  simp only [qValue, kappaMDP]
  have h : ∑ y, M.prob s a y * ((1 - κ) * W y + κ * V y) =
      (1 - κ) * ∑ y, M.prob s a y * W y + κ * ∑ y, M.prob s a y * V y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h]
  ring

-- The same identity for the Bellman optimality operator.
private theorem bellman_kappaMDP (κ : ℝ) (W V : S → ℝ) :
    bellman (kappaMDP M γ κ W) (κ * γ) V = bellman M γ (fun y => (1 - κ) * W y + κ * V y) := by
  funext s
  simp only [bellman, qValue_kappaMDP]

omit [Fintype A] [Nonempty A] in
-- The same identity for the Bellman operator of a policy.
private theorem policyBellman_kappaMDP (κ : ℝ) (π : S → A) (W V : S → ℝ) :
    policyBellman (kappaMDP M γ κ W) (κ * γ) π V =
      policyBellman M γ π (fun y => (1 - κ) * W y + κ * V y) := by
  funext s
  simp only [policyBellman, qValue_kappaMDP]

/-- **Policy improvement with geometric lookahead.** Let $S$ and $\mathcal A$ be finite sets of
states and actions, $\mathcal A$ nonempty, with real rewards $r(s, a)$ and transition probabilities
$P(y \mid s, a)$, and let $0 \le \gamma < 1$. For a function $V$ on the states let
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_y P(y \mid s, a) V(y)\bigr)$, and for a
deterministic policy $\pi$ let
$(T_\pi V)(s) = r(s, \pi(s)) + \gamma \sum_y P(y \mid s, \pi(s)) V(y)$. The value $V^\pi$ of $\pi$
is the fixed point of $T_\pi$, the optimal value $V^*$ is the fixed point of $T$, and
$\lVert V \rVert_\infty = \max_s |V(s)|$, which is $0$ when there is no state.

Let $0 \le \kappa \le 1$. For a function $W$ on the states let $M_\kappa(W)$ be the process with
the same states, actions and transition probabilities, the rewards
$r(s, a) + \gamma (1 - \kappa) \sum_y P(y \mid s, a) W(y)$ and the discount $\kappa \gamma$, and let
$T_\kappa W$ be its optimal value. Let $\xi = \gamma (1 - \kappa) / (1 - \kappa \gamma)$. Then:
1. $\lVert T_\kappa U - T_\kappa W \rVert_\infty \le \xi \lVert U - W \rVert_\infty$ for all
   functions $U$ and $W$ on the states;
2. $T_\kappa V^* = V^*$;
3. let $\pi$ and $\pi'$ be deterministic policies such that, in every state $s$, the action
   $\pi'(s)$ maximizes over $a$ the quantity
   $r(s, a) + \gamma (1 - \kappa) \sum_y P(y \mid s, a) V^\pi(y) +
   \kappa \gamma \sum_y P(y \mid s, a) (T_\kappa V^\pi)(y)$, that is, $\pi'$ is greedy for the
   optimal value of $M_\kappa(V^\pi)$ in that process. Then
   $V^\pi \le T_\kappa V^\pi \le V^{\pi'}$ in every state, and
   $\lVert V^* - V^{\pi'} \rVert_\infty \le \xi \lVert V^* - V^\pi \rVert_\infty$.

For $\kappa = 0$, $T_\kappa$ is $T$ and item 3 is the improvement step of policy iteration; for
$\kappa = 1$, $T_\kappa W = V^*$ for every $W$ and $\pi'$ is optimal.

Source: Y. Efroni, G. Dalal, B. Scherrer and S. Mannor, *Beyond the One-Step Greedy Approach in
Reinforcement Learning*, Proceedings of the 35th International Conference on Machine Learning,
PMLR 80 (2018), 1387–1396 (read: Section 4 and Appendix D, arXiv:1802.03654v3). Items 1 and 2
are in Lemma 4. In item 3, the inequalities $V^\pi \le T_\kappa V^\pi \le V^{\pi'}$ are in the
proof of Lemma 5, whose statement is $V^\pi \le V^{\pi'}$, and the last bound is the step of
Lemma 6, stated there for the sequence of policies of the method. -/
theorem kappaGreedy_policyImprovement (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (∀ U W : S → ℝ, dist (kappaBellman M γ hM hγ0 hγ1 hκ0 hκ1 U)
        (kappaBellman M γ hM hγ0 hγ1 hκ0 hκ1 W) ≤ γ * (1 - κ) / (1 - κ * γ) * dist U W) ∧
    kappaBellman M γ hM hγ0 hγ1 hκ0 hκ1 (optimalValue M γ hM hγ0 hγ1) =
      optimalValue M γ hM hγ0 hγ1 ∧
    ∀ π π' : S → A,
      policyBellman (kappaMDP M γ κ (policyValue M γ hM hγ0 hγ1 π)) (κ * γ) π'
          (kappaBellman M γ hM hγ0 hγ1 hκ0 hκ1 (policyValue M γ hM hγ0 hγ1 π)) =
        bellman (kappaMDP M γ κ (policyValue M γ hM hγ0 hγ1 π)) (κ * γ)
          (kappaBellman M γ hM hγ0 hγ1 hκ0 hκ1 (policyValue M γ hM hγ0 hγ1 π)) →
      policyValue M γ hM hγ0 hγ1 π ≤
          kappaBellman M γ hM hγ0 hγ1 hκ0 hκ1 (policyValue M γ hM hγ0 hγ1 π) ∧
        kappaBellman M γ hM hγ0 hγ1 hκ0 hκ1 (policyValue M γ hM hγ0 hγ1 π) ≤
          policyValue M γ hM hγ0 hγ1 π' ∧
        dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π') ≤
          γ * (1 - κ) / (1 - κ * γ) *
            dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) := by
  have hκγ0 : 0 ≤ κ * γ := mul_nonneg hκ0 hγ0
  have hκγ1 : κ * γ < 1 := lt_of_le_of_lt (mul_le_of_le_one_left hγ0 hκ1) hγ1
  have h1κγ : 0 < 1 - κ * γ := by linarith
  have h1κ : 0 ≤ 1 - κ := by linarith
  set T := kappaBellman M γ hM hγ0 hγ1 hκ0 hκ1
  set ξ := γ * (1 - κ) / (1 - κ * γ)
  have hξ : 0 ≤ ξ := div_nonneg (mul_nonneg hγ0 h1κ) h1κγ.le
  -- `T W = T((1 - κ) W + κ T W)`
  have hfix : ∀ W, T W = bellman M γ (fun y => (1 - κ) * W y + κ * T W y) := fun W => by
    have h : bellman (kappaMDP M γ κ W) (κ * γ) (T W) = T W :=
      bellman_optimalValue (M := kappaMDP M γ κ W) (γ := κ * γ) hM hκγ0 hκγ1
    rw [bellman_kappaMDP] at h
    exact h.symm
  have hcon : ∀ U W : S → ℝ, dist (T U) (T W) ≤ ξ * dist U W := fun U W => by
    have hmix : ∀ y, |((1 - κ) * U y + κ * T U y) - ((1 - κ) * W y + κ * T W y)| ≤
        (1 - κ) * dist U W + κ * dist (T U) (T W) := fun y => by
      have hu : |U y - W y| ≤ dist U W := by
        rw [← Real.dist_eq]; exact dist_le_pi_dist U W y
      have hx : |T U y - T W y| ≤ dist (T U) (T W) := by
        rw [← Real.dist_eq]; exact dist_le_pi_dist (T U) (T W) y
      calc |((1 - κ) * U y + κ * T U y) - ((1 - κ) * W y + κ * T W y)|
          = |(1 - κ) * (U y - W y) + κ * (T U y - T W y)| := by ring_nf
        _ ≤ |(1 - κ) * (U y - W y)| + |κ * (T U y - T W y)| := abs_add_le _ _
        _ = (1 - κ) * |U y - W y| + κ * |T U y - T W y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1κ, abs_of_nonneg hκ0]
        _ ≤ _ := by gcongr
    have hd : dist (T U) (T W) ≤ γ * ((1 - κ) * dist U W + κ * dist (T U) (T W)) := by
      refine (dist_pi_le_iff (by positivity)).2 fun s => ?_
      have h := abs_bellman_sub_le hM hγ0 hmix s
      rw [← congrFun (hfix U) s, ← congrFun (hfix W) s] at h
      rwa [Real.dist_eq]
    simp only [ξ]
    rw [div_mul_eq_mul_div, le_div_iff₀ h1κγ]
    linarith
  set Vs := optimalValue M γ hM hγ0 hγ1
  have hstar : T Vs = Vs := by
    have h : (fun y => (1 - κ) * Vs y + κ * Vs y) = Vs := funext fun y => by ring
    refine (eq_optimalValue_of_bellman_eq (M := kappaMDP M γ κ Vs) (γ := κ * γ) hM hκγ0 hκγ1
      ?_).symm
    rw [bellman_kappaMDP, h, bellman_optimalValue hM hγ0 hγ1]
  refine ⟨hcon, hstar, fun π π' hπ' => ?_⟩
  set Vp := policyValue M γ hM hγ0 hγ1 π
  -- `V^π` is also the value of `π` in `kappaMDP M γ κ V^π`
  have hp : Vp = policyValue (kappaMDP M γ κ Vp) (κ * γ) hM hκγ0 hκγ1 π := by
    have h : (fun y => (1 - κ) * Vp y + κ * Vp y) = Vp := funext fun y => by ring
    refine eq_policyValue_of_policyBellman_eq (M := kappaMDP M γ κ Vp) (γ := κ * γ) hM hκγ0
      hκγ1 π ?_
    rw [policyBellman_kappaMDP, h, policyBellman_policyValue hM hγ0 hγ1]
  have h1 : Vp ≤ T Vp :=
    hp.le.trans (policyValue_le_optimalValue (M := kappaMDP M γ κ Vp) (γ := κ * γ) hM hκγ0
      hκγ1 π)
  -- `T V^π = T_{π'}((1 - κ) V^π + κ T V^π) ≤ T_{π'}(T V^π)`
  have hZ : T Vp = policyBellman M γ π' (fun y => (1 - κ) * Vp y + κ * T Vp y) := by
    have h : bellman (kappaMDP M γ κ Vp) (κ * γ) (T Vp) = T Vp :=
      bellman_optimalValue (M := kappaMDP M γ κ Vp) (γ := κ * γ) hM hκγ0 hκγ1
    rw [← hπ', policyBellman_kappaMDP] at h
    exact h.symm
  have hmix : (fun y => (1 - κ) * Vp y + κ * T Vp y) ≤ T Vp := fun y => by
    have := mul_le_mul_of_nonneg_left (h1 y) h1κ
    linarith
  have h2 : T Vp ≤ policyValue M γ hM hγ0 hγ1 π' :=
    le_policyValue_of_le_policyBellman hM hγ0 hγ1 π' fun s =>
      (congrFun hZ s).le.trans (policyBellman_mono hM hγ0 π' hmix s)
  refine ⟨h1, h2, (dist_pi_le_iff (mul_nonneg hξ dist_nonneg)).2 fun s => ?_⟩
  have h3 := hcon Vs Vp
  rw [hstar] at h3
  have h4 : |Vs s - T Vp s| ≤ dist Vs (T Vp) := by
    rw [← Real.dist_eq]; exact dist_le_pi_dist Vs (T Vp) s
  have h5 := policyValue_le_optimalValue hM hγ0 hγ1 π' s
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith [(abs_le.1 h4).2, h2 s]

end Cslib.Algorithms.Lean.MarkovDecision
