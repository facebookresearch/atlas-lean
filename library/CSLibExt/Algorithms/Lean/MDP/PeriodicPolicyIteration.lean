/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIteration
public import CSLibExt.Algorithms.Lean.MDP.MarkovPolicy
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Approximate policy iteration with periodic policies

Approximate policy iteration evaluates the current policy up to an error $\varepsilon$ and takes a
decision rule greedy for the estimate. The variant studied here keeps a period $m \ge 1$: from
decision rules $\pi_0, \pi_1, \dots$, it evaluates at step $k \ge m-1$ the periodic policy that
plays $\pi_k, \pi_{k-1}, \dots, \pi_{k-m+1}$ and then repeats this block, and takes $\pi_{k+1}$
greedy for the estimate up to an error $\varepsilon'$. Write $v_k$ for the value of the periodic
policy evaluated at step $k$ and $V^*$ for the optimal value. Under the hypotheses of the theorems,
each update from step $k \ge m-1$ to step $k+1$ satisfies $$\|V^* - v_{k+1}\| \le \gamma \|V^* -
v_k\| + \frac{2\gamma\varepsilon + \varepsilon'}{1 - \gamma^m}.$$ If the error bounds hold at every
step $k \ge m-1$, the limit superior of the losses is at most $(2\gamma\varepsilon + \varepsilon') /
((1 - \gamma)(1 - \gamma^m))$. For $m = 1$ and exact greedy steps ($\varepsilon' = 0$) this is the
bound $2\gamma\varepsilon/(1 - \gamma)^2$ of approximate policy iteration; the factor $(1 -
\gamma)/(1 - \gamma^m)$ is the gain of the period.

## References

* B. Scherrer and B. Lesner, *On the Use of Non-Stationary Policies for Stationary
  Infinite-Horizon Markov Decision Processes*, Advances in Neural Information Processing Systems
  25, 2012; arXiv:1211.6898, Section 5, Theorem 4 and Lemma 2.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology

variable {S A : Type*} [Fintype S] {M : MDP S A ℝ} {γ : ℝ}

/-! ### Stages of a Markov policy -/

-- An `(a + b)`-stage value is an `a`-stage value whose terminal value is a `b`-stage value of
-- the policy shifted by `a` stages.
private theorem nStageValue_add' (π : ℕ → S → A) (a b : ℕ) (V : S → ℝ) :
    nStageValue M γ π (a + b) V =
      nStageValue M γ π a (nStageValue M γ (fun k => π (k + a)) b V) := by
  induction a generalizing π with
  | zero => simp only [Nat.zero_add, Nat.add_zero]; rfl
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    change policyBellman M γ (π 0) (nStageValue M γ (fun k => π (k + 1)) (a + b) V) =
      policyBellman M γ (π 0) (nStageValue M γ (fun k => π (k + 1)) a _)
    rw [ih]
    simp only [add_assoc]

-- An `N`-stage value depends only on the first `N` decision rules.
private theorem nStageValue_congr' :
    ∀ (N : ℕ) {π π' : ℕ → S → A}, (∀ k < N, π k = π' k) → ∀ V : S → ℝ,
      nStageValue M γ π N V = nStageValue M γ π' N V
  | 0, _, _, _, _ => rfl
  | N + 1, π, π', h, V => by
    change policyBellman M γ (π 0) (nStageValue M γ (fun k => π (k + 1)) N V) =
      policyBellman M γ (π' 0) (nStageValue M γ (fun k => π' (k + 1)) N V)
    rw [h 0 (by omega), nStageValue_congr' N (fun k hk => h (k + 1) (by omega)) V]

-- A one-sided bound on the difference of two terminal values passes to the `N`-stage values,
-- multiplied by `γ ^ N`.
private theorem nStageValue_sub_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) :
    ∀ (N : ℕ) (σ : ℕ → S → A) {V W : S → ℝ} {d : ℝ}, (∀ s, V s - W s ≤ d) →
      ∀ s, nStageValue M γ σ N V s - nStageValue M γ σ N W s ≤ γ ^ N * d
  | 0, _, V, W, d, h, s => by
    change V s - W s ≤ γ ^ 0 * d
    simpa using h s
  | N + 1, σ, V, W, d, h, s => by
    have ih := nStageValue_sub_le hM hγ0 N (fun k => σ (k + 1)) h
    have := policyBellman_sub_le hM hγ0 (σ 0) ih s
    change policyBellman M γ (σ 0) (nStageValue M γ (fun k => σ (k + 1)) N V) s -
      policyBellman M γ (σ 0) (nStageValue M γ (fun k => σ (k + 1)) N W) s ≤ _
    rw [pow_succ']
    linarith

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
include hM hγ0 hγ1

-- The value of a Markov policy that repeats with period `m` is a fixed point of its first `m`
-- stages.
private theorem nStageValue_markovValue_of_periodic' [Finite A] {σ : ℕ → S → A} {m : ℕ}
    (hσ : ∀ k, σ (k + m) = σ k) :
    nStageValue M γ σ m (markovValue M γ σ) = markovValue M γ σ := by
  have h1 : Tendsto (fun N => nStageValue M γ σ m (nStageValue M γ σ N 0)) atTop
      (𝓝 (markovValue M γ σ)) := by
    refine ((tendsto_nStageValue hM hγ0 hγ1 σ 0).comp (tendsto_add_atTop_nat m)).congr
      fun N => ?_
    simp only [Function.comp_apply]
    rw [add_comm, nStageValue_add', funext hσ]
  have hL : LipschitzWith ⟨γ ^ m, pow_nonneg hγ0 m⟩ (nStageValue M γ σ m) :=
    LipschitzWith.of_dist_le_mul fun V W => dist_nStageValue_le hM hγ0 hγ1 σ m V W
  exact tendsto_nhds_unique
    (hL.continuous.continuousAt.tendsto.comp (tendsto_nStageValue hM hγ0 hγ1 σ 0)) h1

/-! ### One step of the method -/

variable [Fintype A] [Nonempty A]

-- One step: with an estimate within `ε` of the value `v_k` of the periodic policy at step `k` and
-- a rule `π (k + 1)` greedy for it up to `ε'`, the loss of the next periodic policy satisfies
-- `‖V* - v_{k+1}‖ ≤ γ ‖V* - v_k‖ + (2 γ ε + ε') / (1 - γ ^ m)`.
private theorem dist_optimalValue_markovValue_succ_le {π : ℕ → S → A} {J : S → ℝ} {ε ε' : ℝ}
    {m k : ℕ} (hm : 0 < m) (hmk : m ≤ k + 1)
    (heval : dist J (markovValue M γ fun t => π (k - t % m)) ≤ ε)
    (hgreedy : dist (bellman M γ J) (policyBellman M γ (π (k + 1)) J) ≤ ε') :
    dist (optimalValue M γ hM hγ0 hγ1) (markovValue M γ fun t => π (k + 1 - t % m)) ≤
      γ * dist (optimalValue M γ hM hγ0 hγ1) (markovValue M γ fun t => π (k - t % m)) +
        (2 * γ * ε + ε') / (1 - γ ^ m) := by
  set Vs := optimalValue M γ hM hγ0 hγ1
  set σ : ℕ → S → A := fun t => π (k - t % m)
  set σ' : ℕ → S → A := fun t => π (k + 1 - t % m)
  set v := markovValue M γ σ
  set v' := markovValue M γ σ'
  set C := nStageValue M γ σ' m
  set e := dist Vs v
  set β := 2 * γ * ε + ε'
  have hε0 : 0 ≤ ε := dist_nonneg.trans heval
  have hε'0 : 0 ≤ ε' := dist_nonneg.trans hgreedy
  have hβ0 : 0 ≤ β := by positivity
  have hpm : 0 < 1 - γ ^ m := sub_pos.2 (pow_lt_one₀ hγ0 hγ1 hm.ne')
  have hJv : ∀ s, |J s - v s| ≤ ε := fun s => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist J v s).trans heval
  have hgr : ∀ s, bellman M γ J s ≤ policyBellman M γ (π (k + 1)) J s + ε' := fun s => by
    have := (dist_le_pi_dist _ _ s).trans hgreedy
    rw [Real.dist_eq] at this
    linarith [le_abs_self (bellman M γ J s - policyBellman M γ (π (k + 1)) J s)]
  -- Every rule does at most `2 γ ε + ε'` better than `π (k + 1)` on `v`.
  have happrox : ∀ (μ : S → A) s,
      policyBellman M γ μ v s ≤ policyBellman M γ (π (k + 1)) v s + β := fun μ s => by
    have h1 := policyBellman_sub_le hM hγ0 μ (V := v) (W := J) (m := ε)
      (fun s => by linarith [neg_abs_le (J s - v s), hJv s]) s
    have h2 := policyBellman_le_bellman (M := M) (γ := γ) μ J s
    have h3 := policyBellman_sub_le hM hγ0 (π (k + 1)) (V := J) (W := v) (m := ε)
      (fun s => by linarith [le_abs_self (J s - v s), hJv s]) s
    linarith [hgr s]
  -- The blocks of the two periodic policies.
  have hσ : ∀ t, σ (t + m) = σ t := fun t => by simp [σ, Nat.add_mod_right]
  have hσ' : ∀ t, σ' (t + m) = σ' t := fun t => by simp [σ', Nat.add_mod_right]
  have hfix : nStageValue M γ σ m v = v := nStageValue_markovValue_of_periodic' hM hγ0 hγ1 hσ
  have hfix' : C v' = v' := nStageValue_markovValue_of_periodic' hM hγ0 hγ1 hσ'
  have hI : policyBellman M γ (π (k + 1)) v = C (policyBellman M γ (π (k + 1 - m)) v) := by
    set ρ : ℕ → S → A := fun t => π (k + 1 - t)
    have hL : policyBellman M γ (π (k + 1)) (nStageValue M γ σ m v) =
        nStageValue M γ ρ (m + 1) v := by
      change _ = policyBellman M γ (ρ 0) (nStageValue M γ (fun t => ρ (t + 1)) m v)
      congr 1
      exact nStageValue_congr' m (fun t ht => by
        simp only [σ, ρ, Nat.mod_eq_of_lt ht]
        congr 1
        omega) v
    have hR : nStageValue M γ ρ (m + 1) v =
        C (policyBellman M γ (π (k + 1 - m)) v) := by
      rw [nStageValue_succ]
      exact nStageValue_congr' m (fun t ht => by simp [σ', ρ, Nat.mod_eq_of_lt ht]) _
    rw [← hL, hfix] at hR
    exact hR
  set u := policyBellman M γ (π (k + 1 - m)) v
  -- The rotated policy is not much better than the next one.
  set d : ℝ := dist (fun s => max (u s - v' s) 0) 0
  have hd0 : 0 ≤ d := dist_nonneg
  have hud : ∀ s, u s - v' s ≤ d := fun s => by
    have := dist_le_pi_dist (fun s => max (u s - v' s) 0) 0 s
    rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_of_nonneg (le_max_right _ _)] at this
    exact (le_max_left _ _).trans this
  have hCud : ∀ s, C u s - C v' s ≤ γ ^ m * d := nStageValue_sub_le hM hγ0 m σ' hud
  have hdβ : d ≤ β / (1 - γ ^ m) := by
    have hpt : ∀ s, u s - v' s ≤ γ ^ m * d + β := fun s => by
      have h1 := happrox (π (k + 1 - m)) s
      rw [hI] at h1
      have h2 := congrFun hfix' s
      linarith [hCud s]
    have hle : d ≤ γ ^ m * d + β := by
      refine (dist_pi_le_iff (by positivity)).2 fun s => ?_
      rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_of_nonneg (le_max_right _ _)]
      exact max_le (hpt s) (by positivity)
    rw [le_div_iff₀ hpm]
    linarith
  -- The loss of the next periodic policy.
  have hpt : ∀ s, Vs s - v' s ≤ γ * e + β / (1 - γ ^ m) := fun s => by
    have hVs : policyBellman M γ (greedy M γ Vs) Vs = Vs := by
      rw [policyBellman_greedy, bellman_optimalValue hM hγ0 hγ1]
    have h1 := policyBellman_sub_le hM hγ0 (greedy M γ Vs) (V := Vs) (W := v) (m := e)
      (fun s => by
        have := (dist_le_pi_dist Vs v s)
        rw [Real.dist_eq] at this
        linarith [le_abs_self (Vs s - v s)]) s
    rw [hVs] at h1
    have h2 := happrox (greedy M γ Vs) s
    rw [hI] at h2
    have h3 := congrFun hfix' s
    have h4 : γ ^ m * d ≤ γ ^ m * (β / (1 - γ ^ m)) :=
      mul_le_mul_of_nonneg_left hdβ (pow_nonneg hγ0 m)
    have h5 : β + γ ^ m * (β / (1 - γ ^ m)) = β / (1 - γ ^ m) := by
      field_simp
      ring
    linarith [hCud s]
  refine (dist_pi_le_iff (add_nonneg (mul_nonneg hγ0 dist_nonneg) (by positivity))).2
    fun s => ?_
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (markovValue_le_optimalValue hM hγ0 hγ1 σ' s))]
  exact hpt s

/-! ### The bounds -/

/-- **Approximate policy iteration with periodic policies.** Let $M$ be a Markov decision process
with a finite set of states, a nonempty finite set of actions, real rewards $r(s, a)$ and transition
probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let $0 \le \gamma <
1$. Write $T$ for its Bellman optimality operator, $(TV)(s) = \max_a \bigl(r(s, a) + \gamma
\sum_{s'} P(s, a, s') V(s')\bigr)$, $T_\mu$ for the Bellman operator of a decision rule $\mu$ (a map
from states to actions), $V^*$ for the optimal value and $\|W\| = \max_s |W(s)|$ for the sup norm,
taken to be $0$ when the state set is empty. Let $m \ge 1$ and let $\pi_0, \pi_1, \dots$ be decision
rules. For $k \ge m - 1$, let $v_k$ be the value of the periodic policy that plays $\pi_k,
\pi_{k-1}, \dots, \pi_{k-m+1}$ and then repeats this block (it uses the rule $\pi_{k - (t \bmod m)}$
at stage $t$), that is, the limit as $N \to \infty$ of its $N$-stage values $T_{\sigma_0}
T_{\sigma_1} \cdots T_{\sigma_{N-1}} 0$, where $\sigma_t$ is the rule it uses at stage $t$. Let $n
\ge m - 1$, let $\varepsilon$ and $\varepsilon'$ be real, and let $J_k$, for $m - 1 \le k < n$, be
real functions on the states with $\|J_k - v_k\| \le \varepsilon$ and $\|T J_k - T_{\pi_{k+1}} J_k\|
\le \varepsilon'$: each estimate is within $\varepsilon$ of the value it estimates, and each new
rule is greedy for it up to $\varepsilon'$. Then $$\|V^* - v_n\| \le \gamma^{n+1-m} \|V^* -
v_{m-1}\| + (1 - \gamma^{n+1-m}) \frac{2\gamma\varepsilon + \varepsilon'}{(1 - \gamma)(1 -
\gamma^m)}.$$

Source: B. Scherrer and B. Lesner, *On the Use of Non-Stationary Policies for Stationary
Infinite-Horizon Markov Decision Processes*, Advances in Neural Information Processing Systems
25, 2012; arXiv:1211.6898, Section 5, Theorem 4 (read), with the rules indexed from $1$ and for
exact greedy steps, $\varepsilon' = 0$. The error $\varepsilon'$ of the greedy step is added
here, and the proof is that of the source, written with one-sided bounds. -/
theorem dist_optimalValue_markovValue_periodicPolicyIteration_le {π : ℕ → S → A}
    {J : ℕ → S → ℝ} {ε ε' : ℝ} {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n + 1)
    (heval : ∀ k, m ≤ k + 1 → k < n →
      dist (J k) (markovValue M γ fun t => π (k - t % m)) ≤ ε)
    (hgreedy : ∀ k, m ≤ k + 1 → k < n →
      dist (bellman M γ (J k)) (policyBellman M γ (π (k + 1)) (J k)) ≤ ε') :
    dist (optimalValue M γ hM hγ0 hγ1) (markovValue M γ fun t => π (n - t % m)) ≤
      γ ^ (n + 1 - m) *
          dist (optimalValue M γ hM hγ0 hγ1) (markovValue M γ fun t => π (m - 1 - t % m)) +
        (1 - γ ^ (n + 1 - m)) * ((2 * γ * ε + ε') / ((1 - γ) * (1 - γ ^ m))) := by
  set Vs := optimalValue M γ hM hγ0 hγ1
  set e : ℕ → ℝ := fun k => dist Vs (markovValue M γ fun t => π (k - t % m))
  set b := (2 * γ * ε + ε') / ((1 - γ) * (1 - γ ^ m))
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  have hpm : 0 < 1 - γ ^ m := sub_pos.2 (pow_lt_one₀ hγ0 hγ1 hm.ne')
  have hb : (2 * γ * ε + ε') / (1 - γ ^ m) = (1 - γ) * b := by
    simp only [b]
    field_simp
  have hunroll : ∀ j, j ≤ n + 1 - m → e (m - 1 + j) ≤ γ ^ j * e (m - 1) + (1 - γ ^ j) * b := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hk : m - 1 + j < n := by omega
      have hstep := dist_optimalValue_markovValue_succ_le hM hγ0 hγ1 hm (by omega)
        (heval (m - 1 + j) (by omega) hk) (hgreedy (m - 1 + j) (by omega) hk)
      change e (m - 1 + j + 1) ≤ γ * e (m - 1 + j) + _ at hstep
      rw [hb] at hstep
      calc e (m - 1 + (j + 1)) = e (m - 1 + j + 1) := by rw [Nat.add_assoc]
        _ ≤ γ * e (m - 1 + j) + (1 - γ) * b := hstep
        _ ≤ γ * (γ ^ j * e (m - 1) + (1 - γ ^ j) * b) + (1 - γ) * b := by
            gcongr
            exact ih (by omega)
        _ = γ ^ (j + 1) * e (m - 1) + (1 - γ ^ (j + 1)) * b := by ring
  have h := hunroll (n + 1 - m) le_rfl
  rwa [show m - 1 + (n + 1 - m) = n by omega] at h

/-- **Asymptotic loss of approximate policy iteration with periodic policies.** Let $M$ be a Markov
decision process with a finite set of states, a nonempty finite set of actions, real rewards $r(s,
a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and
let $0 \le \gamma < 1$. Write $T$ for its Bellman optimality operator, $(TV)(s) = \max_a \bigl(r(s,
a) + \gamma \sum_{s'} P(s, a, s') V(s')\bigr)$, $T_\mu$ for the Bellman operator of a decision rule
$\mu$, $V^*$ for the optimal value and $\|W\| = \max_s |W(s)|$ for the sup norm, taken to be $0$
when the state set is empty. Let $m \ge 1$, let $\pi_0, \pi_1, \dots$ be decision rules and, for
every $k$, let $v_k$ be the value of the Markov policy that uses the rule $\pi_{k - (t \bmod m)}$ at
stage $t$, where $k - (t \bmod m)$ is $0$ when $t \bmod m > k$; for $k \ge m - 1$ it plays $\pi_k,
\pi_{k-1}, \dots, \pi_{k-m+1}$ and then repeats this block. Let $\varepsilon, \varepsilon'$ be real
and let $J_k$, for $k \ge m - 1$, be real functions on the states with $\|J_k - v_k\| \le
\varepsilon$ and $\|T J_k - T_{\pi_{k+1}} J_k\| \le \varepsilon'$. Then $$\limsup_{k \to \infty}
\|V^* - v_k\| \le \frac{2\gamma\varepsilon + \varepsilon'}{(1 - \gamma)(1 - \gamma^m)}.$$

Source: B. Scherrer and B. Lesner, *On the Use of Non-Stationary Policies for Stationary
Infinite-Horizon Markov Decision Processes*, Advances in Neural Information Processing Systems
25, 2012; arXiv:1211.6898, Section 5, the remark after Theorem 4 (read), for exact greedy steps.
The error $\varepsilon'$ of the greedy step is added here. -/
theorem limsup_dist_optimalValue_markovValue_periodicPolicyIteration_le {π : ℕ → S → A}
    {J : ℕ → S → ℝ} {ε ε' : ℝ} {m : ℕ} (hm : 0 < m)
    (heval : ∀ k, m ≤ k + 1 → dist (J k) (markovValue M γ fun t => π (k - t % m)) ≤ ε)
    (hgreedy : ∀ k, m ≤ k + 1 →
      dist (bellman M γ (J k)) (policyBellman M γ (π (k + 1)) (J k)) ≤ ε') :
    limsup (fun k => dist (optimalValue M γ hM hγ0 hγ1)
      (markovValue M γ fun t => π (k - t % m))) atTop ≤
        (2 * γ * ε + ε') / ((1 - γ) * (1 - γ ^ m)) := by
  set Vs := optimalValue M γ hM hγ0 hγ1
  set loss := fun k => dist Vs (markovValue M γ fun t => π (k - t % m))
  set b := (2 * γ * ε + ε') / ((1 - γ) * (1 - γ ^ m))
  set upper := fun k : ℕ => γ ^ (k + 1 - m) * loss (m - 1) + (1 - γ ^ (k + 1 - m)) * b
  have hle : ∀ k, m ≤ k + 1 → loss k ≤ upper k := fun k hk =>
    dist_optimalValue_markovValue_periodicPolicyIteration_le hM hγ0 hγ1 hm hk
      (fun j hj _ => heval j hj) (fun j hj _ => hgreedy j hj)
  have hp : Tendsto (fun k : ℕ => γ ^ (k + 1 - m)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).comp (tendsto_sub_atTop_nat m |>.comp
      (tendsto_add_atTop_nat 1))
  have ht : Tendsto upper atTop (𝓝 b) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have := (hp.mul_const (loss (m - 1))).add ((hone.sub hp).mul_const b)
    simpa only [zero_mul, sub_zero, one_mul, zero_add] using this
  have hlow : IsCoboundedUnder (· ≤ ·) atTop loss :=
    isCoboundedUnder_le_of_le atTop fun _ => dist_nonneg
  refine le_of_forall_pos_le_add fun η hη => limsup_le_of_le hlow ?_
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη)),
    eventually_ge_atTop m] with k hk hk'
  exact (hle k (by omega)).trans hk.le

end Cslib.Algorithms.Lean.MarkovDecision
