/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.MarkovPolicy
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Periodic policies from approximate value iteration

Approximate value iteration produces estimates $V_0, V_1, \dots$ of the optimal value $V^*$ of a
finite discounted Markov decision process, each within $\varepsilon$ in sup norm of the Bellman
image of the previous one, and decision rules $\pi_k$ greedy for $V_k$. Instead of the last greedy
rule alone, one may run the periodic policy that plays $\pi_n, \pi_{n-1}, \dots, \pi_{n-\ell+1}$
and then repeats this block. Its loss is at most
$$\frac{2\gamma}{1 - \gamma^\ell} \Bigl(\gamma^n \|V^* - V_0\| +
\frac{(1 - \gamma^n)\, \varepsilon}{1 - \gamma}\Bigr),$$
and its limit superior as $n \to \infty$ is at most
$2\gamma\varepsilon / ((1 - \gamma)(1 - \gamma^\ell))$. For $\ell = 1$ this is the bound for the
greedy rule; for large $\ell$ the factor $1/(1 - \gamma)^2$ of that bound becomes about
$1/(1 - \gamma)$.

## References

* B. Scherrer and B. Lesner, *On the Use of Non-Stationary Policies for Stationary
  Infinite-Horizon Markov Decision Processes*, Advances in Neural Information Processing Systems
  25, 2012, arXiv:1211.6898, Section 4, Theorem 2.
* R. Munos, *Performance Bounds in Lp-norm for Approximate Value Iteration*, SIAM Journal on
  Control and Optimization 46(2), 541–561 (2007), §2, equation (2.2) (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology

variable {S A : Type*} [Fintype S] {M : MDP S A ℝ} {γ : ℝ}

/-- **Periodic Markov policy built from the last decision rules.** Let $S$ and $\mathcal A$ be
sets, $\pi_0, \pi_1, \dots$ decision rules (maps from $S$ to $\mathcal A$), and $n$ and $\ell$
natural numbers. The periodic policy uses at stage $t$ the rule $\pi_{n - (t \bmod \ell)}$, where
$n - (t \bmod \ell)$ is $0$ when $t \bmod \ell > n$, and $t \bmod 0 = t$. For
$1 \le \ell \le n + 1$ it plays $\pi_n, \pi_{n-1}, \dots, \pi_{n-\ell+1}$ and then repeats this
block.

Source: B. Scherrer and B. Lesner, *On the Use of Non-Stationary Policies for Stationary
Infinite-Horizon Markov Decision Processes*, Advances in Neural Information Processing Systems 25,
2012, arXiv:1211.6898, Section 4, the periodic non-stationary policy built from the last $\ell$
greedy policies of approximate value iteration; adapted: the rules are indexed from $0$, and the
conventions for $t \bmod \ell > n$ and $\ell = 0$ are introduced here. -/
def periodicPolicy (π : ℕ → S → A) (n ℓ : ℕ) : ℕ → S → A := fun k => π (n - k % ℓ)

-- An `(a + b)`-stage value is an `a`-stage value whose terminal value is a `b`-stage value of
-- the policy shifted by `a` stages.
private theorem nStageValue_add (π : ℕ → S → A) (a b : ℕ) (V : S → ℝ) :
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
private theorem nStageValue_congr :
    ∀ (N : ℕ) {π π' : ℕ → S → A}, (∀ k < N, π k = π' k) → ∀ V : S → ℝ,
      nStageValue M γ π N V = nStageValue M γ π' N V
  | 0, _, _, _, _ => rfl
  | N + 1, π, π', h, V => by
    change policyBellman M γ (π 0) (nStageValue M γ (fun k => π (k + 1)) N V) =
      policyBellman M γ (π' 0) (nStageValue M γ (fun k => π' (k + 1)) N V)
    rw [h 0 (by omega), nStageValue_congr N (fun k hk => h (k + 1) (by omega)) V]

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
include hM hγ0 hγ1

-- The value of a Markov policy that repeats with period `ℓ` is a fixed point of its first `ℓ`
-- stages.
private theorem nStageValue_markovValue_of_periodic [Finite A] {σ : ℕ → S → A} {ℓ : ℕ}
    (hσ : ∀ k, σ (k + ℓ) = σ k) :
    nStageValue M γ σ ℓ (markovValue M γ σ) = markovValue M γ σ := by
  have h1 : Tendsto (fun N => nStageValue M γ σ ℓ (nStageValue M γ σ N 0)) atTop
      (𝓝 (markovValue M γ σ)) := by
    refine ((tendsto_nStageValue hM hγ0 hγ1 σ 0).comp (tendsto_add_atTop_nat ℓ)).congr
      fun N => ?_
    simp only [Function.comp_apply]
    rw [add_comm, nStageValue_add, funext hσ]
  have hL : LipschitzWith ⟨γ ^ ℓ, pow_nonneg hγ0 ℓ⟩ (nStageValue M γ σ ℓ) :=
    LipschitzWith.of_dist_le_mul fun V W => dist_nStageValue_le hM hγ0 hγ1 σ ℓ V W
  exact tendsto_nhds_unique
    (hL.continuous.continuousAt.tendsto.comp (tendsto_nStageValue hM hγ0 hγ1 σ 0)) h1

-- With Bellman errors at most `ε` before step `n`, the estimates up to step `n` approach the
-- optimal value at the rate of the exact iteration, up to the accumulated errors.
private theorem dist_optimalValue_le_of_steps [Fintype A] [Nonempty A] {V : ℕ → S → ℝ} {ε : ℝ}
    {n : ℕ} (hstep : ∀ k < n, dist (bellman M γ (V k)) (V (k + 1)) ≤ ε) :
    ∀ k ≤ n, dist (optimalValue M γ hM hγ0 hγ1) (V k) ≤
      γ ^ k * dist (optimalValue M γ hM hγ0 hγ1) (V 0) + (1 - γ ^ k) * (ε / (1 - γ))
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := dist_optimalValue_le_of_steps hstep k (by omega)
    have hT := (bellman_contracting hM hγ0 hγ1).dist_le_mul (optimalValue M γ hM hγ0 hγ1) (V k)
    rw [Real.coe_toNNReal γ hγ0, bellman_optimalValue hM hγ0 hγ1] at hT
    have hb : γ * (ε / (1 - γ)) + ε = ε / (1 - γ) := by
      field_simp [(sub_pos.2 hγ1).ne']
      ring
    calc _ ≤ γ * dist (optimalValue M γ hM hγ0 hγ1) (V k) + ε :=
          (dist_triangle _ _ _).trans (add_le_add hT (hstep k (by omega)))
      _ ≤ γ * (γ ^ k * dist (optimalValue M γ hM hγ0 hγ1) (V 0) + (1 - γ ^ k) * (ε / (1 - γ))) +
          ε := by gcongr
      _ = _ := by rw [pow_succ]; linear_combination hb

-- Composing the rules greedy for the estimates `m, …, m + j`, from the estimate `m`, stays within
-- `(γ - γ ^ (j + 1)) ε / (1 - γ)` of the Bellman image of the estimate `m + j`.
private theorem dist_bellman_nStageValue_le [Fintype A] [Nonempty A] {V : ℕ → S → ℝ}
    {π : ℕ → S → A} {ε : ℝ} {m : ℕ} :
    ∀ j : ℕ, (∀ k, m ≤ k → k < m + j → dist (bellman M γ (V k)) (V (k + 1)) ≤ ε) →
      (∀ k, m ≤ k → k ≤ m + j → policyBellman M γ (π k) (V k) = bellman M γ (V k)) →
      dist (bellman M γ (V (m + j))) (nStageValue M γ (fun k => π (m + j - k)) (j + 1) (V m)) ≤
        (γ - γ ^ (j + 1)) * (ε / (1 - γ))
  | 0, _, hgreedy => by
    change dist (bellman M γ (V (m + 0))) (policyBellman M γ (π (m + 0 - 0)) (V m)) ≤ _
    simp [hgreedy m le_rfl (by omega)]
  | j + 1, hstep, hgreedy => by
    have ih := dist_bellman_nStageValue_le j (fun k h1 h2 => hstep k h1 (by omega))
      (fun k h1 h2 => hgreedy k h1 (by omega))
    have hshift : (fun k => π (m + (j + 1) - (k + 1))) = fun k => π (m + j - k) :=
      funext fun k => by congr 1; omega
    change dist (bellman M γ (V (m + (j + 1))))
      (policyBellman M γ (π (m + (j + 1) - 0))
        (nStageValue M γ (fun k => π (m + (j + 1) - (k + 1))) (j + 1) (V m))) ≤ _
    rw [hshift, Nat.sub_zero, ← hgreedy (m + (j + 1)) (by omega) le_rfl]
    have hT := (policyBellman_contracting hM hγ0 hγ1 (π (m + (j + 1)))).dist_le_mul
      (V (m + (j + 1))) (nStageValue M γ (fun k => π (m + j - k)) (j + 1) (V m))
    rw [Real.coe_toNNReal γ hγ0] at hT
    have hb : γ * (ε / (1 - γ)) + ε = ε / (1 - γ) := by
      field_simp [(sub_pos.2 hγ1).ne']
      ring
    have hd := (dist_triangle (V (m + (j + 1))) (bellman M γ (V (m + j)))
      (nStageValue M γ (fun k => π (m + j - k)) (j + 1) (V m))).trans
      (add_le_add ((dist_comm _ _).trans_le (hstep (m + j) (by omega) (by omega))) ih)
    calc _ ≤ γ * (ε + (γ - γ ^ (j + 1)) * (ε / (1 - γ))) := hT.trans (by gcongr)
      _ = _ := by rw [pow_succ' γ (j + 1)]; linear_combination γ * hb

/-- **Loss of a periodic policy from approximate value iteration.** Let $M$ be a Markov decision
process with a finite set of states $S$, a nonempty finite set of actions, real rewards $r(s, a)$
and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$. Write $T$ for its Bellman optimality operator,
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s')\, V(s')\bigr)$, $T_\mu$ for the
Bellman operator of a decision rule $\mu$, a map from states to actions, $V^*$ for the optimal
value and $\|W\| = \max_s |W(s)|$ for the sup norm. Let $n$ and $\ell$ be natural numbers with
$1 \le \ell \le n + 1$, let $\varepsilon$ be real, and let $V_0, \dots, V_n$ be real functions on
the states with $\|TV_k - V_{k+1}\| \le \varepsilon$ for every $k < n$. Let $\pi_k$, for
$n - \ell < k \le n$, be decision rules greedy for $V_k$, that is, with $T_{\pi_k} V_k = T V_k$.
Let $U$ be the value of the Markov policy that uses the rule $\pi_{n - (t \bmod \ell)}$ at stage
$t$: it plays $\pi_n, \pi_{n-1}, \dots, \pi_{n-\ell+1}$ and then repeats this block, and
$U(s)$ is the limit as $N \to \infty$ of the $N$-stage values
$(T_{\sigma_0} T_{\sigma_1} \cdots T_{\sigma_{N-1}} 0)(s)$, where $\sigma_t$ is the rule used at
stage $t$. Then
$$\|V^* - U\| \le \frac{2\gamma}{1 - \gamma^\ell} \Bigl(\gamma^n \|V^* - V_0\| +
(1 - \gamma^n) \frac{\varepsilon}{1 - \gamma}\Bigr).$$

Source: B. Scherrer and B. Lesner, *On the Use of Non-Stationary Policies for Stationary
Infinite-Horizon Markov Decision Processes*, Advances in Neural Information Processing Systems 25,
2012, arXiv:1211.6898, Section 4, Theorem 2: the same bound (with $k$
and $m$ there equal to $n + 1$ and $\ell$ here), for a possibly infinite state space and
$0 < \gamma < 1$, with errors at most $\varepsilon$ at every step and every $\pi_k$ greedy for
$V_k$. The case $\gamma = 0$, and the hypotheses restricted to the errors before the step $n$ and
to the rules that are played, are derived here. -/
theorem dist_optimalValue_markovValue_periodicPolicy_le [Fintype A] [Nonempty A]
    {V : ℕ → S → ℝ} {π : ℕ → S → A} {ε : ℝ} {n ℓ : ℕ} (hℓ : 0 < ℓ) (hℓn : ℓ ≤ n + 1)
    (hstep : ∀ k < n, dist (bellman M γ (V k)) (V (k + 1)) ≤ ε)
    (hgreedy : ∀ k ≤ n, n < k + ℓ → policyBellman M γ (π k) (V k) = bellman M γ (V k)) :
    dist (optimalValue M γ hM hγ0 hγ1) (markovValue M γ (periodicPolicy π n ℓ)) ≤
      2 * γ / (1 - γ ^ ℓ) * (γ ^ n * dist (optimalValue M γ hM hγ0 hγ1) (V 0) +
        (1 - γ ^ n) * (ε / (1 - γ))) := by
  set Vs := optimalValue M γ hM hγ0 hγ1
  set σ := periodicPolicy π n ℓ
  set m := n + 1 - ℓ
  set b := ε / (1 - γ)
  set d := dist Vs (V 0)
  have hmn : m + (ℓ - 1) = n := by omega
  have hσ : ∀ k, σ (k + ℓ) = σ k := fun k => by simp [σ, periodicPolicy, Nat.add_mod_right]
  have hU : nStageValue M γ σ ℓ (markovValue M γ σ) = markovValue M γ σ :=
    nStageValue_markovValue_of_periodic hM hγ0 hγ1 hσ
  have hvalue := dist_optimalValue_le_of_steps hM hγ0 hγ1 hstep
  -- The first `ℓ` stages of the periodic policy are `T_{π n} ⋯ T_{π m}`.
  have hblock : ∀ W, nStageValue M γ σ ℓ W = nStageValue M γ (fun k => π (n - k)) ℓ W :=
    nStageValue_congr ℓ fun k hk => by simp [σ, periodicPolicy, Nat.mod_eq_of_lt hk]
  have h1 : dist Vs (bellman M γ (V n)) ≤ γ * (γ ^ n * d + (1 - γ ^ n) * b) := by
    have hT := (bellman_contracting hM hγ0 hγ1).dist_le_mul Vs (V n)
    rw [Real.coe_toNNReal γ hγ0, bellman_optimalValue hM hγ0 hγ1] at hT
    exact hT.trans (by gcongr; exact hvalue n le_rfl)
  have h2 : dist (bellman M γ (V n)) (nStageValue M γ σ ℓ (V m)) ≤ (γ - γ ^ ℓ) * b := by
    have := dist_bellman_nStageValue_le hM hγ0 hγ1 (V := V) (π := π) (ε := ε) (m := m) (ℓ - 1)
      (fun k _ h2 => hstep k (by omega)) (fun k h1 h2 => hgreedy k (by omega) (by omega))
    rw [hmn, Nat.sub_add_cancel hℓ] at this
    rwa [hblock]
  have h3 : dist (nStageValue M γ σ ℓ (V m)) (nStageValue M γ σ ℓ Vs) ≤
      γ ^ ℓ * (γ ^ m * d + (1 - γ ^ m) * b) :=
    (dist_nStageValue_le hM hγ0 hγ1 σ ℓ _ _).trans (by
      rw [dist_comm]
      gcongr
      exact hvalue m (by omega))
  have h4 : dist (nStageValue M γ σ ℓ Vs) (markovValue M γ σ) ≤
      γ ^ ℓ * dist Vs (markovValue M γ σ) := by
    calc _ = dist (nStageValue M γ σ ℓ Vs) (nStageValue M γ σ ℓ (markovValue M γ σ)) := by
          rw [hU]
      _ ≤ _ := dist_nStageValue_le hM hγ0 hγ1 σ ℓ _ _
  have hD := (dist_triangle Vs (nStageValue M γ σ ℓ Vs) (markovValue M γ σ)).trans (add_le_add
    ((dist_triangle4 Vs (bellman M γ (V n)) (nStageValue M γ σ ℓ (V m))
      (nStageValue M γ σ ℓ Vs)).trans (add_le_add (add_le_add h1 h2) h3)) h4)
  have hpow : γ ^ ℓ * γ ^ m = γ * γ ^ n := by
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  have hpos : 0 < 1 - γ ^ ℓ := sub_pos.2 (pow_lt_one₀ hγ0 hγ1 hℓ.ne')
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  linear_combination hD + (d - b) * hpow

/-- **Asymptotic loss of periodic policies from approximate value iteration.** Let $M$ be a Markov
decision process with a finite set of states $S$, a nonempty finite set of actions, real rewards
$r(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over
$s'$, and let $0 \le \gamma < 1$. Write $T$ for its Bellman optimality operator,
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s')\, V(s')\bigr)$, $T_\mu$ for the
Bellman operator of a decision rule $\mu$, $V^*$ for the optimal value and $\|W\| = \max_s |W(s)|$
for the sup norm. Let $\ell \ge 1$, let $\varepsilon$ be real, let $V_0, V_1, \dots$ be real
functions on the states with $\|TV_k - V_{k+1}\| \le \varepsilon$ for every $k$, and let
$\pi_0, \pi_1, \dots$ be decision rules with $T_{\pi_k} V_k = T V_k$ for every $k$. For each $n$,
let $U_n$ be the value of the Markov policy that uses the rule $\pi_{n - (t \bmod \ell)}$ at stage
$t$, where $n - (t \bmod \ell)$ is $0$ when $t \bmod \ell > n$; for $n + 1 \ge \ell$ it plays
$\pi_n, \pi_{n-1}, \dots, \pi_{n-\ell+1}$ and then repeats this block. Then
$$\limsup_{n \to \infty} \|V^* - U_n\| \le
\frac{2\gamma\varepsilon}{(1 - \gamma)(1 - \gamma^\ell)}.$$

Source: the limit $n \to \infty$ of the bound of B. Scherrer and B. Lesner, *On the Use of
Non-Stationary Policies for Stationary Infinite-Horizon Markov Decision Processes*, Advances in
Neural Information Processing Systems 25, 2012, arXiv:1211.6898, Section 4, Theorem 2; the paper
says after that theorem that its bound is better than the bound for the last greedy policy by the
factor $(1 - \gamma^\ell)/(1 - \gamma)$. For $\ell = 1$ the statement is also the approximate value
iteration policy loss cited as (Munos 2007, equation (2.2)) (not read; unverified), for policies
greedy for the estimates, with the bound $2\gamma\varepsilon/(1 - \gamma)^2$. -/
theorem limsup_dist_optimalValue_markovValue_periodicPolicy_le [Fintype A] [Nonempty A]
    {V : ℕ → S → ℝ} {π : ℕ → S → A} {ε : ℝ} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hstep : ∀ k, dist (bellman M γ (V k)) (V (k + 1)) ≤ ε)
    (hgreedy : ∀ k, policyBellman M γ (π k) (V k) = bellman M γ (V k)) :
    limsup (fun n => dist (optimalValue M γ hM hγ0 hγ1)
      (markovValue M γ (periodicPolicy π n ℓ))) atTop ≤
        2 * γ * ε / ((1 - γ) * (1 - γ ^ ℓ)) := by
  set Vs := optimalValue M γ hM hγ0 hγ1
  set loss := fun n => dist Vs (markovValue M γ (periodicPolicy π n ℓ))
  set upper := fun n : ℕ => 2 * γ / (1 - γ ^ ℓ) *
    (γ ^ n * dist Vs (V 0) + (1 - γ ^ n) * (ε / (1 - γ)))
  have hle : ∀ n, ℓ ≤ n + 1 → loss n ≤ upper n := fun n hn =>
    dist_optimalValue_markovValue_periodicPolicy_le hM hγ0 hγ1 hℓ hn (fun k _ => hstep k)
      (fun k _ _ => hgreedy k)
  have hp : Tendsto (fun n : ℕ => γ ^ n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1
  have ht : Tendsto upper atTop (𝓝 (2 * γ * ε / ((1 - γ) * (1 - γ ^ ℓ)))) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have ht' := ((hp.mul_const (dist Vs (V 0))).add
      ((hone.sub hp).mul_const (ε / (1 - γ)))).const_mul (2 * γ / (1 - γ ^ ℓ))
    have hconst : 2 * γ / (1 - γ ^ ℓ) * (ε / (1 - γ)) = 2 * γ * ε / ((1 - γ) * (1 - γ ^ ℓ)) := by
      rw [div_mul_div_comm, mul_comm (1 - γ ^ ℓ)]
    simpa only [upper, zero_mul, sub_zero, one_mul, zero_add, hconst] using ht'
  have hlow : IsCoboundedUnder (· ≤ ·) atTop loss :=
    isCoboundedUnder_le_of_le atTop fun _ => dist_nonneg
  refine le_of_forall_pos_le_add fun η hη => limsup_le_of_le hlow ?_
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη)),
    eventually_ge_atTop ℓ] with n hn hn'
  exact (hle n (by omega)).trans hn.le

end Cslib.Algorithms.Lean.MarkovDecision
