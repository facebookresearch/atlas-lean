/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIteration
public import MathlibExt.Probability.MarkovMixing
import MathlibExt.Probability.FiniteStatisticalDistance
import MathlibExt.Probability.FiniteTransport
import Mathlib.Data.Fintype.Order

/-!
# Two-sided bounds for value iteration and elimination of actions

For a finite discounted Markov decision process with Bellman operator `T = bellman M γ` and a
function `W` on the states whose Bellman residual `e = T W - W` lies between `l` and `u` in every
state (`optimalValue_bounds_of_residual`):

1. `T W + γ l / (1 - γ) ≤ V^π ≤ V* ≤ T W + γ u / (1 - γ)` for every policy `π` greedy for `W`,
   so the midpoint `T W + γ (l + u) / (2 (1 - γ))` is within `γ (u - l) / (2 (1 - γ))` of both;
2. an action `a` with `Q_W(s, a) < T W s - γ (u - l) / (1 - γ)` is not optimal in `s`:
   `Q*(s, a) < V* s`;
3. if every action but `π s` is eliminated by this test in every state `s`, then `π` is the only
   optimal policy.

Along value iteration `W n = T^[n] W₀`, with `e n = W (n + 1) - W n`
(`valueIteration_residual_bounds`), the largest residual is at most `γ` times the previous largest
one, the smallest is at least `γ` times the previous smallest one, and their gap after `n` steps is
at most `(γ α) ^ n` times the first gap when every two rows of transition probabilities of distinct
states are within total variation distance `α`; so a policy greedy for `W n` loses at most `γ / (1 -
γ) * (γ α) ^ n * (max e 0 - min e 0)`.

## Implementation notes

The lower bound is a subsolution argument: `W + l ≤ T W` gives `T_π (T W) ≥ T W + γ l`, so
`L = T W + γ l / (1 - γ)` satisfies `L ≤ T_π L` and `L ≤ V^π`
(`le_policyValue_of_le_policyBellman`). Symmetrically `T U ≤ U` for `U = T W + γ u / (1 - γ)`,
and value iteration from `U` stays below `U`. Along value iteration,
`γ P^{π n} e n ≤ e (n + 1) ≤ γ P^{π (n + 1)} e n` with `π n` greedy for `W n`.

## References

* J. MacQueen, *A modified dynamic programming method for Markovian decision problems*, Journal of
  Mathematical Analysis and Applications 14(1), 38–43, 1966 (not read; unverified), for the
  two-sided bounds.
* J. MacQueen, *A test for suboptimal actions in Markovian decision problems*, Operations Research
  15(3), 559–561, 1967 (not read; unverified), for a test that eliminates suboptimal actions.
* E. L. Porteus, *Some bounds for discounted sequential decision processes*, Management Science
  18(1), 7–11, 1971 (not read; unverified), on bounds for discounted processes.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology MathlibExt.Probability.MarkovMixing

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

omit [Fintype A] [Nonempty A] in
-- Adding a constant to a function adds `γ` times it to its update by a policy's Bellman operator.
private theorem policyBellman_add_const (hM : M.Stochastic) (π : S → A) (f : S → ℝ) (c : ℝ) :
    policyBellman M γ π (fun s => f s + c) = fun s => policyBellman M γ π f s + γ * c := by
  funext s
  simp only [policyBellman, qValue, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hM.2,
    one_mul]
  ring

-- The same for the Bellman optimality operator.
private theorem bellman_add_const (hM : M.Stochastic) (f : S → ℝ) (c : ℝ) :
    bellman M γ (fun s => f s + c) = fun s => bellman M γ f s + γ * c := by
  funext s
  have hq : ∀ a, qValue M γ (fun s => f s + c) s a = qValue M γ f s a + γ * c := fun a =>
    congrFun (policyBellman_add_const hM (fun _ => a) f c) s
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
  · rw [hq]
    exact add_le_add_left (Finset.le_sup' (qValue M γ f s) (Finset.mem_univ a)) _
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (qValue M γ f s)
    simp only [bellman]
    rw [ha, ← hq]
    exact Finset.le_sup' _ (Finset.mem_univ a)

-- A function that the Bellman operator maps below itself lies above the optimal value.
private theorem optimalValue_le_of_bellman_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {U : S → ℝ} (hU : bellman M γ U ≤ U) : optimalValue M γ hM hγ0 hγ1 ≤ U := by
  have hle : ∀ n, valueIteration M γ n U ≤ U := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
        rw [valueIteration, Function.iterate_succ_apply']
        exact (bellman_mono hM hγ0 ih).trans hU
  intro s
  exact le_of_tendsto' ((continuous_apply s).continuousAt.tendsto.comp
    (tendsto_valueIteration hM hγ0 hγ1 U)) fun n => hle n s

omit [Fintype A] [Nonempty A] in
-- The gap between two weighted sums of a function with weights of equal total is at most the
-- total variation distance of the weights times the span of the function.
private theorem sum_sub_mul_le {p q f : S → ℝ} (hpq : ∑ y, p y = ∑ y, q y) {lo hi : ℝ}
    (hf : ∀ y, lo ≤ f y ∧ f y ≤ hi) : ∑ y, (p y - q y) * f y ≤ tvDist p q * (hi - lo) := by
  -- Apply the bound for bounded functions to `f` minus its midpoint.
  have h := MathlibExt.Probability.FiniteStatisticalDistance.abs_score_difference_le p q
    (fun y => f y - (hi + lo) / 2) (B := (hi - lo) / 2) fun y =>
      abs_le.2 ⟨by linarith [(hf y).1, (hf y).2], by linarith [(hf y).1, (hf y).2]⟩
  have h0 : ∑ y, p y * ((hi + lo) / 2) = ∑ y, q y * ((hi + lo) / 2) := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, hpq]
  have hc : ∑ y, (p y - q y) * f y = ∑ y, p y * (f y - (hi + lo) / 2) -
      ∑ y, q y * (f y - (hi + lo) / 2) := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, h0]
    ring
  rw [hc]
  linarith [le_abs_self (∑ y, p y * (f y - (hi + lo) / 2) - ∑ y, q y * (f y - (hi + lo) / 2))]

omit [Fintype A] [Nonempty A] in
-- The difference of two updates by a policy's Bellman operator.
private theorem policyBellman_sub (π : S → A) (V W : S → ℝ) (s : S) :
    policyBellman M γ π V s - policyBellman M γ π W s =
      γ * ∑ y, M.prob s (π s) y * (V y - W y) := by
  simp only [policyBellman, qValue, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Two-sided bounds from one Bellman update, and elimination of actions.** Let $M$ be a Markov
decision process with a finite set of states $S$, a nonempty finite set of actions, real rewards
$r(s, a)$ and transition probabilities $P(s, a, y)$ that are nonnegative and sum to $1$ over $y$,
and let $0 \le \gamma < 1$. For $W : S \to \mathbb{R}$ write
$Q_W(s, a) = r(s, a) + \gamma \sum_y P(s, a, y) W(y)$ and $(TW)(s) = \max_a Q_W(s, a)$. Let $V^*$
be the optimal value, the fixed point of $T$, $Q^* = Q_{V^*}$, and for a deterministic stationary
policy $\pi$ let $V^\pi$ be its value with discount $\gamma$. Let $W : S \to \mathbb{R}$ and
real numbers $\ell, u$ satisfy $\ell \le (TW)(s) - W(s) \le u$ for every state $s$. Then:

1. for every policy $\pi$ with $Q_W(s, \pi(s)) = (TW)(s)$ for every $s$, and every state $s$,
   $(TW)(s) + \gamma \ell / (1 - \gamma) \le V^\pi(s) \le V^*(s) \le
   (TW)(s) + \gamma u / (1 - \gamma)$, so both $V^*(s)$ and $V^\pi(s)$ are within
   $\gamma (u - \ell) / (2 (1 - \gamma))$ of $(TW)(s) + \gamma (\ell + u) / (2 (1 - \gamma))$;
2. if $Q_W(s, a) < (TW)(s) - \gamma (u - \ell) / (1 - \gamma)$, then $Q^*(s, a) < V^*(s)$;
3. if a deterministic stationary policy $\pi$ satisfies
   $Q_W(s, a) < (TW)(s) - \gamma (u - \ell) / (1 - \gamma)$ for every state $s$ and every action
   $a \ne \pi(s)$, then $V^\pi = V^*$, and every deterministic stationary policy $\pi'$ with
   $V^{\pi'} = V^*$ equals $\pi$.

Source: the two-sided bounds on the optimal value of item 1 are from J. MacQueen, *A modified
dynamic programming method for Markovian decision problems*, Journal of Mathematical Analysis and
Applications 14(1), 38–43, 1966 (not read; unverified), and a test that eliminates suboptimal
actions is from J. MacQueen, *A test for suboptimal actions in Markovian decision problems*,
Operations Research 15(3), 559–561, 1967 (not read; unverified); bounds for discounted sequential
decision processes are the subject of E. L. Porteus, *Some bounds for discounted sequential decision
processes*, Management Science 18(1), 7–11, 1971 (not read; unverified). Derived here: the bounds
for the greedy policies and the midpoint form in item 1, the test of item 2 in this form and item 3,
with their proofs. -/
theorem optimalValue_bounds_of_residual (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (W : S → ℝ) {l u : ℝ} (he : ∀ s, l ≤ bellman M γ W s - W s ∧ bellman M γ W s - W s ≤ u) :
    (∀ π : S → A, policyBellman M γ π W = bellman M γ W → ∀ s,
      bellman M γ W s + γ * l / (1 - γ) ≤ policyValue M γ hM hγ0 hγ1 π s ∧
      policyValue M γ hM hγ0 hγ1 π s ≤ optimalValue M γ hM hγ0 hγ1 s ∧
      optimalValue M γ hM hγ0 hγ1 s ≤ bellman M γ W s + γ * u / (1 - γ) ∧
      |optimalValue M γ hM hγ0 hγ1 s - (bellman M γ W s + γ * (l + u) / (2 * (1 - γ)))| ≤
        γ * (u - l) / (2 * (1 - γ)) ∧
      |policyValue M γ hM hγ0 hγ1 π s - (bellman M γ W s + γ * (l + u) / (2 * (1 - γ)))| ≤
        γ * (u - l) / (2 * (1 - γ))) ∧
    (∀ s a, qValue M γ W s a < bellman M γ W s - γ * (u - l) / (1 - γ) →
      qValue M γ (optimalValue M γ hM hγ0 hγ1) s a < optimalValue M γ hM hγ0 hγ1 s) ∧
    ∀ π : S → A, (∀ s a, a ≠ π s → qValue M γ W s a < bellman M γ W s - γ * (u - l) / (1 - γ)) →
      policyValue M γ hM hγ0 hγ1 π = optimalValue M γ hM hγ0 hγ1 ∧
      ∀ π' : S → A, policyValue M γ hM hγ0 hγ1 π' = optimalValue M γ hM hγ0 hγ1 → π' = π := by
  set Vs := optimalValue M γ hM hγ0 hγ1
  have h1γ : 0 < 1 - γ := by linarith
  have eL : γ * l + γ * (γ * l / (1 - γ)) = γ * l / (1 - γ) := by field_simp; ring
  have eU : γ * u + γ * (γ * u / (1 - γ)) = γ * u / (1 - γ) := by field_simp; ring
  -- The lower bound, for every greedy policy.
  have hlow : ∀ π : S → A, policyBellman M γ π W = bellman M γ W → ∀ s,
      bellman M γ W s + γ * l / (1 - γ) ≤ policyValue M γ hM hγ0 hγ1 π s := by
    intro π hπ
    refine le_policyValue_of_le_policyBellman hM hγ0 hγ1 π fun s => ?_
    have h1 := policyBellman_mono hM hγ0 π (V := fun s => W s + l) (W := bellman M γ W)
      (fun s => by linarith [(he s).1]) s
    rw [policyBellman_add_const hM, hπ] at h1
    rw [policyBellman_add_const hM]
    linarith
  -- The upper bound.
  have hup : ∀ s, Vs s ≤ bellman M γ W s + γ * u / (1 - γ) := by
    refine optimalValue_le_of_bellman_le hM hγ0 hγ1 fun s => ?_
    have h1 := bellman_mono hM hγ0 (V := bellman M γ W) (W := fun s => W s + u)
      (fun s => by linarith [(he s).2]) s
    rw [bellman_add_const hM] at h1
    rw [bellman_add_const hM]
    linarith
  have hgr : policyBellman M γ (greedy M γ W) W = bellman M γ W := policyBellman_greedy W
  have hlowV : ∀ s, bellman M γ W s + γ * l / (1 - γ) ≤ Vs s := fun s =>
    (hlow _ hgr s).trans (policyValue_le_optimalValue hM hγ0 hγ1 _ s)
  have emid : ∀ x : ℝ, γ * l / (1 - γ) ≤ x → x ≤ γ * u / (1 - γ) →
      |x - γ * (l + u) / (2 * (1 - γ))| ≤ γ * (u - l) / (2 * (1 - γ)) := fun x h1 h2 => by
    have e1 : γ * (l + u) / (2 * (1 - γ)) = (γ * l / (1 - γ) + γ * u / (1 - γ)) / 2 := by
      field_simp
    have e2 : γ * (u - l) / (2 * (1 - γ)) = (γ * u / (1 - γ) - γ * l / (1 - γ)) / 2 := by
      field_simp
    rw [e1, e2, abs_le]
    constructor <;> linarith
  -- Elimination.
  have helim : ∀ s a, qValue M γ W s a < bellman M γ W s - γ * (u - l) / (1 - γ) →
      qValue M γ Vs s a < Vs s := by
    intro s a ha
    have hVW : ∀ y, Vs y - W y ≤ u / (1 - γ) := fun y => by
      have e : u + γ * u / (1 - γ) = u / (1 - γ) := by field_simp; ring
      linarith [hup y, (he y).2]
    have h := policyBellman_sub_le hM hγ0 (fun _ => a) hVW s
    change qValue M γ Vs s a - qValue M γ W s a ≤ γ * (u / (1 - γ)) at h
    have e : γ * (u - l) / (1 - γ) = γ * (u / (1 - γ)) - γ * l / (1 - γ) := by field_simp
    linarith [hlowV s]
  refine ⟨fun π hπ s => ⟨hlow π hπ s, policyValue_le_optimalValue hM hγ0 hγ1 π s, hup s, ?_, ?_⟩,
    helim, fun π hπ => ?_⟩
  · have := emid (Vs s - bellman M γ W s) (by linarith [hlowV s]) (by linarith [hup s])
    rwa [show Vs s - bellman M γ W s - γ * (l + u) / (2 * (1 - γ)) =
      Vs s - (bellman M γ W s + γ * (l + u) / (2 * (1 - γ))) by ring] at this
  · have := emid (policyValue M γ hM hγ0 hγ1 π s - bellman M γ W s) (by linarith [hlow π hπ s])
      (by linarith [hup s, policyValue_le_optimalValue hM hγ0 hγ1 π s])
    rwa [show policyValue M γ hM hγ0 hγ1 π s - bellman M γ W s - γ * (l + u) / (2 * (1 - γ)) =
      policyValue M γ hM hγ0 hγ1 π s - (bellman M γ W s + γ * (l + u) / (2 * (1 - γ))) by
        ring] at this
  -- Every optimal policy is `π`.
  have huniq : ∀ π' : S → A, policyValue M γ hM hγ0 hγ1 π' = Vs → π' = π := by
    intro π' hπ'
    funext s
    by_contra hne
    have h1 := helim s (π' s) (hπ s (π' s) hne)
    have h2 := congrFun (policyBellman_policyValue hM hγ0 hγ1 π') s
    rw [hπ'] at h2
    change qValue M γ Vs s (π' s) = Vs s at h2
    linarith
  have hσ := policyValue_greedy hM hγ0 hγ1 (M := M)
  refine ⟨?_, huniq⟩
  rw [← huniq _ hσ]
  exact hσ

/-- **Value iteration: residual bounds and the loss of greedy policies.** Let $M$ be a Markov
decision process with a finite set of states $S$, a nonempty finite set of actions, real rewards
$r(s, a)$ and transition probabilities $P(s, a, y)$ that are nonnegative and sum to $1$ over $y$,
and let $0 \le \gamma < 1$. Let $T$ be the Bellman optimality operator,
$(TW)(s) = \max_a \big(r(s, a) + \gamma \sum_y P(s, a, y) W(y)\big)$, $V^*$ its fixed point, the
optimal value, and $V^\pi$ the value of a deterministic stationary policy $\pi$. Let
$W_0 : S \to \mathbb{R}$, $W_n = T^n W_0$ and $e_n = W_{n+1} - W_n$, and write $\max f$ and
$\min f$ for the largest and smallest values of $f : S \to \mathbb{R}$ (both $0$ when $S$ is
empty). Then for every $n \ge 0$:

1. $\max e_{n+1} \le \gamma \max e_n$ and $\gamma \min e_n \le \min e_{n+1}$;
2. if $\alpha$ is a real number with
   $\frac12 \sum_y |P(s, a, y) - P(s', a', y)| \le \alpha$ for all distinct states $s \ne s'$
   and all actions $a, a'$, then
   $\max e_n - \min e_n \le (\gamma \alpha)^n (\max e_0 - \min e_0)$, and every
   deterministic stationary policy $\pi$ with
   $r(s, \pi(s)) + \gamma \sum_y P(s, \pi(s), y) W_n(y) = (T W_n)(s)$ for every $s$ satisfies,
   in every state $s$,
   $0 \le V^*(s) - V^\pi(s) \le \frac{\gamma}{1 - \gamma} (\gamma \alpha)^n
   (\max e_0 - \min e_0)$.

Source: derived here. A modified dynamic programming method built on such bounds is the subject of
J. MacQueen, *A modified dynamic programming method for Markovian decision problems*, Journal of
Mathematical Analysis and Applications 14(1), 38–43, 1966 (not read; unverified), and bounds for
discounted sequential decision processes are the subject of E. L. Porteus, *Some bounds for
discounted sequential decision processes*, Management Science 18(1), 7–11, 1971 (not read;
unverified). -/
theorem valueIteration_residual_bounds (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (W₀ : S → ℝ) (n : ℕ) :
    let e : ℕ → S → ℝ := fun k s => valueIteration M γ (k + 1) W₀ s - valueIteration M γ k W₀ s
    ((⨆ s, e (n + 1) s) ≤ γ * ⨆ s, e n s) ∧ (γ * ⨅ s, e n s ≤ ⨅ s, e (n + 1) s) ∧
    ∀ α : ℝ, (∀ s a s' a', s ≠ s' → tvDist (M.prob s a) (M.prob s' a') ≤ α) →
      (⨆ s, e n s) - (⨅ s, e n s) ≤ (γ * α) ^ n * ((⨆ s, e 0 s) - ⨅ s, e 0 s) ∧
      ∀ π : S → A, policyBellman M γ π (valueIteration M γ n W₀) =
          bellman M γ (valueIteration M γ n W₀) → ∀ s,
        0 ≤ optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ∧
        optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤
          γ / (1 - γ) * ((γ * α) ^ n * ((⨆ s, e 0 s) - ⨅ s, e 0 s)) := by
  intro e
  set W : ℕ → S → ℝ := fun k => valueIteration M γ k W₀
  have hW : ∀ k, W (k + 1) = bellman M γ (W k) := fun k => by
    simp only [W, valueIteration, Function.iterate_succ_apply']
  have h1γ : 0 < 1 - γ := by linarith
  rcases isEmpty_or_nonempty S with hS | hS
  · refine ⟨by simp, by simp, fun α _ => ⟨by simp, fun _ _ s => isEmptyElim s⟩⟩
  set σ : ℕ → S → A := fun k => greedy M γ (W k)
  have hσ : ∀ k, policyBellman M γ (σ k) (W k) = W (k + 1) := fun k => by
    rw [hW]; exact policyBellman_greedy _
  -- `γ P^{σ k} e k ≤ e (k + 1) ≤ γ P^{σ (k + 1)} e k`.
  have hsand : ∀ k s, γ * ∑ y, M.prob s (σ k s) y * e k y ≤ e (k + 1) s ∧
      e (k + 1) s ≤ γ * ∑ y, M.prob s (σ (k + 1) s) y * e k y := fun k s => by
    have hlo := policyBellman_le_bellman (M := M) (γ := γ) (σ k) (W (k + 1)) s
    have hhi := policyBellman_le_bellman (M := M) (γ := γ) (σ (k + 1)) (W k) s
    have d1 := policyBellman_sub (M := M) (γ := γ) (σ k) (W (k + 1)) (W k) s
    have d2 := policyBellman_sub (M := M) (γ := γ) (σ (k + 1)) (W (k + 1)) (W k) s
    have e1 : policyBellman M γ (σ k) (W k) s = W (k + 1) s := congrFun (hσ k) s
    have e2 : policyBellman M γ (σ (k + 1)) (W (k + 1)) s = W (k + 1 + 1) s :=
      congrFun (hσ (k + 1)) s
    have e3 : bellman M γ (W k) s = W (k + 1) s := (congrFun (hW k) s).symm
    have e4 : bellman M γ (W (k + 1)) s = W (k + 1 + 1) s := (congrFun (hW (k + 1)) s).symm
    change γ * ∑ y, M.prob s (σ k s) y * (W (k + 1) y - W k y) ≤
        W (k + 1 + 1) s - W (k + 1) s ∧
      W (k + 1 + 1) s - W (k + 1) s ≤ γ * ∑ y, M.prob s (σ (k + 1) s) y * (W (k + 1) y - W k y)
    constructor <;> linarith
  -- Averages lie between the extreme values.
  have hbdd : ∀ f : S → ℝ, ∀ y, (⨅ s, f s) ≤ f y ∧ f y ≤ ⨆ s, f s := fun f y =>
    ⟨ciInf_le (Finite.bddBelow_range f) y, le_ciSup (Finite.bddAbove_range f) y⟩
  have havg : ∀ (s : S) (a : A) (f : S → ℝ),
      (⨅ s, f s) ≤ ∑ y, M.prob s a y * f y ∧ ∑ y, M.prob s a y * f y ≤ ⨆ s, f s := by
    intro s a f
    constructor
    · calc (⨅ s, f s) = ∑ y, M.prob s a y * ⨅ s, f s := by
            rw [← Finset.sum_mul, hM.2, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hbdd f y).1 (hM.1 s a y)
    · calc ∑ y, M.prob s a y * f y ≤ ∑ y, M.prob s a y * ⨆ s, f s := Finset.sum_le_sum
            fun y _ => mul_le_mul_of_nonneg_left (hbdd f y).2 (hM.1 s a y)
        _ = ⨆ s, f s := by rw [← Finset.sum_mul, hM.2, one_mul]
  have hmax : ∀ k, (⨆ s, e (k + 1) s) ≤ γ * ⨆ s, e k s := fun k => ciSup_le fun s =>
    (hsand k s).2.trans (mul_le_mul_of_nonneg_left (havg s _ (e k)).2 hγ0)
  have hmin : ∀ k, γ * (⨅ s, e k s) ≤ ⨅ s, e (k + 1) s := fun k => le_ciInf fun s =>
    (mul_le_mul_of_nonneg_left (havg s _ (e k)).1 hγ0).trans (hsand k s).1
  refine ⟨hmax n, hmin n, fun α hα => ?_⟩
  obtain ⟨s₀⟩ := id hS
  have hsp0 : ∀ f : S → ℝ, 0 ≤ (⨆ s, f s) - ⨅ s, f s := fun f =>
    sub_nonneg.2 ((hbdd f s₀).1.trans (hbdd f s₀).2)
  -- The gap shrinks by `γ α`; with one state it is `0`.
  have hspn : ∀ k, (⨆ s, e k s) - (⨅ s, e k s) ≤ (γ * α) ^ k * ((⨆ s, e 0 s) - ⨅ s, e 0 s) := by
    rcases subsingleton_or_nontrivial S with hSS | hSN
    · have h0 : ∀ f : S → ℝ, (⨆ s, f s) - ⨅ s, f s = 0 := fun f => by
        have hf : f = fun _ => f s₀ := funext fun s => by rw [Subsingleton.elim s s₀]
        rw [hf]
        simp
      intro k
      rw [h0, h0, mul_zero]
    obtain ⟨s₁, s₂, h12⟩ := exists_pair_ne S
    have hα0 : 0 ≤ α := (MathlibExt.Probability.FiniteTransport.tvDist_nonneg _ _).trans
      (hα s₁ (Classical.arbitrary A) s₂ (Classical.arbitrary A) h12)
    have hspan : ∀ k, (⨆ s, e (k + 1) s) - (⨅ s, e (k + 1) s) ≤
        γ * α * ((⨆ s, e k s) - ⨅ s, e k s) := fun k => by
      have hpair : ∀ s s', e (k + 1) s - e (k + 1) s' ≤
          γ * α * ((⨆ s, e k s) - ⨅ s, e k s) := by
        intro s s'
        by_cases hss : s = s'
        · rw [hss, sub_self]
          exact mul_nonneg (mul_nonneg hγ0 hα0) (hsp0 (e k))
        have h := sum_sub_mul_le (p := M.prob s (σ (k + 1) s)) (q := M.prob s' (σ k s'))
          (by rw [hM.2, hM.2]) (hbdd (e k))
        have h' := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right
          (hα s _ s' _ hss) (hsp0 (e k)))) hγ0
        have e3 : γ * ∑ y, (M.prob s (σ (k + 1) s) y - M.prob s' (σ k s') y) * e k y =
            γ * ∑ y, M.prob s (σ (k + 1) s) y * e k y - γ * ∑ y, M.prob s' (σ k s') y * e k y := by
          simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
        linarith [(hsand k s).2, (hsand k s').1]
      have hinf : ∀ s, e (k + 1) s - γ * α * ((⨆ s, e k s) - ⨅ s, e k s) ≤ ⨅ s, e (k + 1) s :=
        fun s => le_ciInf fun s' => by linarith [hpair s s']
      have hsup : (⨆ s, e (k + 1) s) ≤ (⨅ s, e (k + 1) s) + γ * α * ((⨆ s, e k s) - ⨅ s, e k s) :=
        ciSup_le fun s => by linarith [hinf s]
      linarith
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ]
        calc _ ≤ γ * α * ((⨆ s, e k s) - ⨅ s, e k s) := hspan k
          _ ≤ γ * α * ((γ * α) ^ k * ((⨆ s, e 0 s) - ⨅ s, e 0 s)) :=
              mul_le_mul_of_nonneg_left ih (mul_nonneg hγ0 hα0)
          _ = _ := by ring
  refine ⟨hspn n, fun π hπ s => ?_⟩
  have he : ∀ s, (⨅ s, e n s) ≤ bellman M γ (W n) s - W n s ∧
      bellman M γ (W n) s - W n s ≤ ⨆ s, e n s := fun s => by
    have : bellman M γ (W n) s - W n s = e n s := by
      change _ = W (n + 1) s - W n s
      rw [hW]
    rw [this]
    exact hbdd (e n) s
  obtain ⟨h1, h2, h3, -, -⟩ := (optimalValue_bounds_of_residual hM hγ0 hγ1 (W n) he).1 π hπ s
  refine ⟨sub_nonneg.2 h2, ?_⟩
  have hk := mul_le_mul_of_nonneg_left (hspn n) (div_nonneg hγ0 h1γ.le)
  have e4 : γ * (⨆ s, e n s) / (1 - γ) - γ * (⨅ s, e n s) / (1 - γ) =
      γ / (1 - γ) * ((⨆ s, e n s) - ⨅ s, e n s) := by field_simp
  linarith

end Cslib.Algorithms.Lean.MarkovDecision
