/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIteration
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Order

/-!
# Approximate modified policy iteration

Approximate modified policy iteration starts from any value estimate `V 0`. At step `k` it takes
a policy `π (k + 1)` that is greedy for `V k` up to `ε'`, and then a value estimate `V (k + 1)`
within `ε` in every state of a mixture `∑ m ∈ t k, w k m * T^[m] (V k)` of iterates of the
Bellman operator `T` of `π (k + 1)`, with weights `w k m ≥ 0` summing to `1` over a finite set
`t k` of positive integers. A single iterate `T^[m k] (V k)` is modified policy iteration with
`m k` evaluation steps: `m k = 1` is approximate value iteration, and a large `m k` approaches
approximate policy iteration. Geometric weights truncated to a finite set, and divided by their
sum, give truncated `λ`-policy iteration.

`dist_optimalValue_policyValue_ampi_le`: for every `k`, with `r = dist (V 0) (bellman M γ (V 0))`,
`‖V* - V^{π (k + 1)}‖ ≤ (2 γ ^ (k + 1) r + γ ^ k ε') / (1 - γ)
  + (1 - γ ^ k) (2 γ ε + ε') / (1 - γ) ^ 2` in sup norm,
whatever the numbers of steps and the weights, so the lim sup of the loss is at most
`(2 γ ε + ε') / (1 - γ) ^ 2`.

## Implementation notes

Write `b k = V k - T (V k)` for the Bellman residual (`T` the Bellman operator of `π (k + 1)`),
`B k = ⨆ s, b k s`, `W k` for the mixture, `D k = ⨆ s, V* s - W k s` and
`μ k = ∑ m ∈ t k, w k m * γ ^ m`, which lies in `[0, γ]`. Three one-sided bounds hold:
`B (k + 1) ≤ μ k * B k + (1 + γ) ε + ε'`,
`D (k + 1) ≤ γ D k + γ ε + ε' + (γ - μ (k + 1)) / (1 - γ) * B (k + 1)` and
`V* - V^{π (k + 1)} ≤ D k + μ k * B k / (1 - γ)`. So the potential
`Φ k = D k + μ k * B k / (1 - γ)` satisfies `Φ (k + 1) ≤ γ Φ k + (2 γ ε + ε') / (1 - γ)`, and
the mixture weights cancel.

## References

* [R. Munos, *Performance Bounds in Lp-norm for Approximate Value Iteration*][munos2007lpavi] (not
  read; unverified).
* B. Scherrer, M. Ghavamzadeh, V. Gabillon, B. Lesner and M. Geist, *Approximate Modified Policy
  Iteration and its Application to the Game of Tetris*, Journal of Machine Learning Research 16,
  1629–1676, 2015 (not read; unverified).
* B. Scherrer, *Performance Bounds for λ Policy Iteration and Application to the Game of
  Tetris*, Journal of Machine Learning Research 14, 1181–1227, 2013 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

omit [Fintype A] [Nonempty A] in
-- Adding a constant to a value function adds `γ` times it to a policy's Bellman update.
private theorem policyBellman_add_const (hM : M.Stochastic) (π : S → A) (f : S → ℝ) (c : ℝ) :
    policyBellman M γ π (fun s => f s + c) = fun s => policyBellman M γ π f s + γ * c := by
  funext s
  simp only [policyBellman, qValue, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hM.2,
    one_mul]
  ring

omit [Fintype A] [Nonempty A] in
-- The same for the iterates.
private theorem iterate_policyBellman_add_const (hM : M.Stochastic) (π : S → A) (f : S → ℝ)
    (c : ℝ) (n : ℕ) : (policyBellman M γ π)^[n] (fun s => f s + c) =
      fun s => (policyBellman M γ π)^[n] f s + γ ^ n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        policyBellman_add_const hM]
      funext s
      ring

omit [Fintype A] [Nonempty A] in
-- A policy's Bellman update of a mixture with weights summing to `1` is the mixture of updates.
private theorem policyBellman_sum (π : S → A) {t : Finset ℕ} {w : ℕ → ℝ}
    (hw1 : ∑ m ∈ t, w m = 1) (f : ℕ → S → ℝ) :
    policyBellman M γ π (fun s => ∑ m ∈ t, w m * f m s) =
      fun s => ∑ m ∈ t, w m * policyBellman M γ π (f m) s := by
  funext s
  simp only [policyBellman, qValue, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1,
    one_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun m _ => ?_
  ring

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

omit [Fintype A] [Nonempty A] in
include hM hγ0 hγ1 in
-- The three one-sided bounds for a mixture of iterates of the Bellman operator of `π` applied to
-- a function `f` whose Bellman residual `f - T f` is at most `B`.
private theorem mixture_bounds (π : S → A) {f : S → ℝ} {B : ℝ}
    (hB : ∀ s, f s - policyBellman M γ π f s ≤ B) {t : Finset ℕ} {w : ℕ → ℝ}
    (ht : ∀ m ∈ t, 1 ≤ m) (hw0 : ∀ m ∈ t, 0 ≤ w m) (hw1 : ∑ m ∈ t, w m = 1) (s : S) :
    (∑ m ∈ t, w m * (policyBellman M γ π)^[m] f s) -
        policyBellman M γ π (fun s => ∑ m ∈ t, w m * (policyBellman M γ π)^[m] f s) s ≤
      (∑ m ∈ t, w m * γ ^ m) * B ∧
    policyBellman M γ π f s - ∑ m ∈ t, w m * (policyBellman M γ π)^[m] f s ≤
      (γ - ∑ m ∈ t, w m * γ ^ m) / (1 - γ) * B ∧
    ∑ m ∈ t, w m * (policyBellman M γ π)^[m] f s ≤
      policyValue M γ hM hγ0 hγ1 π s + (∑ m ∈ t, w m * γ ^ m) * B / (1 - γ) := by
  set T := policyBellman M γ π with hT
  have h1γ : 0 < 1 - γ := by linarith
  have hmono : ∀ n, Monotone (T^[n]) := fun n =>
    Monotone.iterate (fun _ _ h => policyBellman_mono hM hγ0 π h) n
  -- `T^[n] f - T^[n + 1] f ≤ γ ^ n * B`.
  have h1 : ∀ n s, T^[n] f s - T^[n + 1] f s ≤ γ ^ n * B := fun n s => by
    have := hmono n (show f ≤ fun s => T f s + B from fun s => by linarith [hB s]) s
    rw [iterate_policyBellman_add_const hM, ← Function.iterate_succ_apply] at this
    linarith
  -- `T f - T^[n] f ≤ (γ - γ ^ n) / (1 - γ) * B` for `n ≥ 1`.
  have h2 : ∀ n, 1 ≤ n → ∀ s, T f s - T^[n] f s ≤ (γ - γ ^ n) / (1 - γ) * B := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro s; simp
    | succ n hn ih =>
        intro s
        have e : (γ - γ ^ n) / (1 - γ) * B + γ ^ n * B = (γ - γ ^ (n + 1)) / (1 - γ) * B := by
          field_simp
          ring
        linarith [ih s, h1 n s]
  -- `T^[n] f ≤ V^π + γ ^ n * B / (1 - γ)`.
  have h3 : ∀ n s, T^[n] f s ≤ policyValue M γ hM hγ0 hγ1 π s + γ ^ n * (B / (1 - γ)) := by
    have hle : (fun s => f s + -(B / (1 - γ))) ≤ policyValue M γ hM hγ0 hγ1 π := by
      refine le_policyValue_of_le_policyBellman hM hγ0 hγ1 π fun s => ?_
      rw [policyBellman_add_const hM]
      have e : B / (1 - γ) - γ * (B / (1 - γ)) = B := by field_simp
      linarith [hB s]
    intro n s
    have := hmono n (show f ≤ fun s => policyValue M γ hM hγ0 hγ1 π s + B / (1 - γ) from
      fun s => by linarith [hle s]) s
    rwa [iterate_policyBellman_add_const hM,
      Function.iterate_fixed (policyBellman_policyValue hM hγ0 hγ1 π)] at this
  have hw : ∀ c : ℝ, ∑ m ∈ t, w m * c = c := fun c => by rw [← Finset.sum_mul, hw1, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hT, policyBellman_sum π hw1, ← hT, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [← mul_sub, mul_assoc, ← Function.iterate_succ_apply' T]
    exact mul_le_mul_of_nonneg_left (h1 m s) (hw0 m ‹_›)
  · calc T f s - ∑ m ∈ t, w m * T^[m] f s = ∑ m ∈ t, w m * (T f s - T^[m] f s) := by
          rw [Finset.sum_congr rfl fun m _ => mul_sub (w m) _ _, Finset.sum_sub_distrib, hw]
      _ ≤ ∑ m ∈ t, w m * ((γ - γ ^ m) / (1 - γ) * B) := Finset.sum_le_sum fun m hm =>
          mul_le_mul_of_nonneg_left (h2 m (ht m hm) s) (hw0 m hm)
      _ = _ := by
          have e : γ - ∑ m ∈ t, w m * γ ^ m = ∑ m ∈ t, w m * (γ - γ ^ m) := by
            simp only [mul_sub, Finset.sum_sub_distrib, hw]
          rw [e, Finset.sum_div, Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ => by ring
  · calc ∑ m ∈ t, w m * T^[m] f s
        ≤ ∑ m ∈ t, w m * (policyValue M γ hM hγ0 hγ1 π s + γ ^ m * (B / (1 - γ))) :=
          Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (h3 m s) (hw0 m hm)
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, hw]
          rw [mul_div_assoc, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun m _ => by ring

/-- **Approximate modified policy iteration.** Let $M$ be a Markov decision process with a nonempty
finite set of states $S$, a nonempty finite set of actions, real rewards $r(s, a)$ and transition
probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$. Write $T$ for the Bellman optimality operator,
$(TV)(s) = \max_a \big(r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')\big)$, and, for a
deterministic stationary policy $\pi$, $T_\pi$ for its Bellman operator,
$(T_\pi V)(s) = r(s, \pi(s)) + \gamma \sum_{s'} P(s, \pi(s), s') V(s')$, $V^\pi$ for its value
(the fixed point of $T_\pi$) and $V^*$ for the optimal value (the fixed point of $T$). Let
$\varepsilon, \varepsilon'$ be real numbers, let $V_0 : S \to \mathbb{R}$ be arbitrary, and for
every $k \ge 0$ let $\pi_{k+1}$ be a deterministic stationary policy and
$V_{k+1} : S \to \mathbb{R}$ a function such that

* $(T_{\pi_{k+1}} V_k)(s) \ge (T V_k)(s) - \varepsilon'$ for every state $s$;
* $|V_{k+1}(s) - \sum_{m \in t_k} w_{k,m} (T_{\pi_{k+1}}^m V_k)(s)| \le \varepsilon$ for every state
  $s$, where $t_k$ is a finite set of positive integers and the weights $w_{k,m} \ge 0$ sum to $1$
  over $t_k$; with $t_k = \{m_k\}$ this is $|V_{k+1} - T_{\pi_{k+1}}^{m_k} V_k| \le \varepsilon$.

Then for every $k \ge 0$, with $\|f\|_\infty = \max_s |f(s)|$,
$$\|V^* - V^{\pi_{k+1}}\|_\infty \le
  \frac{2 \gamma^{k+1} \|V_0 - T V_0\|_\infty + \gamma^k \varepsilon'}{1 - \gamma} +
  (1 - \gamma^k) \frac{2 \gamma \varepsilon + \varepsilon'}{(1 - \gamma)^2},$$
and so $\limsup_{k \to \infty} \|V^* - V^{\pi_{k+1}}\|_\infty \le
(2 \gamma \varepsilon + \varepsilon') / (1 - \gamma)^2$.

Source: derived here, except for the bound on the lim sup when $t_k = \{1\}$ for every $k$ and
$\varepsilon' = 0$ (approximate value iteration), where it is [R. Munos, *Performance Bounds in
Lp-norm for Approximate Value Iteration* (equation (2.2))][munos2007lpavi] (not read; unverified).
Background: B. Scherrer, M. Ghavamzadeh, V. Gabillon, B. Lesner and M. Geist, *Approximate Modified
Policy Iteration and its Application to the Game of Tetris*, Journal of Machine Learning Research
16, 1629–1676, 2015 (not read; unverified); B. Scherrer, *Performance Bounds for λ Policy Iteration
and Application to the Game of Tetris*, Journal of Machine Learning Research 14, 1181–1227, 2013
(not read; unverified). -/
theorem dist_optimalValue_policyValue_ampi_le [Nonempty S] {V : ℕ → S → ℝ} {π : ℕ → S → A}
    {t : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ} {ε ε' : ℝ} (ht : ∀ k, ∀ m ∈ t k, 1 ≤ m)
    (hw0 : ∀ k, ∀ m ∈ t k, 0 ≤ w k m) (hw1 : ∀ k, ∑ m ∈ t k, w k m = 1)
    (hπ : ∀ k s, bellman M γ (V k) s - ε' ≤ policyBellman M γ (π (k + 1)) (V k) s)
    (hV : ∀ k s, |V (k + 1) s -
      ∑ m ∈ t k, w k m * (policyBellman M γ (π (k + 1)))^[m] (V k) s| ≤ ε) :
    (∀ k, dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (π (k + 1))) ≤
      (2 * γ ^ (k + 1) * dist (V 0) (bellman M γ (V 0)) + γ ^ k * ε') / (1 - γ) +
        (1 - γ ^ k) * ((2 * γ * ε + ε') / (1 - γ) ^ 2)) ∧
    limsup (fun k => dist (optimalValue M γ hM hγ0 hγ1)
      (policyValue M γ hM hγ0 hγ1 (π (k + 1)))) atTop ≤ (2 * γ * ε + ε') / (1 - γ) ^ 2 := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have : Nonempty S := ⟨s₀⟩
  set Vs := optimalValue M γ hM hγ0 hγ1
  set T : ℕ → (S → ℝ) → S → ℝ := fun k => policyBellman M γ (π (k + 1))
  set W : ℕ → S → ℝ := fun k s => ∑ m ∈ t k, w k m * (T k)^[m] (V k) s
  set μ : ℕ → ℝ := fun k => ∑ m ∈ t k, w k m * γ ^ m
  set B : ℕ → ℝ := fun k => ⨆ s, (V k s - T k (V k) s)
  set D : ℕ → ℝ := fun k => ⨆ s, (Vs s - W k s)
  set r := dist (V 0) (bellman M γ (V 0))
  have h1γ : 0 < 1 - γ := by linarith
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hV 0 s₀)
  have hε' : 0 ≤ ε' := by
    linarith [hπ 0 s₀, policyBellman_le_bellman (M := M) (γ := γ) (π 1) (V 0) s₀]
  have hB : ∀ k s, V k s - T k (V k) s ≤ B k := fun k s =>
    le_ciSup (Finite.bddAbove_range fun s => V k s - T k (V k) s) s
  have hD : ∀ k s, Vs s - W k s ≤ D k := fun k s =>
    le_ciSup (Finite.bddAbove_range fun s => Vs s - W k s) s
  have hmix : ∀ k s, W k s - T k (W k) s ≤ μ k * B k ∧
      T k (V k) s - W k s ≤ (γ - μ k) / (1 - γ) * B k ∧
      W k s ≤ policyValue M γ hM hγ0 hγ1 (π (k + 1)) s + μ k * B k / (1 - γ) := fun k =>
    mixture_bounds hM hγ0 hγ1 (π (k + 1)) (hB k) (ht k) (hw0 k) (hw1 k)
  -- `T V* - T U ≤ γ ⨆ (V* - U)`.
  have hbell : ∀ (U : S → ℝ) s, Vs s - bellman M γ U s ≤ γ * ⨆ s', (Vs s' - U s') := by
    intro U s
    have h := policyBellman_sub_le hM hγ0 (greedy M γ Vs) (V := Vs) (W := U)
      (fun s' => le_ciSup (Finite.bddAbove_range fun s' => Vs s' - U s') s') s
    have e1 : policyBellman M γ (greedy M γ Vs) Vs s = Vs s := by
      rw [policyBellman_greedy, bellman_optimalValue hM hγ0 hγ1]
    linarith [policyBellman_le_bellman (M := M) (γ := γ) (greedy M γ Vs) U s]
  -- The bound on the distance at step `k`, given a bound on `⨆ (V* - V k)`.
  have hDstep : ∀ k X, (∀ s, Vs s - V k s ≤ X) →
      D k ≤ γ * X + ε' + (γ - μ k) / (1 - γ) * B k := fun k X hX => by
    refine ciSup_le fun s => ?_
    have hsup : ⨆ s', (Vs s' - V k s') ≤ X := ciSup_le hX
    linarith [(hmix k s).2.1, hπ k s, hbell (V k) s, mul_le_mul_of_nonneg_left hsup hγ0]
  -- (i) the residuals
  have hBstep : ∀ k, B (k + 1) ≤ μ k * B k + (1 + γ) * ε + ε' := fun k => by
    refine ciSup_le fun s => ?_
    have hg : ∀ s, -ε ≤ V (k + 1) s - W k s ∧ V (k + 1) s - W k s ≤ ε := fun s =>
      abs_le.1 (hV k s)
    have h : T k (W k) s - T k (V (k + 1)) s ≤ γ * ε :=
      policyBellman_sub_le hM hγ0 (π (k + 1)) (fun s => by linarith [(hg s).1]) s
    have h3 : bellman M γ (V (k + 1)) s - ε' ≤ T (k + 1) (V (k + 1)) s := hπ (k + 1) s
    have h4 : T k (V (k + 1)) s ≤ bellman M γ (V (k + 1)) s :=
      policyBellman_le_bellman (π (k + 1)) (V (k + 1)) s
    linarith [(hmix k s).1, (hg s).2]
  -- (ii) the distances
  have hDstep' : ∀ k, D (k + 1) ≤ γ * D k + γ * ε + ε' + (γ - μ (k + 1)) / (1 - γ) * B (k + 1) :=
    fun k => by
      have := hDstep (k + 1) (D k + ε) fun s => by linarith [hD k s, (abs_le.1 (hV k s)).1]
      linarith
  -- (iv) the loss
  have hloss : ∀ k s, Vs s - policyValue M γ hM hγ0 hγ1 (π (k + 1)) s ≤
      D k + μ k * B k / (1 - γ) := fun k s => by linarith [hD k s, (hmix k s).2.2]
  -- the potential
  set Φ : ℕ → ℝ := fun k => D k + μ k * B k / (1 - γ)
  set C := (2 * γ * ε + ε') / (1 - γ) ^ 2
  have hC : C * (1 - γ) = (2 * γ * ε + ε') / (1 - γ) := by
    simp only [C]
    rw [pow_two, ← div_div, div_mul_cancel₀ _ h1γ.ne']
  have hΦstep : ∀ k, Φ (k + 1) ≤ γ * Φ k + C * (1 - γ) := fun k => by
    have e : (γ - μ (k + 1)) / (1 - γ) * B (k + 1) + μ (k + 1) * B (k + 1) / (1 - γ) =
        γ * B (k + 1) / (1 - γ) := by field_simp; ring
    have h2 : γ * B (k + 1) / (1 - γ) ≤ γ * (μ k * B k + (1 + γ) * ε + ε') / (1 - γ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hBstep k) hγ0) h1γ.le
    have e2 : γ * ε + ε' + γ * ((1 + γ) * ε + ε') / (1 - γ) = (2 * γ * ε + ε') / (1 - γ) := by
      field_simp; ring
    have e3 : γ * (μ k * B k + (1 + γ) * ε + ε') / (1 - γ) =
        γ * (μ k * B k / (1 - γ)) + γ * ((1 + γ) * ε + ε') / (1 - γ) := by field_simp; ring
    simp only [Φ]
    linarith [hDstep' k]
  have hΦ : ∀ k, Φ k ≤ γ ^ k * Φ 0 + (1 - γ ^ k) * C := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
        have := mul_le_mul_of_nonneg_left ih hγ0
        rw [pow_succ]
        nlinarith [hΦstep k]
  -- the initial potential
  have hX0 : ∀ s, Vs s - V 0 s ≤ r / (1 - γ) := fun s => by
    have h := dist_le_pi_dist (V 0) Vs s
    rw [Real.dist_eq] at h
    linarith [neg_abs_le (V 0 s - Vs s), dist_optimalValue_le hM hγ0 hγ1 (V 0)]
  have hB0 : B 0 ≤ r + ε' := ciSup_le fun s => by
    have h := dist_le_pi_dist (V 0) (bellman M γ (V 0)) s
    rw [Real.dist_eq] at h
    linarith [le_abs_self (V 0 s - bellman M γ (V 0) s), hπ 0 s]
  have hΦ0 : Φ 0 ≤ (2 * γ * r + ε') / (1 - γ) := by
    have hD0 := hDstep 0 _ hX0
    have e : (γ - μ 0) / (1 - γ) * B 0 + μ 0 * B 0 / (1 - γ) = γ * B 0 / (1 - γ) := by
      field_simp; ring
    have h2 : γ * B 0 / (1 - γ) ≤ γ * (r + ε') / (1 - γ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB0 hγ0) h1γ.le
    have e2 : γ * (r / (1 - γ)) + ε' + γ * (r + ε') / (1 - γ) = (2 * γ * r + ε') / (1 - γ) := by
      field_simp; ring
    simp only [Φ]
    linarith
  -- the finite-time bound
  have hC0 : 0 ≤ C := by positivity
  have hfin : ∀ k, dist Vs (policyValue M γ hM hγ0 hγ1 (π (k + 1))) ≤
      (2 * γ ^ (k + 1) * r + γ ^ k * ε') / (1 - γ) + (1 - γ ^ k) * C := fun k => by
    have hpow : 0 ≤ γ ^ k := pow_nonneg hγ0 k
    have hpow1 : 0 ≤ 1 - γ ^ k := sub_nonneg.2 (pow_le_one₀ hγ0 hγ1.le)
    refine (dist_pi_le_iff (add_nonneg (div_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (pow_nonneg hγ0 _)) dist_nonneg) (mul_nonneg hpow hε')) h1γ.le)
      (mul_nonneg hpow1 hC0))).2 fun s => ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2
      (policyValue_le_optimalValue hM hγ0 hγ1 (π (k + 1)) s))]
    have e : γ ^ k * ((2 * γ * r + ε') / (1 - γ)) =
        (2 * γ ^ (k + 1) * r + γ ^ k * ε') / (1 - γ) := by
      rw [pow_succ]
      ring
    linarith [(hloss k s).trans (hΦ k), mul_le_mul_of_nonneg_left hΦ0 hpow]
  refine ⟨hfin, ?_⟩
  -- the lim sup
  have hcob : IsCoboundedUnder (· ≤ ·) atTop
      (fun k => dist Vs (policyValue M γ hM hγ0 hγ1 (π (k + 1)))) :=
    isCoboundedUnder_le_of_le atTop fun _ => dist_nonneg
  have hlim : Tendsto (fun k : ℕ =>
      (2 * γ ^ (k + 1) * r + γ ^ k * ε') / (1 - γ) + (1 - γ ^ k) * C) atTop (𝓝 C) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1
    have := (((((hp.comp (tendsto_add_atTop_nat 1)).const_mul (2 : ℝ)).mul_const r).add
      (hp.mul_const ε')).div_const (1 - γ)).add ((hp.const_sub 1).mul_const C)
    simpa [Function.comp_def] using this
  refine le_of_forall_pos_le_add fun η hη => limsup_le_of_le hcob ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right C hη))] with k hk
  exact (hfin k).trans hk.le

end Cslib.Algorithms.Lean.MarkovDecision
