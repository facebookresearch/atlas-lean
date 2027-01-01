/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIteration
public import CSLibExt.MachineLearning.StochasticApproximation.NoiseAveraging
import Mathlib.Tactic.LinearCombination

/-!
# Optimistic policy iteration converges

Optimistic policy iteration keeps a value estimate $V_t$ of a finite discounted Markov decision
process, takes a decision rule $\mu_t$ greedy for $V_t$, and moves the estimate part of the way
towards a noisy evaluation of that rule:
$$V_{t+1} = (1 - \alpha_t) V_t + \alpha_t (V^{\mu_t} + w_t),$$
in every state at once (the synchronous case). With $\alpha_t = 1$ and no noise this is policy
iteration. The estimates converge to the optimal value $V^*$, and the greedy rules are optimal
from some time on:
* `tendsto_optimisticPolicyIteration`: along one path, for step sizes in $[0, 1]$ with a divergent
  sum, as soon as two running averages of the noise tend to $0$;
* `ae_tendsto_optimisticPolicyIteration`: almost surely, for adapted step sizes with a divergent
  sum and bounded sums of squares, and noise that is conditionally centered with a bounded
  conditional second moment.

The proof follows the plan of Tsitsiklis (2002), Proposition 1. The Bellman residual
$TV_t - V_t$ is bounded below by an averaged noise, so its negative part $c_t$ tends to $0$; a
greedy rule then satisfies $V^{\mu_t} \ge TV_t - \gamma c_t / (1 - \gamma)$, and the positive
part of $V^* - V_t$, corrected by the averaged noise, contracts at rate $1 - \alpha_t (1 - \gamma)$
up to a vanishing term. All comparisons are along one path, with averages started at time $0$.

## References

* J. N. Tsitsiklis, *On the Convergence of Optimistic Policy Iteration*, Journal of Machine
  Learning Research 3, 59–72, 2002, Section 3: Proposition 1, Lemma 2 and their proofs.
* J. N. Tsitsiklis, *Errata: On the Convergence of Optimistic Policy Iteration*, October 9, 2020,
  posted at web.mit.edu/jnt/www/Papers/J089-02-jnt-optimistic-correction.pdf.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology MeasureTheory
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging

variable {S A : Type*} [Fintype S] {M : MDP S A ℝ} {γ : ℝ}

/-! ### Along one path -/

-- If `y (t + 1) ≤ (1 - a t) * y t + a t * e t` with gains in `[0, 1]` of divergent sum and
-- inputs tending to `0`, then `y t` is eventually below every positive `ε`.
private theorem eventually_le_of_averaging {a e y : ℕ → ℝ} (ha : ∀ t, a t ∈ Set.Icc (0 : ℝ) 1)
    (hdiv : Tendsto (fun n => ∑ t ∈ Finset.range n, a t) atTop atTop)
    (he : Tendsto e atTop (𝓝 0)) (hy : ∀ t, y (t + 1) ≤ (1 - a t) * y t + a t * e t) :
    ∀ ε > 0, ∀ᶠ t in atTop, y t ≤ ε := by
  let x : ℕ → ℝ := fun t => Nat.rec (y 0) (fun t xt => (1 - a t) * xt + a t * e t) t
  have hx : ∀ t, x (t + 1) = (1 - a t) * x t + a t * e t := fun t => rfl
  have hyx : ∀ t, y t ≤ x t := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [hx]
      exact (hy t).trans (by gcongr; linarith [(ha t).2])
  have hx0 := MetaMathlibExt.tendsto_zero_of_averaging ha hdiv he hx
  intro ε hε
  filter_upwards [hx0.eventually (ge_mem_nhds hε)] with t ht
  exact (hyx t).trans ht

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

-- The Bellman operator of a rule is affine: its value at a convex combination of `X` and
-- `Y + w` is the same combination of its values at `X` and `Y`, plus the image of `w` by `γ P`.
private theorem policyBellman_combination (μ : S → A) (a : ℝ) (X Y w : S → ℝ) (s : S) :
    policyBellman M γ μ (fun s => (1 - a) * X s + a * (Y s + w s)) s =
      (1 - a) * policyBellman M γ μ X s + a * policyBellman M γ μ Y s +
        a * (γ * ∑ s', M.prob s (μ s) s' * w s') := by
  have h : ∑ s', M.prob s (μ s) s' * ((1 - a) * X s' + a * (Y s' + w s')) =
      (1 - a) * ∑ s', M.prob s (μ s) s' * X s' + a * ∑ s', M.prob s (μ s) s' * Y s' +
        a * ∑ s', M.prob s (μ s) s' * w s' := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [policyBellman, qValue, h]
  ring

variable [Fintype A] [Nonempty A]

include hM hγ0 hγ1 in
-- (Tsitsiklis 2002, Lemma 2(b), for rewards.) If `T V ≥ V - c` and `μ` is greedy for `V`, then
-- the value of `μ` is at least `T V - γ c / (1 - γ)`.
private theorem bellman_sub_le_policyValue {V : S → ℝ} {μ : S → A} {c : ℝ}
    (hgreedy : policyBellman M γ μ V = bellman M γ V) (hV : ∀ s, V s - c ≤ bellman M γ V s)
    (s : S) : bellman M γ V s - γ * c / (1 - γ) ≤ policyValue M γ hM hγ0 hγ1 μ s := by
  have h1 : (1 - γ) ≠ 0 := (sub_pos.2 hγ1).ne'
  set W : S → ℝ := fun s => V s - c / (1 - γ)
  have hTW : ∀ s, bellman M γ V s - γ * c / (1 - γ) ≤ policyBellman M γ μ W s := fun s => by
    have := policyBellman_sub_le hM hγ0 μ (V := V) (W := W) (m := c / (1 - γ))
      (fun s => by simp [W]) s
    rw [hgreedy] at this
    rw [mul_div_assoc]
    linarith
  have hW : W ≤ policyValue M γ hM hγ0 hγ1 μ := by
    refine le_policyValue_of_le_policyBellman hM hγ0 hγ1 μ fun s => ?_
    have := hTW s
    have := hV s
    have hc : c + γ * c / (1 - γ) = c / (1 - γ) := by field_simp; ring
    simp only [W]
    linarith
  have := policyBellman_sub_le hM hγ0 μ (V := W) (W := policyValue M γ hM hγ0 hγ1 μ) (m := 0)
    (fun s => by linarith [hW s]) s
  rw [policyBellman_policyValue] at this
  linarith [hTW s]

include hM hγ0 hγ1 in
-- If the estimates converge to the optimal value, rules greedy for them are eventually optimal.
private theorem eventually_policyValue_eq {V : ℕ → S → ℝ} {μ : ℕ → S → A}
    (hgreedy : ∀ t, policyBellman M γ (μ t) (V t) = bellman M γ (V t))
    (hV : Tendsto V atTop (𝓝 (optimalValue M γ hM hγ0 hγ1))) :
    ∀ᶠ t in atTop, policyValue M γ hM hγ0 hγ1 (μ t) = optimalValue M γ hM hγ0 hγ1 := by
  set Vs := optimalValue M γ hM hγ0 hγ1
  have hVs : bellman M γ Vs = Vs := bellman_optimalValue hM hγ0 hγ1
  have hev : ∀ s a, ∀ᶠ t in atTop, qValue M γ Vs s a < Vs s → μ t s ≠ a := fun s a => by
    by_cases ha : qValue M γ Vs s a < Vs s
    swap
    · exact Eventually.of_forall fun _ h => absurd h ha
    have hT := ((continuous_apply s).tendsto _).comp
      ((bellman_contracting hM hγ0 hγ1).2.continuous.tendsto Vs |>.comp hV)
    have hQ := ((continuous_apply s).tendsto _).comp
      ((policyBellman_contracting hM hγ0 hγ1 fun _ => a).2.continuous.tendsto Vs |>.comp hV)
    have hlim := hT.sub hQ
    simp only [Function.comp_def, hVs] at hlim
    change Tendsto _ atTop (𝓝 (Vs s - qValue M γ Vs s a)) at hlim
    filter_upwards [hlim.eventually (lt_mem_nhds (sub_pos.2 ha))] with t ht _ hμ
    have := congrFun (hgreedy t) s
    simp only [policyBellman, hμ] at this ht
    linarith
  filter_upwards [eventually_all.2 fun s => eventually_all.2 fun a => hev s a] with t ht
  refine (eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 (μ t) (funext fun s => ?_)).symm
  change qValue M γ Vs s (μ t s) = Vs s
  have hle : qValue M γ Vs s (μ t s) ≤ Vs s :=
    (Finset.le_sup' (qValue M γ Vs s) (Finset.mem_univ _)).trans_eq (congrFun hVs s)
  exact le_antisymm hle (not_lt.1 fun h => ht s (μ t s) h rfl)

/-- **Optimistic policy iteration converges, along one path.** Let $M$ be a Markov decision
process with a finite set of states $S$, a nonempty finite set of actions, real rewards
$r(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over
$s'$, and let $0 \le \gamma < 1$. Write $T$ for its Bellman optimality operator,
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')\bigr)$, $T_\mu$ for the
Bellman operator of a decision rule $\mu$ (a map from states to actions), $V^\mu$ for the value
of $\mu$, the solution of $V^\mu = T_\mu V^\mu$, and $V^*$ for the optimal value. Let
$\alpha_t \in [0, 1]$ be step sizes with $\sum_t \alpha_t = \infty$, let $w_t$ be real functions
on the states (the noise), and let $V_t$ and $\mu_t$ satisfy, for every $t$ and every state $s$,
$$T_{\mu_t} V_t = T V_t, \qquad
V_{t+1}(s) = (1 - \alpha_t) V_t(s) + \alpha_t \bigl(V^{\mu_t}(s) + w_t(s)\bigr).$$
Suppose that the noise averages out: there are functions $z_t$ and $z'_t$ on the states with
$z_{t+1} = (1 - \alpha_t) z_t + \alpha_t w_t$ and
$z'_{t+1}(s) = (1 - \alpha_t) z'_t(s) + \alpha_t \bigl(w_t(s) -
\gamma \sum_{s'} P(s, \mu_t(s), s') w_t(s')\bigr)$, both tending to $0$. Then $V_t \to V^*$, and
$V^{\mu_t} = V^*$ for all large $t$.

Source: derived here, following the proof of J. N. Tsitsiklis, *On the Convergence of Optimistic
Policy Iteration*, Journal of Machine Learning Research 3, 59–72, 2002, Proposition 1 (read).
Its Lemma 2 and its comparison of the Bellman residual with an averaged noise are used as there.
Its comparison with a contracting iteration started at a time that depends on the whole path is
replaced by a contraction of the positive part of $V^* - V_t + z_t$. -/
theorem tendsto_optimisticPolicyIteration {V : ℕ → S → ℝ} {μ : ℕ → S → A} {α : ℕ → ℝ}
    {w z z' : ℕ → S → ℝ} (hα : ∀ t, α t ∈ Set.Icc (0 : ℝ) 1)
    (hdiv : Tendsto (fun n => ∑ t ∈ Finset.range n, α t) atTop atTop)
    (hgreedy : ∀ t, policyBellman M γ (μ t) (V t) = bellman M γ (V t))
    (hV : ∀ t s, V (t + 1) s =
      (1 - α t) * V t s + α t * (policyValue M γ hM hγ0 hγ1 (μ t) s + w t s))
    (hz : ∀ t s, z (t + 1) s = (1 - α t) * z t s + α t * w t s)
    (hz' : ∀ t s, z' (t + 1) s = (1 - α t) * z' t s +
      α t * (w t s - γ * ∑ s', M.prob s (μ t s) s' * w t s'))
    (hz0 : Tendsto z atTop (𝓝 0)) (hz'0 : Tendsto z' atTop (𝓝 0)) :
    Tendsto V atTop (𝓝 (optimalValue M γ hM hγ0 hγ1)) ∧
      ∀ᶠ t in atTop, policyValue M γ hM hγ0 hγ1 (μ t) = optimalValue M γ hM hγ0 hγ1 := by
  set Vs := optimalValue M γ hM hγ0 hγ1
  set Vμ := fun t => policyValue M γ hM hγ0 hγ1 (μ t)
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  have hzs : ∀ s, Tendsto (fun t => z t s) atTop (𝓝 0) := fun s =>
    ((continuous_apply s).tendsto 0).comp hz0
  have hz's : ∀ s, Tendsto (fun t => z' t s) atTop (𝓝 0) := fun s =>
    ((continuous_apply s).tendsto 0).comp hz'0
  have hzn : Tendsto (fun t => ‖z t‖) atTop (𝓝 0) := by simpa using hz0.norm
  have hzle : ∀ t s, |z t s| ≤ ‖z t‖ := fun t s => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (z t) s
  have hV' : ∀ t, V (t + 1) = fun s => (1 - α t) * V t s + α t * (Vμ t s + w t s) :=
    fun t => funext (hV t)
  -- The Bellman residual, corrected by the averaged noise, shrinks at most by `1 - α t`.
  have hres : ∀ t s, (1 - α t) * (bellman M γ (V t) s - V t s + z' t s) ≤
      bellman M γ (V (t + 1)) s - V (t + 1) s + z' (t + 1) s := fun t s => by
    have h1 := policyBellman_le_bellman (M := M) (γ := γ) (μ t) (V (t + 1)) s
    have h2 := policyBellman_combination (M := M) (γ := γ) (μ t) (α t) (V t) (Vμ t) (w t) s
    rw [← hV', hgreedy, policyBellman_policyValue] at h2
    linear_combination h1 - h2 + hV t s - hz' t s
  have hneg : ∀ s, ∀ ε > 0, ∀ᶠ t in atTop, V t s - bellman M γ (V t) s ≤ ε := fun s ε hε => by
    have h := eventually_le_of_averaging hα hdiv tendsto_const_nhds (e := fun _ => 0)
      (y := fun t => -(bellman M γ (V t) s - V t s + z' t s)) (fun t => by
        simp only [mul_zero, add_zero]
        linarith [hres t s]) (ε / 2) (half_pos hε)
    filter_upwards [h, (hz's s).eventually (ge_mem_nhds (half_pos hε))] with t h1 h2
    linarith
  -- The negative part of the residual tends to `0`.
  set c := fun t => ‖fun s => max (V t s - bellman M γ (V t) s) 0‖
  have hcV : ∀ t s, V t s - c t ≤ bellman M γ (V t) s := fun t s => by
    have := norm_le_pi_norm (fun s => max (V t s - bellman M γ (V t) s) 0) s
    rw [Real.norm_of_nonneg (le_max_right _ _)] at this
    linarith [le_max_left (V t s - bellman M γ (V t) s) 0]
  have hc : Tendsto c atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun t => hb.trans_le (norm_nonneg _),
      fun b hb => ?_⟩
    filter_upwards [eventually_all.2 fun s => hneg s (b / 2) (half_pos hb)] with t ht
    refine ((pi_norm_le_iff_of_nonneg (half_pos hb).le).2 fun s => ?_).trans_lt (half_lt_self hb)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (ht s) (half_pos hb).le
  -- Upper side: no rule beats the optimal value.
  have hup : ∀ s, ∀ ε > 0, ∀ᶠ t in atTop, V t s - Vs s ≤ ε := fun s ε hε => by
    have h := eventually_le_of_averaging hα hdiv tendsto_const_nhds (e := fun _ => 0)
      (y := fun t => V t s - Vs s - z t s) (fun t => by
        have := policyValue_le_optimalValue hM hγ0 hγ1 (μ t) s
        have := mul_le_mul_of_nonneg_left this (hα t).1
        simp only [mul_zero, add_zero, hV, hz, Vμ] at *
        nlinarith) (ε / 2) (half_pos hε)
    filter_upwards [h, (hzs s).eventually (ge_mem_nhds (half_pos hε))] with t h1 h2
    linarith
  -- Lower side: the positive part of `V* - V_t + z_t` contracts up to a vanishing term.
  set q := fun t s => Vs s - V t s + z t s
  set Q := fun t => ‖fun s => max (q t s) 0‖
  have hqQ : ∀ t s, q t s ≤ Q t := fun t s => by
    have := norm_le_pi_norm (fun s => max (q t s) 0) s
    rw [Real.norm_of_nonneg (le_max_right _ _)] at this
    exact (le_max_left _ _).trans this
  set δ := fun t => (γ * ‖z t‖ + γ * c t / (1 - γ)) / (1 - γ)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have := (((hzn.const_mul γ).add ((hc.const_mul γ).div_const (1 - γ))).div_const (1 - γ))
    simpa [δ] using this
  have hδ0 : ∀ t, 0 ≤ δ t := fun t =>
    div_nonneg (add_nonneg (mul_nonneg hγ0 (norm_nonneg _))
      (div_nonneg (mul_nonneg hγ0 (norm_nonneg _)) h1γ.le)) h1γ.le
  have hstep : ∀ t, Q (t + 1) ≤ (1 - α t * (1 - γ)) * Q t + α t * (1 - γ) * δ t := fun t => by
    have hα0 := (hα t).1
    have hQ0 : 0 ≤ Q t := norm_nonneg _
    have hrhs : 0 ≤ (1 - α t * (1 - γ)) * Q t + α t * (1 - γ) * δ t := by
      have : 0 ≤ 1 - α t * (1 - γ) := by nlinarith [(hα t).2]
      positivity
    refine (pi_norm_le_iff_of_nonneg hrhs).2 fun s => ?_
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine max_le ?_ hrhs
    -- `V* - T V_t ≤ γ (Q t + ‖z t‖)`, through the rule greedy for `V*`.
    have hT : Vs s - bellman M γ (V t) s ≤ γ * (Q t + ‖z t‖) := by
      have h := policyBellman_sub_le hM hγ0 (greedy M γ Vs) (V := Vs) (W := V t)
        (m := Q t + ‖z t‖) (fun s => by linarith [hqQ t s, neg_abs_le (z t s), hzle t s]) s
      rw [policyBellman_greedy, bellman_optimalValue hM hγ0 hγ1] at h
      linarith [policyBellman_le_bellman (M := M) (γ := γ) (greedy M γ Vs) (V t) s]
    have hL := bellman_sub_le_policyValue hM hγ0 hγ1 (hgreedy t) (hcV t) s
    have hq : q (t + 1) s = (1 - α t) * q t s + α t * (Vs s - Vμ t s) := by
      simp only [q, hV, hz, Vμ]
      ring
    have hδt : γ * ‖z t‖ + γ * c t / (1 - γ) = (1 - γ) * δ t := by
      simp only [δ]
      field_simp
    have hgap : Vs s - Vμ t s ≤ γ * Q t + (1 - γ) * δ t := by
      simp only [Vμ]
      rw [← hδt]
      nlinarith [hT, hL]
    have h1 : (1 - α t) * q t s ≤ (1 - α t) * Q t :=
      mul_le_mul_of_nonneg_left (hqQ t s) (by linarith [(hα t).2])
    have h2 : α t * (Vs s - Vμ t s) ≤ α t * (γ * Q t + (1 - γ) * δ t) :=
      mul_le_mul_of_nonneg_left hgap hα0
    rw [hq]
    nlinarith [h1, h2]
  have hlow : ∀ s, ∀ ε > 0, ∀ᶠ t in atTop, Vs s - V t s ≤ ε := fun s ε hε => by
    have ha : ∀ t, α t * (1 - γ) ∈ Set.Icc (0 : ℝ) 1 := fun t =>
      ⟨mul_nonneg (hα t).1 h1γ.le, by nlinarith [(hα t).1, (hα t).2]⟩
    have hdiv' : Tendsto (fun n => ∑ t ∈ Finset.range n, α t * (1 - γ)) atTop atTop := by
      simp only [← Finset.sum_mul]
      exact hdiv.atTop_mul_const h1γ
    have h := eventually_le_of_averaging ha hdiv' hδ hstep (ε / 2) (half_pos hε)
    filter_upwards [h, hzn.eventually (ge_mem_nhds (half_pos hε))] with t h1 h2
    have h3 : Vs s - V t s + z t s ≤ Q t := hqQ t s
    linarith [hzle t s, neg_le_abs (z t s)]
  have hlim : Tendsto V atTop (𝓝 Vs) := tendsto_pi_nhds.2 fun s => tendsto_order.2
    ⟨fun b hb => (hlow s _ (half_pos (sub_pos.2 hb))).mono fun t ht => by linarith,
      fun b hb => (hup s _ (half_pos (sub_pos.2 hb))).mono fun t ht => by linarith⟩
  exact ⟨hlim, eventually_policyValue_eq hM hγ0 hγ1 hgreedy hlim⟩

/-! ### Almost surely -/

omit [Fintype S] [Fintype A] [Nonempty A] in
-- The running average started from `0` at time `0` follows the averaging recursion.
private theorem restart_zero_succ {Ω : Type*} (α x : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    restart α x 0 (t + 1) ω = (1 - α t ω) * restart α x 0 t ω + α t ω * x t ω := by
  simp only [restart, Nat.zero_add]

/-- **Optimistic policy iteration converges almost surely.** Let $M$ be a Markov decision process
with a finite set of states $S$, a nonempty finite set of actions, real rewards $r(s, a)$ and
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$. Write $T$ for its Bellman optimality operator,
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')\bigr)$, $T_\mu$ for the
Bellman operator of a decision rule $\mu$ (a map from states to actions), $V^\mu$ for the value
of $\mu$ and $V^*$ for the optimal value. On a probability space with a filtration
$(\mathcal F_t)_{t \ge 0}$, let $\alpha_t$ be real random variables, $\mu_t$ random decision
rules, and $V_t$ and $w_t$ random real functions on the states, such that:
1. $\alpha_t$ is $\mathcal F_t$-measurable, and the event $\mu_t(s) = a$ is in $\mathcal F_t$
   for every state $s$ and action $a$;
2. each $w_t(s)$ is $\mathcal F_{t+1}$-measurable and, given $\mathcal F_t$, has conditional mean
   $0$ and conditional second moment at most a constant $K$; both are stated for the conditional
   expectations of the positive part, the negative part and the square of $w_t(s)$, which need
   no integrability, and they hold for a square-integrable $w_t(s)$ with
   $E[w_t(s) \mid \mathcal F_t] = 0$ and $E[w_t(s)^2 \mid \mathcal F_t] \le K$;
3. almost surely, $\alpha_t \in [0, 1]$ for every $t$, $\sum_t \alpha_t = \infty$, and
   $\sum_{t < n} \alpha_t^2 \le C$ for every $n$, for a constant $C$;
4. almost surely, for every $t$ and every state $s$, $T_{\mu_t} V_t = T V_t$ and
   $V_{t+1}(s) = (1 - \alpha_t) V_t(s) + \alpha_t \bigl(V^{\mu_t}(s) + w_t(s)\bigr)$.

Then almost surely $V_t \to V^*$, and $V^{\mu_t} = V^*$ for all large $t$. All states are
updated at every step, each with an unbiased estimate $V^{\mu_t}(s) + w_t(s)$ of the value of
the current rule (the synchronous case). No measurability of $V_t$ is assumed.

Source: J. N. Tsitsiklis, *On the Convergence of Optimistic Policy Iteration*, Journal of
Machine Learning Research 3, 59–72, 2002, Proposition 1 (read), stated there for costs instead
of rewards, deterministic step sizes with $\sum_t \alpha_t = \infty$ and
$\sum_t \alpha_t^2 < \infty$, and noise with bounded conditional variance; here with adapted
step sizes in $[0, 1]$. The source states the convergence of the estimates; the eventual
optimality of the greedy rules is derived here. The proof is derived here from that of the
source: along almost every path, two averages of the noise started at time $0$ tend to $0$, and a
deterministic argument applies to that path. The proof of the source uses a time that depends on
the whole path, which the author's errata repairs (J. N. Tsitsiklis, *Errata: On the Convergence
of Optimistic Policy Iteration*, October 9, 2020, posted at
web.mit.edu/jnt/www/Papers/J089-02-jnt-optimistic-correction.pdf); the proof here uses no such
time. -/
theorem ae_tendsto_optimisticPolicyIteration {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {V : ℕ → Ω → S → ℝ}
    {μ : ℕ → Ω → S → A} {α : ℕ → Ω → ℝ} {w : ℕ → Ω → S → ℝ} {C K : ℝ}
    (hα_adapted : StronglyAdapted ℱ α)
    (hμ_meas : ∀ t s a, MeasurableSet[ℱ t] {ω | μ t ω s = a})
    (hw_meas : ∀ t s, StronglyMeasurable[ℱ (t + 1)] fun ω => w t ω s)
    (hw : ∀ t s, IsCenteredNoise (ℱ t) P (fun ω => w t ω s) fun _ => K)
    (hα01 : ∀ᵐ ω ∂P, ∀ t, α t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ t ∈ Finset.range n, α t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂P, ∀ n, ∑ t ∈ Finset.range n, α t ω ^ 2 ≤ C)
    (hgreedy : ∀ᵐ ω ∂P, ∀ t, policyBellman M γ (μ t ω) (V t ω) = bellman M γ (V t ω))
    (hV : ∀ᵐ ω ∂P, ∀ t s, V (t + 1) ω s =
      (1 - α t ω) * V t ω s + α t ω * (policyValue M γ hM hγ0 hγ1 (μ t ω) s + w t ω s)) :
    ∀ᵐ ω ∂P, Tendsto (fun t => V t ω) atTop (𝓝 (optimalValue M γ hM hγ0 hγ1)) ∧
      ∀ᶠ t in atTop, policyValue M γ hM hγ0 hγ1 (μ t ω) = optimalValue M γ hM hγ0 hγ1 := by
  -- Every noise of the contract averages out, by the noise-averaging lemma.
  have havg : ∀ (K' : ℝ) (x : ℕ → Ω → ℝ), (∀ t, StronglyMeasurable[ℱ (t + 1)] (x t)) →
      (∀ t, IsCenteredNoise (ℱ t) P (x t) fun _ => K') →
      ∀ᵐ ω ∂P, Tendsto (fun t => restart α x 0 t ω) atTop (𝓝 0) := fun K' x hxm hx =>
    ae_tendsto_zero (B := fun _ _ => K') hα_adapted (fun _ => stronglyMeasurable_const) hxm hx
      hα01 hα_div hα_sq (Eventually.of_forall fun _ => ⟨K', by rintro _ ⟨_, rfl⟩; exact le_rfl⟩)
      (Eventually.of_forall fun ω t => restart_zero_succ α x t ω)
  -- The noise restricted to the event `μ_t(s) = a` satisfies the contract.
  have hind : ∀ t s a s', IsCenteredNoise (ℱ t) P
      ({ω | μ t ω s = a}.indicator fun ω => w t ω s') fun _ => max K 0 := fun t s a s' => by
    obtain ⟨h1, h2, h3⟩ := (hw t s').localize (ℱ.le t)
      (((hw_meas t s').mono (ℱ.le (t + 1))).measurable) (hμ_meas t s a) (le_max_right K 0)
      fun _ _ => le_max_left K 0
    exact IsCenteredNoise.of_memLp h1 h2 h3
  have hz := ae_all_iff.2 fun s =>
    havg K (fun t ω => w t ω s) (fun t => hw_meas t s) fun t => hw t s
  have hζ := ae_all_iff.2 fun s => ae_all_iff.2 fun a => ae_all_iff.2 fun s' =>
    havg (max K 0) (fun t => {ω | μ t ω s = a}.indicator fun ω => w t ω s')
      (fun t => (hw_meas t s').indicator (ℱ.mono (Nat.le_succ t) _ (hμ_meas t s a)))
      fun t => hind t s a s'
  filter_upwards [hz, hζ, hα01, hα_div, hgreedy, hV] with ω hzω hζω hαω hdivω hgω hVω
  set z : ℕ → S → ℝ := fun t s => restart α (fun t ω => w t ω s) 0 t ω
  set ζ : S → A → S → ℕ → ℝ := fun s a s' t =>
    restart α (fun t => {ω | μ t ω s = a}.indicator fun ω => w t ω s') 0 t ω
  set z' : ℕ → S → ℝ := fun t s => z t s - γ * ∑ a, ∑ s', M.prob s a s' * ζ s a s' t
  have hzrec : ∀ t s, z (t + 1) s = (1 - α t ω) * z t s + α t ω * w t ω s := fun t s =>
    restart_zero_succ α _ t ω
  have hz'rec : ∀ t s, z' (t + 1) s = (1 - α t ω) * z' t s +
      α t ω * (w t ω s - γ * ∑ s', M.prob s (μ t ω s) s' * w t ω s') := fun t s => by
    have hζrec : ∀ a s', ζ s a s' (t + 1) = (1 - α t ω) * ζ s a s' t +
        α t ω * {ω | μ t ω s = a}.indicator (fun ω => w t ω s') ω := fun a s' =>
      restart_zero_succ α _ t ω
    have hsum : ∑ a, ∑ s', M.prob s a s' * ζ s a s' (t + 1) =
        (1 - α t ω) * ∑ a, ∑ s', M.prob s a s' * ζ s a s' t +
          α t ω * ∑ s', M.prob s (μ t ω s) s' * w t ω s' := by
      have hsel : ∑ a, ∑ s', M.prob s a s' * {ω | μ t ω s = a}.indicator (fun ω => w t ω s') ω =
          ∑ s', M.prob s (μ t ω s) s' * w t ω s' := by
        rw [Finset.sum_eq_single_of_mem (μ t ω s) (Finset.mem_univ _) fun a _ ha =>
          Finset.sum_eq_zero fun s' _ => by
            rw [Set.indicator_of_notMem (fun h => ha (Eq.symm (by exact h))), mul_zero]]
        exact Finset.sum_congr rfl fun s' _ => by
          rw [Set.indicator_of_mem (show ω ∈ {ω' | μ t ω' s = μ t ω s} from rfl)]
      rw [← hsel, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [hζrec]
      ring
    simp only [z']
    rw [hsum, hzrec]
    ring
  have hz0 : Tendsto z atTop (𝓝 0) := tendsto_pi_nhds.2 hzω
  have hz'0 : Tendsto z' atTop (𝓝 0) := tendsto_pi_nhds.2 fun s => by
    have hlim : Tendsto (fun t => z' t s) atTop
        (𝓝 (0 - γ * ∑ a : A, ∑ s' : S, M.prob s a s' * 0)) :=
      (hzω s).sub ((tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun s' _ =>
        (hζω s a s').const_mul (M.prob s a s')).const_mul γ)
    simpa using hlim
  exact tendsto_optimisticPolicyIteration hM hγ0 hγ1 (V := fun t => V t ω)
    (μ := fun t => μ t ω) (α := fun t => α t ω) (w := fun t => w t ω) hαω hdivω hgω hVω hzrec
    hz'rec hz0 hz'0

end Cslib.Algorithms.Lean.MarkovDecision
