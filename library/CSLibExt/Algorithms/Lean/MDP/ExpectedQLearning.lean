/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellman
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Expected Q-learning: the contraction product and two step-size schedules

Expected (synchronous, noise-free) Q-learning moves every action value toward its backup,
`Q_{k+1} = (1 - α_k) Q_k + α_k T Q_k` with step sizes `α_k ∈ [0, 1]`, where `T = qBellman M γ`
is the Q-form Bellman operator, a `γ`-contraction (`qBellman_contracting`) with fixed point
`Q* = optimalQ M γ …`.

* `ExpectedQLearning.dist_optimalQ_le`: `‖Q_t - Q*‖ ≤ ∏_{k<t} (1 - (1 - γ) α_k) ‖Q_0 - Q*‖` in
  the supremum distance. The tests show that equality holds for the Markov decision process with
  one state and one action, for every sequence of step sizes.
* `ExpectedQLearning.prod_stepSize_bounds`: with `α_k = 1/(k+1)` the product lies between
  `γ t^{-(1-γ)}` and `(t+1)^{-(1-γ)}`, so even without noise the error can decay as slowly
  as `t^{-(1-γ)}`; with the rescaled steps `α_k = 1/(1 + (1-γ)(k+1))` it equals `1/(1 + (1-γ) t)`.

## Implementation notes

Both bounds for `α_k = 1/(k+1)` are proved by induction on `t`, each step by Bernoulli's
inequality `(1 + s) ^ p ≤ 1 + p s` for `s ≥ -1` and `p ∈ [0, 1]`
(`rpow_one_add_le_one_add_mul_self`); the rescaled product telescopes.

## References

* C. Szepesvári, *The Asymptotic Convergence-Rate of Q-learning*, Advances in Neural Information
  Processing Systems 10 (1997) (not read; unverified), as background.
* E. Even-Dar and Y. Mansour, *Learning Rates for Q-learning*, Journal of Machine Learning
  Research 5 (2003) (not read; unverified), as background.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

namespace ExpectedQLearning

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- **Expected Q-learning contracts by $1 - (1 - \gamma)\alpha_k$ at step $k$.** Let $M$ be a
Markov decision process with finitely many states and actions, stochastic transition laws and
real rewards, let $0 \le \gamma < 1$, and let $T$ be its Q-form Bellman operator, with fixed point
$Q^*$. Let $\alpha_k \in [0, 1]$ and $Q_{k+1} = (1 - \alpha_k) Q_k + \alpha_k T Q_k$ for every
$k$. Then for every $t$,
$$\lVert Q_t - Q^* \rVert_\infty \le \prod_{k<t} \bigl(1 - (1 - \gamma)\alpha_k\bigr)\,
\lVert Q_0 - Q^* \rVert_\infty.$$

Source: derived here. Background: C. Szepesvári, *The Asymptotic Convergence-Rate of
Q-learning*, Advances in Neural Information Processing Systems 10 (1997) (not read; unverified);
E. Even-Dar and Y. Mansour, *Learning Rates for Q-learning*, Journal of Machine Learning
Research 5 (2003) (not read; unverified). -/
theorem dist_optimalQ_le {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) {Q : ℕ → S × A → ℝ}
    (hQ : ∀ k, Q (k + 1) = (1 - α k) • Q k + α k • qBellman M γ (Q k)) (t : ℕ) :
    dist (Q t) (optimalQ M γ hM hγ0 hγ1) ≤
      (∏ k ∈ Finset.range t, (1 - (1 - γ) * α k)) * dist (Q 0) (optimalQ M γ hM hγ0 hγ1) := by
  set Qs := optimalQ M γ hM hγ0 hγ1
  have hT : ∀ R, ‖qBellman M γ R - Qs‖ ≤ γ * ‖R - Qs‖ := by
    intro R
    have h := (qBellman_contracting hM hγ0 hγ1).2.dist_le_mul R Qs
    rwa [Real.coe_toNNReal _ hγ0, qBellman_optimalQ hM hγ0 hγ1, dist_eq_norm,
      dist_eq_norm] at h
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨h0, h1⟩ := hα t
    have hdecomp : Q (t + 1) - Qs =
        (1 - α t) • (Q t - Qs) + α t • (qBellman M γ (Q t) - Qs) := by
      rw [hQ]
      simp only [smul_sub, sub_smul, one_smul]
      abel
    have hstep : dist (Q (t + 1)) Qs ≤ (1 - (1 - γ) * α t) * dist (Q t) Qs := by
      rw [dist_eq_norm, hdecomp, dist_eq_norm]
      calc ‖(1 - α t) • (Q t - Qs) + α t • (qBellman M γ (Q t) - Qs)‖
          ≤ ‖(1 - α t) • (Q t - Qs)‖ + ‖α t • (qBellman M γ (Q t) - Qs)‖ := norm_add_le _ _
        _ = (1 - α t) * ‖Q t - Qs‖ + α t * ‖qBellman M γ (Q t) - Qs‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]
        _ ≤ (1 - α t) * ‖Q t - Qs‖ + α t * (γ * ‖Q t - Qs‖) := by
          gcongr
          exact hT (Q t)
        _ = (1 - (1 - γ) * α t) * ‖Q t - Qs‖ := by ring
    have hfac : 0 ≤ 1 - (1 - γ) * α t := by nlinarith
    calc dist (Q (t + 1)) Qs ≤ (1 - (1 - γ) * α t) * dist (Q t) Qs := hstep
      _ ≤ (1 - (1 - γ) * α t) *
          ((∏ k ∈ Finset.range t, (1 - (1 - γ) * α k)) * dist (Q 0) Qs) :=
        mul_le_mul_of_nonneg_left ih hfac
      _ = (∏ k ∈ Finset.range (t + 1), (1 - (1 - γ) * α k)) * dist (Q 0) Qs := by
        rw [Finset.prod_range_succ]
        ring

-- Lower bound for the steps `1/(k+1)`: `(1 - β) t ^ (-β) ≤ ∏_{k<t} (1 - β/(k+1))` for `t ≥ 1`.
private theorem le_prod_harmonicStep {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {t : ℕ} (ht : 1 ≤ t) :
    (1 - β) * (t : ℝ) ^ (-β) ≤ ∏ k ∈ Finset.range t, (1 - β * (1 / ((k : ℝ) + 1))) := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have htpos : (0 : ℝ) < t := by exact_mod_cast ht
    have hfac : 0 ≤ 1 - β * (1 / ((t : ℝ) + 1)) := by
      rw [mul_one_div, sub_nonneg, div_le_one (by positivity)]
      linarith
    -- Bernoulli: `(t / (t + 1)) ^ β ≤ 1 - β / (t + 1)`.
    have hbern : ((t : ℝ) / (t + 1)) ^ β ≤ 1 - β * (1 / ((t : ℝ) + 1)) := by
      have h := rpow_one_add_le_one_add_mul_self (s := -(1 / ((t : ℝ) + 1)))
        (by rw [neg_le_neg_iff, div_le_one (by positivity)]; linarith) hβ0 hβ1
      have hs : (1 : ℝ) + -(1 / ((t : ℝ) + 1)) = t / (t + 1) := by field_simp; ring
      rw [hs] at h
      linarith
    have hkey : ((t : ℝ) + 1) ^ (-β) ≤ (t : ℝ) ^ (-β) * (1 - β * (1 / ((t : ℝ) + 1))) := by
      rw [Real.div_rpow htpos.le (by positivity)] at hbern
      have ha : 0 < (t : ℝ) ^ β := Real.rpow_pos_of_pos htpos β
      have hb : 0 < ((t : ℝ) + 1) ^ β := Real.rpow_pos_of_pos (by positivity) β
      rw [Real.rpow_neg htpos.le, Real.rpow_neg (by positivity)]
      calc (((t : ℝ) + 1) ^ β)⁻¹ = ((t : ℝ) ^ β)⁻¹ * ((t : ℝ) ^ β / ((t : ℝ) + 1) ^ β) := by
            field_simp
        _ ≤ ((t : ℝ) ^ β)⁻¹ * (1 - β * (1 / ((t : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hbern (inv_nonneg.mpr ha.le)
    rw [Finset.prod_range_succ, Nat.cast_add_one]
    calc (1 - β) * ((t : ℝ) + 1) ^ (-β)
        ≤ (1 - β) * ((t : ℝ) ^ (-β) * (1 - β * (1 / ((t : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left hkey (by linarith)
      _ = (1 - β) * (t : ℝ) ^ (-β) * (1 - β * (1 / ((t : ℝ) + 1))) := by ring
      _ ≤ (∏ k ∈ Finset.range t, (1 - β * (1 / ((k : ℝ) + 1)))) *
          (1 - β * (1 / ((t : ℝ) + 1))) := mul_le_mul_of_nonneg_right ih hfac

-- Upper bound for the steps `1/(k+1)`: `∏_{k<t} (1 - β/(k+1)) ≤ (t + 1) ^ (-β)`.
private theorem prod_harmonicStep_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (t : ℕ) :
    ∏ k ∈ Finset.range t, (1 - β * (1 / ((k : ℝ) + 1))) ≤ ((t : ℝ) + 1) ^ (-β) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht1 : (0 : ℝ) < t + 1 := by positivity
    have hx0 : 0 ≤ β * (1 / ((t : ℝ) + 1)) := by positivity
    have hx1 : β * (1 / ((t : ℝ) + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one ht1]
      linarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]
    -- Bernoulli: `((t + 2) / (t + 1)) ^ β ≤ 1 + β / (t + 1)`.
    have hbern : ((t : ℝ) + 1 + 1) ^ β ≤ ((t : ℝ) + 1) ^ β * (1 + β * (1 / ((t : ℝ) + 1))) := by
      have h := rpow_one_add_le_one_add_mul_self (s := 1 / ((t : ℝ) + 1))
        (by have : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
            linarith) hβ0 hβ1
      have hs : (1 : ℝ) + 1 / ((t : ℝ) + 1) = ((t : ℝ) + 1 + 1) / ((t : ℝ) + 1) := by
        field_simp
      rw [hs, Real.div_rpow (by positivity) ht1.le,
        div_le_iff₀ (Real.rpow_pos_of_pos ht1 β)] at h
      linarith
    have ha : 0 < ((t : ℝ) + 1) ^ β := Real.rpow_pos_of_pos ht1 β
    have hc : 0 < ((t : ℝ) + 1 + 1) ^ β := Real.rpow_pos_of_pos (by positivity) β
    rw [Finset.prod_range_succ, Nat.cast_add_one, Real.rpow_neg (by positivity)]
    rw [Real.rpow_neg ht1.le] at ih
    calc (∏ k ∈ Finset.range t, (1 - β * (1 / ((k : ℝ) + 1)))) * (1 - β * (1 / ((t : ℝ) + 1)))
        ≤ (((t : ℝ) + 1) ^ β)⁻¹ * (1 - β * (1 / ((t : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ ≤ (((t : ℝ) + 1 + 1) ^ β)⁻¹ := by
          set x := β * (1 / ((t : ℝ) + 1))
          have h1 := mul_le_mul_of_nonneg_left hbern (by linarith : 0 ≤ 1 - x)
          have h2 : (1 - x) * (((t : ℝ) + 1) ^ β * (1 + x)) ≤ ((t : ℝ) + 1) ^ β := by
            nlinarith [mul_nonneg ha.le (mul_self_nonneg x)]
          rw [inv_mul_le_iff₀ ha, ← div_eq_mul_inv, le_div_iff₀ hc]
          linarith

-- The rescaled steps telescope: `∏_{k<t} (1 - β/(1 + β (k + 1))) = 1/(1 + β t)`.
private theorem prod_rescaledStep {β : ℝ} (hβ0 : 0 ≤ β) (t : ℕ) :
    ∏ k ∈ Finset.range t, (1 - β * (1 / (1 + β * ((k : ℝ) + 1)))) = 1 / (1 + β * t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : 0 < 1 + β * (t : ℝ) := by positivity
    have h2 : 0 < 1 + β * ((t : ℝ) + 1) := by positivity
    rw [Finset.prod_range_succ, ih, Nat.cast_add_one]
    field_simp
    ring

/-- **The contraction product for two step-size schedules.** Let $0 \le \gamma \le 1$ and
$t \ge 1$. With the steps $\alpha_k = 1/(k+1)$,
$$\gamma\, t^{-(1-\gamma)} \le \prod_{k<t} \Bigl(1 - \frac{1 - \gamma}{k + 1}\Bigr)
\le (t + 1)^{-(1-\gamma)},$$
and with the rescaled steps $\alpha_k = 1/(1 + (1-\gamma)(k+1))$,
$$\prod_{k<t} \bigl(1 - (1 - \gamma)\alpha_k\bigr) = \frac{1}{1 + (1 - \gamma)\, t}.$$

Source: derived here. -/
theorem prod_stepSize_bounds {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {t : ℕ} (ht : 1 ≤ t) :
    γ * (t : ℝ) ^ (-(1 - γ)) ≤ ∏ k ∈ Finset.range t, (1 - (1 - γ) * (1 / ((k : ℝ) + 1))) ∧
      ∏ k ∈ Finset.range t, (1 - (1 - γ) * (1 / ((k : ℝ) + 1))) ≤ ((t : ℝ) + 1) ^ (-(1 - γ)) ∧
      ∏ k ∈ Finset.range t, (1 - (1 - γ) * (1 / (1 + (1 - γ) * ((k : ℝ) + 1)))) =
        1 / (1 + (1 - γ) * t) := by
  have hβ0 : 0 ≤ 1 - γ := by linarith
  have hβ1 : 1 - γ ≤ 1 := by linarith
  refine ⟨?_, prod_harmonicStep_le hβ0 hβ1 t, prod_rescaledStep hβ0 t⟩
  simpa only [sub_sub_cancel] using le_prod_harmonicStep hβ0 hβ1 ht

end ExpectedQLearning

end Cslib.Algorithms.Lean.MarkovDecision
