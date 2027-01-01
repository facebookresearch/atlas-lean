/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.MultiStepOffPolicyValueIteration
import Mathlib.Tactic

/-!
# Tests for value iteration with multi-step improvement and multi-step evaluation

* With the trace level `c = 0`, the operator `R^p` is the one-step Bellman operator of `p` and
  every rate is `γ`: the algorithm is value iteration.
* If `c μ(a | x) ≥ 1` everywhere, every rate is `0`, and one iteration gives the optimal value
  from any start.
* With one state, `(1 - γ k) R^p V = ∑ a, p(a) r(a) + γ (1 - k) V`, where
  `k = ∑ a, min(c μ(a), p(a))`.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.MultiStep
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (StochasticPolicy stochValue)

namespace CSLibExtTest.Algorithms.Lean.MDP.MultiStepOffPolicyValueIteration

universe u

section General

variable {S A : Type u} [Fintype S] [DecidableEq S] [Fintype A]

omit [Fintype S] [DecidableEq S] in
/-- With the trace level `0`, the trace kernel vanishes. -/
theorem traceKernel_zero (M : MDP S A ℝ) (μ p : StochasticPolicy S A) :
    VTrace.traceKernel 0 M p μ = 0 := by
  ext x y
  simp only [VTrace.traceKernel, VTrace.truncatedRatio, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [min_eq_left (div_nonneg (p.prob_nonneg x a) (μ.prob_nonneg x a)), mul_zero, zero_mul]

/-- **No traces: one-step evaluation.** With `c = 0`, `R^p V` is the one-step Bellman operator
`x ↦ ∑ a, p(a | x) (r(x, a) + γ ∑ y, P(x, a, y) V(y))` of `p`. -/
example [Nonempty A] {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (μ p : StochasticPolicy S A) (V : S → ℝ) :
    operator M γ 0 μ p V = fun x => ∑ a, p.prob x a * qValue M γ V x a :=
  (((operator_spec hM hγ0 hγ1 le_rfl μ).1 p V).2 _ fun x => by
    simp [traceKernel_zero]).symm

/-- **No traces: the rate is `γ`.** With `c = 0`, the rate of every policy is `γ`, the rate of
value iteration. -/
example [Nonempty S] (M : MDP S A ℝ) (γ : ℝ) (μ p : StochasticPolicy S A) :
    rate M γ 0 μ p = γ := by
  have h : ∀ x, γ * ∑ a, (p.prob x a - μ.prob x a * VTrace.truncatedRatio 0 p μ x a) = γ :=
    fun x => by
      rw [Finset.sum_congr rfl fun a _ => by
        rw [VTrace.truncatedRatio, min_eq_left (div_nonneg (p.prob_nonneg x a)
          (μ.prob_nonneg x a)), mul_zero, sub_zero], p.sum_prob, mul_one]
  simp only [rate, traceKernel_zero, smul_zero, sub_zero, inv_one, Matrix.one_mulVec, h,
    ciSup_const]

/-- **Long traces: one iteration.** If `c μ(a | x) ≥ 1` for all `x` and `a`, every rate is `0`,
and the first iterate of the algorithm is the optimal value, from any start. -/
example [Nonempty A] {M : MDP S A ℝ} (hM : M.Stochastic) {γ c : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hc : 0 ≤ c) (μ : StochasticPolicy S A) (hμc : ∀ x a, 1 ≤ c * μ.prob x a)
    {πstar : StochasticPolicy S A}
    (hstar : stochValue M γ hM hγ0 hγ1 πstar = optimalValue M γ hM hγ0 hγ1)
    (V : ℕ → S → ℝ) (π : ℕ → StochasticPolicy S A)
    (hgreedy : ∀ i p x, operator M γ c μ p (V i) x ≤ operator M γ c μ (π (i + 1)) (V i) x)
    (hV : ∀ i, V (i + 1) = operator M γ c μ (π (i + 1)) (V i)) :
    V 1 = optimalValue M γ hM hγ0 hγ1 := by
  have hrate : ∀ p, rate M γ c μ p = 0 := fun p => by
    have h0 : (fun x => γ * ∑ a, (p.prob x a - μ.prob x a * VTrace.truncatedRatio c p μ x a)) =
        0 := funext fun x => by
      have hk : ∀ a, μ.prob x a * VTrace.truncatedRatio c p μ x a = p.prob x a := fun a => by
        have hμ : 0 < μ.prob x a := lt_of_le_of_ne (μ.prob_nonneg x a) fun h => by
          have := hμc x a
          rw [← h, mul_zero] at this
          linarith
        have hp1 : p.prob x a ≤ 1 := (Finset.single_le_sum (fun b _ => p.prob_nonneg x b)
          (Finset.mem_univ a)).trans_eq (p.sum_prob x)
        rw [VTrace.truncatedRatio, min_eq_right ((div_le_iff₀ hμ).2 (hp1.trans (hμc x a))),
          mul_div_cancel₀ _ hμ.ne']
      simp [hk]
    simp only [rate, h0, Matrix.mulVec_zero, Pi.zero_apply, Real.iSup_const_zero]
  obtain ⟨h1, h2, -, -⟩ := multiStep_value_iteration_le hM hγ0 hγ1 hc μ hstar V π hgreedy hV
  set B := ∑ x, |optimalValue M γ hM hγ0 hγ1 x - V 0 x| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hle : ∀ x, |optimalValue M γ hM hγ0 hγ1 x - V 0 x| ≤ B := fun x =>
    Finset.single_le_sum (f := fun x => |optimalValue M γ hM hγ0 hγ1 x - V 0 x|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  funext x
  have a1 := h1 B hB0 (fun x => (le_abs_self _).trans (hle x)) 1 x
  have a2 := h2 B hB0 (fun x => by
    have := hle x
    rw [abs_sub_comm] at this
    exact (le_abs_self _).trans this) 1 x
  simp only [hrate, pow_one, zero_mul, Finset.prod_range_one] at a1 a2
  linarith

end General

/-- **One state.** With a single state, `(1 - γ k) R^p V = ∑ a, p(a) r(a) + γ (1 - k) V`, where
`k = ∑ a, μ(a) min(c, p(a)/μ(a))` is the total weight of the traces. -/
example {A : Type} [Fintype A] [Nonempty A] {M : MDP Unit A ℝ} (hM : M.Stochastic) {γ c : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hc : 0 ≤ c) (μ p : StochasticPolicy Unit A) (V : Unit → ℝ) :
    (1 - γ * ∑ a, μ.prob () a * VTrace.truncatedRatio c p μ () a) * operator M γ c μ p V () =
      ∑ a, p.prob () a * M.reward () a +
        γ * (1 - ∑ a, μ.prob () a * VTrace.truncatedRatio c p μ () a) * V () := by
  have hP : ∀ a, M.prob () a () = 1 := fun a => by simpa using hM.2 () a
  have h := ((operator_spec hM hγ0 hγ1 hc μ).1 p V).1 ()
  have hK : ∑ y, VTrace.traceKernel c M p μ () y * (operator M γ c μ p V y - V y) =
      (∑ a, μ.prob () a * VTrace.truncatedRatio c p μ () a) *
        (operator M γ c μ p V () - V ()) := by
    rw [Fintype.sum_unique, Finset.sum_mul]
    simp only [VTrace.traceKernel, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (default : Unit) = () from rfl, hP, mul_one]
  have hq : ∑ a, p.prob () a * qValue M γ V () a =
      ∑ a, p.prob () a * M.reward () a + γ * V () := by
    have : ∀ a, qValue M γ V () a = M.reward () a + γ * V () := fun a => by
      rw [qValue, Fintype.sum_unique, show (default : Unit) = () from rfl, hP, one_mul]
    rw [Finset.sum_congr rfl fun a _ => by rw [this a, mul_add], Finset.sum_add_distrib,
      ← Finset.sum_mul, p.sum_prob, one_mul]
  rw [hK, hq] at h
  linear_combination h

end CSLibExtTest.Algorithms.Lean.MDP.MultiStepOffPolicyValueIteration
