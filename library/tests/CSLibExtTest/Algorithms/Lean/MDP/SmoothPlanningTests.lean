/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.SmoothPlanning
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for planning with smooth Bellman operators

* A planner that calls the generative model once and returns the reward makes one call, and its
  output has the law of the reward.
* A planner that draws an action and then calls once or twice satisfies `callsLe` with `2` and not
  with `1`: the count is for the worst branch, whatever the law of the draw.
* The expectation under a fair coin on `{0, 1}` of the identity is `1/2`.
* With one action, `F s q = q 0` and the weight `1` satisfy the hypotheses of
  `exists_planner_meanSq_le` with `L = 1` and `M = 0`, so the theorem gives planners for the
  discounted values of Markov chains with rewards in `[0, 1]`, with outputs bounded by
  `1 / (1 - γ)`.
* With two actions, `Real.logSumExp 0 = Real.log 2`; for `K = 2` the constant `M = λ log K` used for
  `exists_planner_softmax` is `λ` times this number.
-/

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.SmoothPlanning

/-! ### Planners as trees -/

-- A fair coin on `{0, 1}`.
private noncomputable def coin : PMF (Fin 2) :=
  PMF.ofFintype (fun _ ↦ 2⁻¹) (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

-- One call at `(s, a)`, returning the reward.
private noncomputable def rewardOnce {S : Type} {K : ℕ} (s : S) (a : Fin K) :
    FreeM (Query S K) ℝ :=
  FreeM.lift (Query.call s a) >>= fun r ↦ pure r.1

example {S : Type} {K : ℕ} (s : S) (a : Fin K) : callsLe (rewardOnce s a) 1 :=
  callsLe_call_bind fun _ ↦ trivial

example {S : Type} {K : ℕ} (o : S → Fin K → PMF (ℝ × S)) (s : S) (a : Fin K) :
    run o (rewardOnce s a) = (o s a).map Prod.fst := by
  simp only [rewardOnce, run_bind, run_call, run_pure]
  rfl

-- Draw an action with the fair coin; after action `0` call once, after action `1` call twice.
private noncomputable def branching {S : Type} (s : S) : FreeM (Query S 2) ℝ :=
  FreeM.lift (Query.draw (S := S) (coin)) >>= fun a ↦
    if a = 0 then rewardOnce s 0 else
      rewardOnce s 0 >>= fun x ↦ rewardOnce s 1 >>= fun y ↦ pure (x + y)

example {S : Type} (s : S) : callsLe (branching s) 2 := by
  refine callsLe_draw_bind fun a ↦ ?_
  split_ifs
  · exact callsLe_mono (n := 1) (callsLe_call_bind fun _ ↦ trivial) (by norm_num)
  · exact callsLe_bind (n := 1) (m := 1) (callsLe_call_bind fun _ ↦ trivial)
      fun _ ↦ callsLe_bind (n := 1) (m := 0) (callsLe_call_bind fun _ ↦ trivial) fun _ ↦ trivial

example {S : Type} (s : S) : ¬ callsLe (branching s) 1 := by
  intro h
  have h1 : callsLe (rewardOnce s 0 >>= fun x ↦ rewardOnce s 1 >>= fun y ↦
      (pure (x + y) : FreeM (Query S 2) ℝ)) 1 := by
    simpa using h 1
  have h2 := h1.2 (0, s)
  simp only [Nat.sub_self] at h2
  exact absurd h2.1 (by norm_num)

/-! ### Expectations -/

example : expect coin (fun a ↦ (a : ℝ)) = 1 / 2 := by
  simp [expect, coin, tsum_fintype, Fin.sum_univ_two]

/-! ### Markov chains -/

-- With one action the hypotheses on `F` hold for `F s q = q 0` and the weight `1`.
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (C : ℝ) (k : ℕ), ∀ (S : Type), ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (n : ℕ) (P : S → FreeM (Query S 1) ℝ),
        (n : ℝ) ≤ C * (1 + Real.log (1 / ε)) ^ k / ε ^ 4 ∧
        (∀ s, callsLe (P s) n) ∧
        (∀ o s, ∀ x ∈ (run o (P s)).support, |x| ≤ 1 / (1 - γ)) ∧
        ∀ o : S → Fin 1 → PMF (ℝ × S), (∀ s a, ∀ r ∈ (o s a).support, 0 ≤ r.1 ∧ r.1 ≤ 1) →
        ∀ V : S → ℝ, (∃ C', ∀ s, |V s| ≤ C') →
          (∀ s, V s = expect (o s 0) fun r ↦ r.1 + γ * V r.2) →
          ∀ s, expect (run o (P s)) (fun x ↦ (x - V s) ^ 2) ≤ ε ^ 2 := by
  obtain ⟨C, k, hC⟩ := exists_planner_meanSq_le 1 (L := 1) (M := 0) hγ0 hγ1 one_pos le_rfl
  refine ⟨C, k, fun S ε hε hε1 ↦ ?_⟩
  have hFQ : ∀ (_ : S) (q q' : Fin 1 → ℝ),
      |q' 0 - q 0 - ∑ a, (fun _ ↦ (1 : ℝ)) a * (q' a - q a)| ≤ 1 / 2 * ‖q' - q‖ ^ 2 :=
    fun _ q q' ↦ by
      simp only [Fin.sum_univ_one, one_mul, sub_self, abs_zero]
      positivity
  obtain ⟨n, P, hn, hc, hbd, hP⟩ := hC S (fun _ q ↦ q 0) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ zero_le_one)
    (fun _ _ ↦ by simp) hFQ (fun _ ↦ by simp) ε hε hε1
  refine ⟨n, P, hn, hc, fun o s x hx ↦ ?_, fun o hρ V hVb hV ↦ hP o hρ V hVb hV⟩
  simpa using hbd o s x hx

/-! ### Soft values -/

example : Real.logSumExp (0 : Fin 2 → ℝ) = Real.log 2 := by
  simp [Real.logSumExp]

end Cslib.Algorithms.Lean.MarkovDecision.SmoothPlanning
