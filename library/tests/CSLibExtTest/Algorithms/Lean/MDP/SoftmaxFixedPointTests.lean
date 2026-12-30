/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.SoftmaxFixedPoint
import Mathlib.Tactic.NormNum

/-!
# Tests for policies that are the soft-max of their own action values

* One action: `w = 0`, the soft-max average is the entry itself, and every policy that is the
  soft-max of its own action values is optimal.
* Two actions: with `w e^w = 1 / e`, the vector `(0, -α (1 + w))` has gap exactly `α w`, and every
  vector has gap at most `α w`.
-/

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.SoftmaxFixedPoint

open Simplex

/-! ### One action -/

-- With one action, `w = 0` solves the equation, so the gap is `0`.
example {α : ℝ} (hα : 0 < α) (x : Fin 1 → ℝ) :
    univ.sup' univ_nonempty x - ∑ i, Real.softmax (fun j ↦ x j / α) i * x i = 0 := by
  have h := ((softmax_average_gap (Fin 1)).2 α 0 hα (by simp)).2.2.1 x
  simp only [mul_zero] at h
  linarith [h.1, h.2]

-- With one action, a policy that is the soft-max of its own action values is optimal.
example {S : Type*} [Fintype S] [DecidableEq S] {M : MDP S (Fin 1) ℝ} (hM : M.Stochastic)
    {γ α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hα : 0 < α) (π : StochasticPolicy S (Fin 1))
    (hπ : IsSoftmaxFixedPoint hM hγ0 hγ1 α π) (s : S) :
    stochValue M γ hM hγ0 hγ1 π s = optimalValue M γ hM hγ0 hγ1 s := by
  have h := ((softmaxFixedPoint_loss (w := 0) hM hγ0 hγ1 hα (by simp)).2.1 π hπ).2.2 s
  simp only [mul_zero, zero_div] at h
  linarith [h.1, h.2]

/-! ### Two actions -/

-- With two actions, `(0, -α (1 + w))` has gap exactly `α w`.
example {α w : ℝ} (hα : 0 < α) (hw : w * Real.exp w = 1 / Real.exp 1) :
    univ.sup' univ_nonempty ![0, -(α * (1 + w))] -
      ∑ i, Real.softmax (fun j ↦ ![0, -(α * (1 + w))] j / α) i * ![0, -(α * (1 + w))] i =
        α * w := by
  have hw' : w * Real.exp w = (Fintype.card (Fin 2) - 1) / Real.exp 1 := by
    rw [hw]; norm_num
  refine ((softmax_average_gap (Fin 2)).2 α w hα hw').2.2.2 _ 0 fun i hi ↦ ?_
  fin_cases i
  · exact absurd rfl hi
  · simp

-- With two actions, every vector has gap at most `α w`.
example {α w : ℝ} (hα : 0 < α) (hw : w * Real.exp w = 1 / Real.exp 1)
    (x : Fin 2 → ℝ) :
    univ.sup' univ_nonempty x - ∑ i, Real.softmax (fun j ↦ x j / α) i * x i ≤ α * w := by
  have hw' : w * Real.exp w = (Fintype.card (Fin 2) - 1) / Real.exp 1 := by
    rw [hw]; norm_num
  exact (((softmax_average_gap (Fin 2)).2 α w hα hw').2.2.1 x).2

end Cslib.Algorithms.Lean.MarkovDecision.SoftmaxFixedPoint
