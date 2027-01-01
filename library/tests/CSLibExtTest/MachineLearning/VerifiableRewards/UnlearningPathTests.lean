/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.UnlearningPath
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for the path of unlearning one answer

* The start law $(1/2, 3/10, 1/5)$ for the forgotten answer and two other answers: at the
  position $u = 2$ the path has the law $(36/361, 225/361, 100/361)$.
* Two answers with logits $-t/2$ for the forgotten answer and $t/2$ for the other one, and the
  factor $c(t) = (1 + e^{-t})/2$, which has the primitive $(t - e^{-t})/2$: the curve follows
  the flow, and the probability of the forgotten answer tends to $0$.
* Three answers with constant logits and the factor $0$ satisfy every hypothesis of the ratio
  theorem.

The hypotheses of the theorems are proved for these examples: there are at least two answers, the
factors $(1 + e^{-t})/2$ and $0$ are nonnegative, the logits have the derivatives of the flow at
every $t$, the primitive $(t - e^{-t})/2$ tends to $+\infty$, and the two answers compared in the
ratio theorem differ from the forgotten one, with start probabilities $1/5 < 3/10$.
-/

open Filter Topology Real Cslib.MachineLearning.VerifiableRewards

-- The start law `(1/2, 3/10, 1/5)` on three answers, the answer `0` to be forgotten.
private noncomputable def start : Fin 3 → ℝ := ![1 / 2, 3 / 10, 1 / 5]

example : unlearningPath start 0 2 = ![36 / 361, 225 / 361, 100 / 361] := by
  have hw : ∀ y, unlearningWeight start 0 2 y = ![3 / 25, 3 / 4, 1 / 3] y := by
    intro y
    have he : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    fin_cases y <;> simp [unlearningWeight, start, he] <;> norm_num
  have hs : ∑ y, unlearningWeight start 0 2 y = 361 / 300 := by
    simp only [hw, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  funext y
  rw [unlearningPath, hs, hw]
  fin_cases y <;> norm_num

-- The softmax of two logits `-t/2` (answer `true`) and `t/2` (answer `false`).
private lemma softmax_two (t : ℝ) :
    softmax (fun y : Bool => if y then -t / 2 else t / 2) true = 1 / (1 + exp t) ∧
      softmax (fun y : Bool => if y then -t / 2 else t / 2) false = exp t / (1 + exp t) := by
  have h1 : exp (-t / 2) * exp (t / 2) = 1 := by
    rw [← exp_add, show -t / 2 + t / 2 = 0 by ring, exp_zero]
  have h2 : exp (t / 2) * exp (t / 2) = exp t := by
    rw [← exp_add, show t / 2 + t / 2 = t by ring]
  have hpos := exp_pos (-t / 2)
  have hpos' := exp_pos (t / 2)
  constructor <;> simp only [softmax, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    nlinarith
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    nlinarith

example : Tendsto (fun t => softmax (fun y : Bool => if y then -t / 2 else t / 2) true) atTop
    (𝓝 0) := by
  have hc : ∀ t : ℝ, 0 ≤ (1 + exp (-t)) / 2 := fun t => by positivity
  have hz : ∀ (t : ℝ) (y : Bool), HasDerivAt (fun τ => (fun y : Bool =>
      if y then -τ / 2 else τ / 2) y)
      (-((1 + exp (-t)) / 2) * ((if y = true then 1 else 0) -
        softmax (fun y : Bool => if y then -t / 2 else t / 2) y)) t := by
    intro t y
    obtain ⟨h1, h2⟩ := softmax_two t
    have he : exp (-t) * exp t = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have hpos := exp_pos t
    cases y
    · simp only [Bool.false_eq_true, ite_false]
      convert (hasDerivAt_id' t).div_const 2 using 1
      rw [h2]
      field_simp
      nlinarith
    · simp only [ite_true]
      convert ((hasDerivAt_id' t).neg).div_const 2 using 1
      rw [h1]
      field_simp
      nlinarith
  have hC : ∀ t : ℝ, HasDerivAt (fun τ => (τ - exp (-τ)) / 2) ((1 + exp (-t)) / 2) t := by
    intro t
    have := ((hasDerivAt_id' t).sub ((hasDerivAt_neg t).exp)).div_const 2
    convert this using 1
    ring
  have hCtop : Tendsto (fun τ : ℝ => (τ - exp (-τ)) / 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun τ : ℝ => (τ - 1) / 2) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with τ hτ
      have : exp (-τ) ≤ 1 := exp_le_one_iff.2 (by linarith)
      linarith
    · exact (tendsto_atTop_add_const_right _ (-1) tendsto_id).atTop_div_const two_pos |>.congr
        fun τ => by simp [sub_eq_add_neg]
  exact tendsto_unlearning_forgotten (f := true) ⟨false, by decide⟩ hc hz hC hCtop

example : Monotone fun t : ℝ => softmax ((fun _ : ℝ => fun y : Fin 3 => log (start y)) t) 1 /
    softmax ((fun _ : ℝ => fun y : Fin 3 => log (start y)) t) 2 := by
  have hz : ∀ (t : ℝ) (y : Fin 3), HasDerivAt (fun τ => (fun _ : ℝ => fun y : Fin 3 =>
      log (start y)) τ y) (-((fun _ : ℝ => (0 : ℝ)) t) * ((if y = 0 then 1 else 0) -
        softmax ((fun _ : ℝ => fun y : Fin 3 => log (start y)) t) y)) t :=
    fun t y => by simpa using hasDerivAt_const t (log (start y))
  have hst : ∀ y, 0 < start y := fun y => by fin_cases y <;> norm_num [start]
  have hlt : softmax ((fun _ : ℝ => fun y : Fin 3 => log (start y)) 0) 2 <
      softmax ((fun _ : ℝ => fun y : Fin 3 => log (start y)) 0) 1 := by
    simp only [softmax, exp_log (hst _)]
    rw [div_lt_div_iff_of_pos_right (Finset.sum_pos (fun y _ => hst y) Finset.univ_nonempty)]
    norm_num [start]
  exact unlearning_ratio_monotone (f := 0) (fun _ => le_rfl) hz (by decide) (by decide) hlt
