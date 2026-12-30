/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.SignStepsWithWeightDecay
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum

/-!
# Tests for sign steps with decoupled weight decay

The examples on runs use the weight decay $\lambda = 1/10$ and the step $\eta = 1/100$, so that the
box is $[-10, 10]$, and define the runs by recursion from any start $w_0$; the examples on signs and
derivatives allow any parameters, with $h > 0$ for the sign.

* The signs of real numbers, the updates of signSGD and Lion, have absolute value at most $1$.
* For $h > 0$, the derivative $h(x - c)$ of $(h/2)(x - c)^2$ has the sign of $x - c$.
* Sign descent with weight decay for the loss $(1/2)(w - 25)^2$ from $w_0 = 30$:
  $\max(|w_t| - 10, 0) \le 20 \cdot (999/1000)^t$.
* Sign descent with weight decay for the loss $(1/2)(w - 25)^2$, from every start: $w_t \to 10$.
* Sign descent with weight decay for the loss $(1/2)(w - 3)^2$, from every start: from some time on
  $w_t$ lies in $[2987/1000, 3007/1000]$, an interval of length $2\eta$; every step moves $w$ by at
  least $3/1000$; and $w_t$ does not converge.
* Gradient descent with the penalty $(\lambda/2) w^2$, from every start: $w_t \to 250/11$ for the
  loss $(1/2)(w - 25)^2$ and $w_t \to 30/11$ for the loss $(1/2)(w - 3)^2$; and
  $h(w - c) + \lambda w$ is the derivative of $(h/2)(w - c)^2 + (\lambda/2) w^2$.

The example on the sign of the derivative assumes $h > 0$; every other hypothesis is proved.
-/

namespace Cslib.MachineLearning.SignStepsWithWeightDecay

open Filter Topology Set

-- Sign descent with the weight decay `1/10` and the step `1/100` for the centre `c`, from `w₀`.
private noncomputable def signRun (c w₀ : ℝ) : ℕ → ℝ
  | 0 => w₀
  | t + 1 => (1 - 1 / 100 * (1 / 10)) * signRun c w₀ t - 1 / 100 * Real.sign (signRun c w₀ t - c)

-- Gradient descent with the penalty `(1/20) w²` and the step `1/100` on `(1/2)(w - c)²`.
private noncomputable def penaltyRun (c w₀ : ℝ) : ℕ → ℝ
  | 0 => w₀
  | t + 1 =>
    penaltyRun c w₀ t - 1 / 100 * (1 * (penaltyRun c w₀ t - c) + 1 / 10 * penaltyRun c w₀ t)

-- The sign descent run satisfies the hypotheses of the theorem on sign descent.
private lemma signRun_spec (c w₀ : ℝ) (t : ℕ) (k : Unit) :
    signRun c w₀ (t + 1) = (1 - 1 / 100 * (1 / 10)) * signRun c w₀ t -
      1 / 100 * Real.sign ((fun (_ : Unit) x => x - c) k (signRun c w₀ t)) :=
  rfl

-- The signs of real numbers have absolute value at most `1`.
example (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

-- The derivative of `(h/2)(x - c)²` has the sign of `x - c`.
example {h c : ℝ} (hh : 0 < h) (x : ℝ) :
    Real.sign (h * (x - c)) = Real.sign (x - c) ∧
      HasDerivAt (fun y => h / 2 * (y - c) ^ 2) (h * (x - c)) x := by
  constructor
  · rcases lt_trichotomy x c with hl | he | hg
    · rw [Real.sign_of_neg (by nlinarith), Real.sign_of_neg (by linarith)]
    · simp [he]
    · rw [Real.sign_of_pos (by nlinarith), Real.sign_of_pos (by linarith)]
  · have := ((HasDerivAt.sub_const c (hasDerivAt_id x)).fun_pow 2).const_mul (h / 2)
    refine this.congr_deriv ?_
    norm_num
    ring

-- From `30`, the distance to the box is at most `20 (999/1000)^t`.
example (t : ℕ) : max (|signRun 25 30 t| - 10) 0 ≤ (999 / 1000) ^ t * 20 := by
  have h := (box_attracts (η := 1 / 100) (lam := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (fun t (_ : Unit) => signRun 25 30 t) (fun t (_ : Unit) => Real.sign (signRun 25 30 t - 25))
    (fun t _ => by rcases Real.sign_apply_eq (signRun 25 30 t - 25) with h | h | h <;> rw [h] <;>
      norm_num)
    (fun t _ => rfl)).1 t ()
  have e1 : (1 : ℝ) / (1 / 10) = 10 := by norm_num
  have e2 : (1 - 1 / 100 * (1 / 10) : ℝ) = 999 / 1000 := by norm_num
  rw [e1, e2] at h
  have e3 : max (|signRun 25 30 0| - 10) 0 = 20 := by norm_num [signRun]
  rw [e3] at h
  exact h

-- For the centre `25`, sign descent with weight decay goes to `10`.
example (w₀ : ℝ) : Tendsto (signRun 25 w₀) atTop (𝓝 10) := by
  have h := (sign_descent_with_weight_decay (η := 1 / 100) (lam := 1 / 10) (by norm_num)
    (by norm_num) (by norm_num) (fun _ : Unit => 25) (fun _ x => x - 25) (fun _ _ => rfl)
    (fun t _ => signRun 25 w₀ t) (signRun_spec 25 w₀) ()).1 (by norm_num)
  convert h using 2
  norm_num

-- For the centre `3`, sign descent with weight decay ends in `[2987/1000, 3007/1000]`, moves by at
-- least `3/1000` at every step and does not converge.
example (w₀ : ℝ) :
    (∃ T, ∀ t, T ≤ t → signRun 3 w₀ t ∈ Icc (2987 / 1000) (3007 / 1000)) ∧
      (3007 / 1000 - 2987 / 1000 : ℝ) = 2 * (1 / 100) ∧
      (∀ t, 3 / 1000 ≤ |signRun 3 w₀ (t + 1) - signRun 3 w₀ t|) ∧
      ¬ ∃ L, Tendsto (signRun 3 w₀) atTop (𝓝 L) := by
  obtain ⟨-, -, h3, h4, h5⟩ := sign_descent_with_weight_decay (η := 1 / 100) (lam := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (fun _ : Unit => 3) (fun _ x => x - 3)
    (fun _ _ => rfl) (fun t _ => signRun 3 w₀ t) (signRun_spec 3 w₀) ()
  refine ⟨?_, by norm_num, fun t => ?_, h5 (by norm_num) (by norm_num)⟩
  · obtain ⟨-, T, hT⟩ := h3 (by norm_num)
    refine ⟨T, fun t ht => ?_⟩
    convert hT t ht using 2 <;> norm_num
  · convert h4 t using 1
    norm_num

-- Gradient descent with the penalty goes to `250/11` and to `30/11`.
example (w₀ : ℝ) : Tendsto (penaltyRun 25 w₀) atTop (𝓝 (250 / 11)) ∧
    Tendsto (penaltyRun 3 w₀) atTop (𝓝 (30 / 11)) := by
  constructor
  · convert penalty_comparison (η := 1 / 100) (lam := 1 / 10) (h := 1) (c := 25) (by norm_num)
      (by norm_num) (penaltyRun 25 w₀) (fun t => rfl) using 2
    norm_num
  · convert penalty_comparison (η := 1 / 100) (lam := 1 / 10) (h := 1) (c := 3) (by norm_num)
      (by norm_num) (penaltyRun 3 w₀) (fun t => rfl) using 2
    norm_num

-- The steps of the penalty run are those of gradient descent on the penalized loss.
example (h lam c x : ℝ) :
    HasDerivAt (fun y => h / 2 * (y - c) ^ 2 + lam / 2 * y ^ 2) (h * (x - c) + lam * x) x := by
  have h1 := ((HasDerivAt.sub_const c (hasDerivAt_id x)).fun_pow 2).const_mul (h / 2)
  have h2 := ((hasDerivAt_id x).fun_pow 2).const_mul (lam / 2)
  refine (h1.add h2).congr_deriv ?_
  norm_num
  ring

end Cslib.MachineLearning.SignStepsWithWeightDecay
