/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PassiveAggressive

/-! Tests for `CSLibExt.MachineLearning.PassiveAggressive`. -/

set_option autoImplicit false

namespace CSLibExtTest.MachineLearning.PassiveAggressive

open Finset
open scoped RealInnerProductSpace
open Cslib.MachineLearning.Perceptron (sign sign_mul_sign)
open Cslib.MachineLearning.PassiveAggressive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- The step is aggressive: after one step on `(x, y)` with `x ≠ 0`, the loss on `(x, y)` is `0`
-- whenever it was positive.
example (w x : E) (y : Bool) (hx : x ≠ 0) (hpos : 0 < hinge w x y) :
    hinge (step w x y) x y = 0 := by
  have hn : 0 < ‖x‖ ^ 2 := by positivity
  have hℓ : hinge w x y = 1 - sign y * ⟪w, x⟫ := by
    unfold hinge at hpos ⊢
    rcases le_total (1 - sign y * ⟪w, x⟫) 0 with h | h
    · rw [max_eq_left h] at hpos
      exact absurd hpos (lt_irrefl 0)
    · exact max_eq_right h
  have hs : (sign y : ℝ) * sign y = 1 := sign_mul_sign y
  have hin : ⟪step w x y, x⟫ = ⟪w, x⟫ + hinge w x y / ‖x‖ ^ 2 * sign y * ‖x‖ ^ 2 := by
    rw [step, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have : sign y * ⟪step w x y, x⟫ = 1 := by
    rw [hin, mul_add, hℓ]
    field_simp
    linear_combination (1 - sign y * ⟪w, x⟫) * hs
  simp [hinge, this]

-- The step is passive: with zero loss the weights do not move.
example (w x : E) (y : Bool) (h0 : hinge w x y = 0) : step w x y = w := by
  simp [step, h0]

-- A zero input leaves the weights unchanged, by the division-by-zero convention.
example (w : E) (y : Bool) : step w 0 y = w := by
  simp [step]

-- On the real line, the constant example `(1, true)` is separated by `u = 1` with zero loss, so
-- at most `1 ^ 2 * 1 ^ 2 = 1` round of any horizon is a mistake.
example (T : ℕ) :
    (((range T).filter fun t =>
        sign ((fun _ => true) t) *
          ⟪weights (fun _ => (1 : ℝ)) (fun _ => true) t, (1 : ℝ)⟫ ≤ 0).card : ℝ) ≤ 1 := by
  have hu : hinge (1 : ℝ) 1 true = 0 := by
    simp [hinge, sign]
  have h := ((sum_loss_le (fun _ => (1 : ℝ)) (fun _ => true) (1 : ℝ) T).2 1
    fun t _ => ⟨hu, by simp⟩).2
  simpa using h

-- On unit inputs the square-root loss bound holds for every comparison vector.
example (x : ℕ → E) (y : ℕ → Bool) (T : ℕ) (hx : ∀ t < T, ‖x t‖ = 1) (u : E) :
    √(∑ t ∈ range T, hinge (weights x y t) (x t) (y t) ^ 2) ≤
      ‖u‖ + 2 * √(∑ t ∈ range T, hinge u (x t) (y t) ^ 2) :=
  sqrt_sum_loss_sq_le x y u T hx

end CSLibExtTest.MachineLearning.PassiveAggressive
