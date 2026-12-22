/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Moments.AffineJumpBalance
import Mathlib.Tactic.Linarith

/-! # A one-coordinate check of affine jump balance -/

open MeasureTheory ProbabilityTheory Matrix

/-- A jump of size `-1` with rate `X` contributes its mean, not its negative, to the noise. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : MemLp X 2 P)
    (h : ∫ w, X w * (((X w - ∫ z, X z ∂P) + -1) * ((X w - ∫ z, X z ∂P) + -1) -
      (X w - ∫ z, X z ∂P) * (X w - ∫ z, X z ∂P)) ∂P = 0) :
    2 * covariance X X P = ∫ w, X w ∂P := by
  have e := covariance_balance_of_affine_jumps (fun _ : Unit => X) (fun _ : Unit => X)
    (Matrix.of fun _ _ => -1) (Matrix.of fun _ _ => 1) (fun _ => 0)
    (fun _ => hX) (fun _ => hX) (by intros; simp) (by intros; simpa using h)
  have e' := congrFun (congrFun e ()) ()
  simp [Matrix.mul_apply, Matrix.diagonal] at e'
  linarith
