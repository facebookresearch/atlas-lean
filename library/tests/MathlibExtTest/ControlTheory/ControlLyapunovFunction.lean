/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.ControlLyapunovFunction
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Tests for control Lyapunov functions

On the line `EuclideanSpace ℝ (Fin 1)` with `V(x) = ‖x‖²`:
* for `x' = -x` (no control term), `V` is a control Lyapunov function with the small control
  property, and an exponentially stabilizing one with constants `1, 1, 2`;
* for `x' = 0` with no control term, `V` is not a control Lyapunov function;
* for `x' = u`, `V` is a control Lyapunov function, and the infimum of the decrease condition is
  negative at every nonzero state.
-/

open Filter ControlTheory
open scoped ContDiff

namespace MathlibExtTest.ControlTheory.ControlLyapunovFunction

local notation "X" => EuclideanSpace ℝ (Fin 1)

-- The definitions' first predicate is `IsControlLyapunovFunction`.
example : (WantedExt.Physics.controlLyapunovFunction_definitions 1 1).1.1 =
    IsControlLyapunovFunction := rfl

-- `‖x‖²` is smooth, nonnegative, positive definite and tends to infinity with `‖x‖`.
private theorem normSq_positiveProper :
    ContDiff ℝ ∞ (fun x : X => ‖x‖ ^ 2) ∧ (∀ x : X, 0 ≤ ‖x‖ ^ 2) ∧ ‖(0 : X)‖ ^ 2 = 0 ∧
      (∀ x : X, x ≠ 0 → 0 < ‖x‖ ^ 2) ∧
      Tendsto (fun x : X => ‖x‖ ^ 2) (comap (fun x : X => ‖x‖) atTop) atTop :=
  ⟨contDiff_norm_sq ℝ, fun _ => sq_nonneg _, by simp, fun _ hx => pow_pos (norm_pos_iff.mpr hx) 2,
    (tendsto_pow_atTop two_ne_zero).comp tendsto_comap⟩

-- The derivative of `‖x‖²` at `x` in the direction `y`.
private theorem fderiv_normSq_apply (x y : X) :
    fderiv ℝ (fun x : X => ‖x‖ ^ 2) x y = 2 * inner ℝ x y := by
  rw [fderiv_norm_sq_apply]
  simp

-- For `x' = -x` with no control term, `‖x‖²` is a control Lyapunov function.
private theorem clf_neg :
    IsControlLyapunovFunction (fun x : X => -x) (fun _ => (0 : X →L[ℝ] X))
      (fun x => ‖x‖ ^ 2) := by
  refine ⟨⟨contDiff_neg, contDiff_const, neg_zero⟩, normSq_positiveProper, fun x hx _ => ?_⟩
  rw [fderiv_normSq_apply, inner_neg_right, real_inner_self_eq_norm_sq]
  nlinarith [pow_pos (norm_pos_iff.mpr hx) 2]

-- It has the small control property: the control `u = 0` works at every nonzero state.
example :
    HasSmallControlProperty (fun x : X => -x) (fun _ => (0 : X →L[ℝ] X)) (fun x => ‖x‖ ^ 2) := by
  refine ⟨clf_neg, fun ε hε => ⟨1, one_pos, fun x hx _ => ⟨0, by simpa using hε, ?_⟩⟩⟩
  rw [ContinuousLinearMap.map_zero, add_zero, fderiv_normSq_apply, inner_neg_right,
    real_inner_self_eq_norm_sq]
  nlinarith [pow_pos hx 2]

-- It is an exponentially stabilizing control Lyapunov function on the whole line, with
-- constants `1, 1, 2`.
example :
    IsExpStabilizingCLF Set.univ (fun x : X => -x) (fun _ => (0 : X →L[ℝ] X)) 1 1 2
      (fun x => ‖x‖ ^ 2) := by
  refine ⟨isOpen_univ, Set.mem_univ _, contDiff_neg.contDiffOn, contDiff_const.contDiffOn,
    neg_zero, (contDiff_norm_sq ℝ).contDiffOn, fun x _ => sq_nonneg _, one_pos, one_pos, two_pos,
    fun x _ => ⟨by simp, by simp, ?_⟩⟩
  simp only [ContinuousLinearMap.comp_zero, zero_apply, add_zero, iInf_const,
    fderiv_normSq_apply, inner_neg_right, real_inner_self_eq_norm_sq]
  exact_mod_cast (show 2 * -‖x‖ ^ 2 ≤ -2 * ‖x‖ ^ 2 by linarith)

-- For `x' = 0` with no control term, `‖x‖²` is not a control Lyapunov function.
example :
    ¬ IsControlLyapunovFunction (fun _ : X => 0) (fun _ => (0 : X →L[ℝ] X))
      (fun x => ‖x‖ ^ 2) := by
  intro h
  have hx : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ≠ 0 := by
    intro h0
    simpa using congrArg (fun v : X => v 0) h0
  simpa using h.2.2 _ hx (by simp)

-- For `x' = u`, `‖x‖²` is a control Lyapunov function: `L_g V(x) ≠ 0` at every `x ≠ 0`.
private theorem clf_id :
    IsControlLyapunovFunction (fun _ : X => 0) (fun _ => ContinuousLinearMap.id ℝ X)
      (fun x => ‖x‖ ^ 2) := by
  refine ⟨⟨contDiff_const, contDiff_const, rfl⟩, normSq_positiveProper, fun x hx h => ?_⟩
  have := congrArg (fun L : X →L[ℝ] ℝ => L x) h
  simp only [ContinuousLinearMap.comp_id, zero_apply,
    fderiv_normSq_apply, real_inner_self_eq_norm_sq] at this
  nlinarith [pow_pos (norm_pos_iff.mpr hx) 2]

-- So the infimum of the decrease condition is negative at every nonzero state.
example (x : X) (hx : x ≠ 0) :
    (⨅ u : X, ((fderiv ℝ (fun y : X => ‖y‖ ^ 2) x 0 +
      (fderiv ℝ (fun y : X => ‖y‖ ^ 2) x).comp (ContinuousLinearMap.id ℝ X) u : ℝ) : EReal)) < 0 :=
  ((isControlLyapunovFunction_iff_iInf _ _ _).mp clf_id).2.2 x hx

end MathlibExtTest.ControlTheory.ControlLyapunovFunction
