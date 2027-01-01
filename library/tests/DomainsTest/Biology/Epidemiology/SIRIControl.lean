/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SIRIControl

/-! A singleton protection box and a disease-free boundary state for SIRI candidacy. -/

open Domains.Biology.Epidemiology.SIRIControl

-- The costates of susceptibility and recovery agree and are affine, not constant.
example : IsCandidate 1 1 2 1 1 1 1 1 (1 / 2) (fun _ => 1) (fun _ => 0)
    (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1)
    (fun t => t - 1) (fun t => t - 1) where
  horizon := zero_lt_one
  rates := by norm_num
  limits := by norm_num
  measurable := ⟨aemeasurable_const, aemeasurable_const⟩
  box := .of_forall fun _ _ => by norm_num
  simplex := by intros; norm_num
  stateAC := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      exact (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  state := .of_forall fun t _ => by
    simp only [mul_zero, zero_mul, sub_self, add_zero]
    exact ⟨hasDerivAt_const t _, hasDerivAt_const t _, hasDerivAt_const t _, hasDerivAt_const t _⟩
  costateAC := by
    have ha : AbsolutelyContinuousOnInterval (fun t : ℝ => t - 1) 0 1 :=
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.fun_sub
        (LipschitzWith.const 1).lipschitzOnWith.absolutelyContinuousOnInterval
    exact ⟨(LipschitzWith.const 1).lipschitzOnWith.absolutelyContinuousOnInterval, ha, ha⟩
  terminal := by norm_num
  adjoint := .of_forall fun t _ => by
    have hd := (hasDerivAt_id' t).sub_const (1 : ℝ)
    simp only [mul_zero, zero_mul, one_mul, sub_self, add_zero, sub_zero, add_sub_cancel_right]
    exact ⟨hasDerivAt_const t _, hd, hd⟩
  minimizes := .of_forall fun t _ => by
    dsimp only
    intro u hu w hw
    rw [Set.Icc_self, Set.mem_singleton_iff] at hu
    subst u
    simpa using hw.1
