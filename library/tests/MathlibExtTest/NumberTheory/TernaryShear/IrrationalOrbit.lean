/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryShear.IrrationalOrbit

/-! # No positive gap after a change of basis -/

open MathlibExt.NumberTheory.TernaryShear

example {α ε : ℝ} (ha : Irrational α) (hp : 0 < α) (he : 0 < ε) (γ : Change) :
    ¬ Gap ε (pull (diagonalForm α) (basis γ)) := by
  intro h
  have h0 := h.change γ⁻¹
  rw [← pull_mul, basis_mul_inv, pull_one] at h0
  have hf : form (start (Real.sqrt α)) = diagonalForm α := by
    rw [form_start, Real.sq_sqrt hp.le]
  have hd := Real.sqrt_pos_of_pos hp
  exact form_ne_diagonal hd he ha hp
    ⟨by rw [det_start, abs_of_pos hd], by rwa [hf]⟩ hf
