/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.RobinEigenvalue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for Robin eigenvalues on a centered interval

* With `α = β = 0` (Neumann conditions), `0` is an eigenvalue on `[-1, 1]`, with the constant
  eigenfunction `1`.
* With `α = β = 0`, `1` is an eigenvalue on `[-π / 2, π / 2]`, with the eigenfunction `sin`, which
  is odd.
-/

open Set MathlibExt.Analysis.ODE
open scoped Real

example : IsRobinEigenvalue 1 0 0 0 :=
  ⟨fun _ => 1, contDiffOn_const, ⟨0, by norm_num, one_ne_zero⟩, fun x _ => by simp,
    by simp, by simp⟩

example : IsRobinEigenvalue (π / 2) 0 0 1 := by
  have hπ : -(π / 2) < π / 2 := by linarith [Real.pi_pos]
  have hd : ∀ x ∈ Icc (-(π / 2)) (π / 2),
      derivWithin Real.sin (Icc (-(π / 2)) (π / 2)) x = Real.cos x := fun x hx => by
    rw [Real.differentiableAt_sin.derivWithin (uniqueDiffOn_Icc hπ x hx), Real.deriv_sin]
  refine ⟨Real.sin, Real.contDiff_sin.contDiffOn, ⟨π / 2, ⟨hπ.le, le_rfl⟩, by simp⟩,
    fun x _ => by simp [Real.deriv_sin], ?_, ?_⟩
  · rw [hd _ ⟨le_rfl, hπ.le⟩]
    simp
  · rw [hd _ ⟨hπ.le, le_rfl⟩]
    simp

example : Function.Odd Real.sin := fun x => Real.sin_neg x
