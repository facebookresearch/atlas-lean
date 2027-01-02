/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Analysis.InnerProductSpace.RankOneAbsoluteValue

/-! # The absolute values of a rank-one operator on `ℂ²` whose square is zero -/

open InnerProductSpace

noncomputable section

private abbrev Plane := EuclideanSpace ℂ (Fin 2)
private def e (i : Fin 2) : Plane := EuclideanSpace.single i 1

-- The two defining vectors are neither unit vectors nor on the same line.
private def T : Plane →L[ℂ] Plane :=
  (5 * Complex.I) • rankOne ℂ ((2 : ℂ) • e 1) ((3 : ℂ) • e 0)

example : T (e 0) = (30 * Complex.I) • e 1 ∧ T (e 1) = 0 := by
  constructor <;> simp [T, e, smul_smul, EuclideanSpace.inner_single_left, map_ofNat]
  ring_nf

-- The absolute value of `T` lives on the line of `e 0`, not on the range of `T`.
example : CFC.abs T (e 0) = (30 : ℝ) • e 0 ∧ CFC.abs T (e 1) = 0 := by
  rw [T, (abs_smul_rankOne_and_adjoint _ _ _).1]
  constructor <;> norm_num [e, Submodule.starProjection_singleton, norm_smul, inner_smul_left,
    smul_smul, EuclideanSpace.inner_single_left, map_ofNat]

-- That of the adjoint has the same scalar and lives on the line of `e 1`.
example : CFC.abs T.adjoint (e 0) = 0 ∧ CFC.abs T.adjoint (e 1) = (30 : ℝ) • e 1 := by
  rw [T, (abs_smul_rankOne_and_adjoint _ _ _).2.1]
  constructor <;> norm_num [e, Submodule.starProjection_singleton, norm_smul, inner_smul_left,
    smul_smul, EuclideanSpace.inner_single_left, map_ofNat]

-- A zero vector in either place gives zero.
example (α : ℂ) (v : Plane) :
    CFC.abs (α • rankOne ℂ v (0 : Plane)) = 0 ∧
      CFC.abs (α • rankOne ℂ (0 : Plane) v).adjoint = 0 :=
  ⟨((abs_smul_rankOne_and_adjoint α 0 v).2.2 (.inl rfl)).1,
    ((abs_smul_rankOne_and_adjoint α v 0).2.2 (.inr rfl)).2⟩
