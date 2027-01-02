/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SmoothSimplexFacePullback

/-! Boundary cases of the tail-coordinate face formulas. -/

open MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels

example (x : SimplexCoordinates 0) : parameterFace 0 x 0 = 1 := by
  change upperParameter 0 x 0 = 1
  simp [upperParameter, insertParameter]

example (x : SimplexCoordinates 0) : parameterFace (Fin.succ 0) x 0 = 0 := by
  change insertParameter 0 x 0 0 = 0
  simp [insertParameter]

example (y : SimplexCoordinates 1) :
    upperParameter 1 (dropParameter 1 (parameterFace 0 y)) = parameterFace 0 y :=
  upperParameter_dropParameter 1 (sum_upperParameter 0 y)

example : UniqueDiffWithinAt ℝ (standardParameterDomain 2) 0 :=
  uniqueDiffOn_standardParameterDomain 2 0 (by simp [standardParameterDomain])

open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open scoped Simplicial

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [SmoothSingularSource (n := n) (M := M)]

example (σ : (smoothSingularSet (n := n) (M := M)) _⦋2⦌)
    (α : GlobalForms ℝ (Coordinates n) M 1)
    (s : SmoothSimplexModel (n := n) 2 σ.val)
    (t : SmoothSimplexModel (n := n) 1
      (((smoothSingularSet (n := n) (M := M)).δ 0) σ).val) :
    t.parameterForm α 0 =
      (s.parameterForm α (parameterFace 0 0)).compContinuousLinearMap (faceLinear 0) :=
  SmoothSimplexModel.parameterForm_face (σ := σ) 0 s t α (by simp [standardParameterDomain])
