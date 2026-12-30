/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.ParameterSimplexBoundaryIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Endpoint and slanted-edge tests for the parameter integral. -/

open MeasureTheory MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels

example (g : SimplexCoordinates 1 → ℝ) (hg : ContDiff ℝ 1 g) :
    (∫ x in standardParameterDomain 1, fderiv ℝ g x (EuclideanSpace.single 0 1)) =
      g (parameterFace (p := 0) 0 0) - g (parameterFace (p := 0) 1 0) := by
  rw [integral_parameter_partial (p := 0) 0 g (fun _ _ => hg.contDiffAt)]
  have h : standardParameterDomain 0 = Set.univ := by
    ext
    simp [standardParameterDomain]
  rw [h, volume_euclideanSpace_eq_dirac (Fin 0)]
  simp

example (g : SimplexCoordinates 2 → ℝ) :
    (∫ y in standardParameterDomain 1, g (upperParameter 1 y)) =
      ∫ y in standardParameterDomain 1, g (upperParameter 0 y) :=
  integral_upperParameter 1 g

example (y : SimplexCoordinates 1) (hy : y 0 = 1) (t : ℝ) :
    insertParameter 1 y t ∈ standardParameterDomain 2 ↔ t = 0 := by
  rw [insertParameter_mem]
  simp [standardParameterDomain, Fin.forall_fin_one, hy]
