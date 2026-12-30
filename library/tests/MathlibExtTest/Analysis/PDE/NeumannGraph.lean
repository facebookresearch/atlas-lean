/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannGraph

/-!
# Neumann resolvent tests

Check the unit step energy identity with a smooth right side and recovery of
the integral weak derivative formula from the Hilbert space formulation.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

variable (U : Set (E 3))

example {φ : E 3 → ℝ} (hφ : IsTestFunctionOn univ φ) :
    ∃ (u : ScalarL2 U) (g : Grad U), HasGradient u g ∧
      ‖u‖ ^ 2 + ‖g‖ ^ 2 = ∫ x in U, φ x * u x := by
  obtain ⟨u, g, hu, h⟩ := exists_resolvent U one_pos (test U hφ)
  refine ⟨u, g, hu, ?_⟩
  simpa only [real_inner_self_eq_norm_sq, one_mul, pairing (test_ae U hφ)
    (b := u) Filter.EventuallyEq.rfl] using h u g hu

example {φ : E 3 → ℝ} (hφ : IsTestFunctionOn univ φ) (i : Fin 3) :
    IsWeakPartialDerivOn U i φ
      (MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem.partialDeriv i φ) :=
  (hasGradient_iff (test_ae U hφ) (testGrad_ae U hφ)).mp (hasGradient_test U hφ) i
