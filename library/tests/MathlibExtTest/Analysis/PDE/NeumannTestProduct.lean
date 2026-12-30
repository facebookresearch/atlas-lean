/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannTestProduct

/-!
# Product tests in one space dimension

Pair both derivatives with a cylinder field when the time factor is zero.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

example {U : Set (E 1)} (u : SpaceTimeL2 U 1) {φ : E 1 → ℝ} (hφ : IsTestFunctionOn U φ)
    (ha : TimeTest (Ioi 0) 0) :
    ⟪u, jointD U 1 (product_test hφ ha) (0, 1)⟫ = 0 ∧
      ⟪u, jointD U 1 (product_test hφ ha) (EuclideanSpace.single 0 1, 0)⟫ = 0 := by
  rw [(product_time u hφ ha).2, (product_partial u hφ ha 0).2]
  simp
