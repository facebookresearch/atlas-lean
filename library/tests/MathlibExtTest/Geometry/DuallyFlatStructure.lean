/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.DuallyFlatStructure
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! # Tests for the coordinate formulation of dual flatness -/

open MathlibExt.Geometry.DuallyFlatStructureAMR59Problem0003Wanted

namespace DuallyFlatStructureTests

-- In contrast to the counterexample, the Euclidean metric works with the zero tensor.
theorem euclidean_flat {n : ℕ} (s : ℝ) (x : Fin n → ℝ) (l k i j : Fin n) :
    curvature (shiftedConnection s (fun _ => 1) (fun _ _ _ _ => 0)) x l k i j = 0 := by
  simp [curvature, shiftedConnection, christoffel, partialDeriv]

-- Both shift signs give the same quadratic curvature for a constant tensor.
theorem constant_tensor_curvature {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (l k i j : Fin n) :
    curvature (shiftedConnection (-1) (fun _ => 1) (fun _ => T)) x l k i j =
      curvature (shiftedConnection 1 (fun _ => 1) (fun _ => T)) x l k i j := by
  simp [curvature, shiftedConnection, christoffel, partialDeriv, neg_div]

end DuallyFlatStructureTests
