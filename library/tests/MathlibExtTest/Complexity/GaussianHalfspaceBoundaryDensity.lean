/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianHalfspaceBoundaryDensity
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open ProbabilityTheory MeasureTheory Real in
example (u : EuclideanSpace ℝ (Fin 2)) (h : ‖u‖ = 1) := gaussian_halfspace_boundary_density u h 0
