/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.FiniteGeneration
import MathlibExt.Geometry.Manifold.Instances.RiemannSphere

/-!
# Tests for the finite generation of the fundamental group of a compact space
-/

namespace MathlibExtTest.AlgebraicTopology.FundamentalGroupoid.FiniteGeneration

-- The fundamental group of the circle, a compact manifold of dimension one, is finitely generated.
example (x : Circle) : Group.FG (FundamentalGroup Circle x) :=
  FundamentalGroup.fg_of_chartedSpace (EuclideanSpace ℝ (Fin 1)) x

-- So is that of the Riemann sphere, a compact surface with charts to `ℂ`.
example (x : OnePoint ℂ) : Group.FG (FundamentalGroup (OnePoint ℂ) x) :=
  FundamentalGroup.fg_of_chartedSpace ℂ x

end MathlibExtTest.AlgebraicTopology.FundamentalGroupoid.FiniteGeneration
