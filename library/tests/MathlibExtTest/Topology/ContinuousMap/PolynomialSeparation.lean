/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ContinuousMap.PolynomialSeparation
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for the separation and nonvanishing of polynomials

On the unit interval of `ℝ` and on the whole of `ℂ`, some polynomial tells apart any two distinct
points, and some polynomial is nonzero at each point.
-/

namespace MathlibExtTest.Topology.ContinuousMap.PolynomialSeparation

open MetaMathlibExt

example : Set.SeparatesPoints
    (Set.range fun (p : Polynomial ℝ) (x : Set.Icc (0 : ℝ) 1) => p.eval (x : ℝ)) :=
  (polynomial_separatesPoints_and_no_common_zero (Set.Icc (0 : ℝ) 1)).1

example (z : (Set.univ : Set ℂ)) : ∃ p : Polynomial ℂ, p.eval (z : ℂ) ≠ 0 :=
  (polynomial_separatesPoints_and_no_common_zero (Set.univ : Set ℂ)).2 z

end MathlibExtTest.Topology.ContinuousMap.PolynomialSeparation
