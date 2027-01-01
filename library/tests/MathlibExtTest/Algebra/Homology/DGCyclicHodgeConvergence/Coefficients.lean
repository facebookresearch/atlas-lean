/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Coefficients

/-!
# The negative step and the first positive coefficient
-/

open CategoryTheory.Limits
open MathlibExt.Algebra.Homology
open DGCyclicMixedModels DGCyclicHodgeModels DGCyclicHodgeConvergence

universe u

variable {k : Type u} [CommRing k] {A : DGAlgebra k} (M : HochschildMixedModel A)

example (x : CyclicSummand M 0 1) (h : includeCoefficient M 0 1 x ∈ hodgeSubmodule M 0 0) :
    x = 0 :=
  upper_zero M (n := 0) x h

example (C : PolynomialCyclicModel M) (H : HodgeFiltrationModel C) :
    IsZero ((step H 1).X 0) :=
  step_vanish H (by decide : (0 : ℤ) < 1) 0
