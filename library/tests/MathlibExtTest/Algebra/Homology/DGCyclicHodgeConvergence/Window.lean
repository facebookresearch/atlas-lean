/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Window

/-!
# Interval maps with positive first index
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology
open DGCyclicMixedModels DGCyclicHodgeModels DGCyclicHodgeConvergence

universe u

variable {k : Type u} [Field k] {A : DGAlgebra k} (M : HochschildMixedModel A)

example (C : PolynomialCyclicModel M) (H : HodgeFiltrationModel C) (n : ℤ) :
    IsIso (rightEdge H (homOfLE (show (1 : OrderDual ℤ) ≤ 0 from
      (show (0 : ℤ) ≤ 1 by decide))) n) :=
  rightEdge_iso H _ n (show (0 : ℤ) < 1 by decide)
