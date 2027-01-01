/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.FreeContraction

/-!
# Vanishing on free coefficients and bounds on the given mixed model
-/

open CategoryTheory
open CategoryTheory.Limits MathlibExt.Algebra.Homology.DGCyclicHodgeModels
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.Algebra.Homology
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
open MathlibExt.CategoryTheory.DGBarDiagonalModels

universe u

variable {k : Type u} [Field k] (A : DGAlgebra k)

example (h : IsZero (A.X.homology 1)) :
    IsZero ((bar A (regular A)).total.homology 1) :=
  vanish_free A h

example (hp : IsProperAlgebra A) (D : EnvelopingModuleModel (diagonal (algebraCategory A)))
    (hs : IsHomologicallySmooth (algebraCategory A) D) (M : HochschildMixedModel A) :
    ∃ b : ℤ, ∀ i : ℤ, b < i → IsZero (M.total.complex.homology i) :=
  bounded_hochschild A hp D hs M.total
