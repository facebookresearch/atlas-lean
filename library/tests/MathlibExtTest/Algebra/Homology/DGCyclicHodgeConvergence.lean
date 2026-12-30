/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

/-!
# Convergence for the given polynomial filtration in arbitrary bidegrees
-/

namespace WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted

open CategoryTheory
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels

universe u

example
    (k : Type u) [Field k] [CharZero k] (A : DGAlgebra k)
    (hdegree : IsNonnegativelyGraded A) (hproper : IsProperAlgebra A)
    (D : EnvelopingModuleModel (diagonal (algebraCategory A)))
    (hsmooth : IsHomologicallySmooth (algebraCategory A) D)
    (M : HochschildMixedModel A) (C : PolynomialCyclicModel M) (H : HodgeFiltrationModel C) :
  ∀ p q : ℤ, ∃ r : ℤ, 1 ≤ r ∧ ∀ (r' : ℤ) (hr' : 1 ≤ r'), r ≤ r' →
    Nonempty (((hodgeSpectralSequence H).page r' hr').X (p,q) ≅
      gradedCyclicHomology H (-p) (-(p + q))) :=
  smooth_proper_nonnegative_dg_cyclic_hodge_convergence
    k A hdegree hproper D hsmooth M C H

end WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted
