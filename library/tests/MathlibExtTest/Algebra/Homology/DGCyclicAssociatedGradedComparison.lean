/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicAssociatedGradedComparison

/-!
# Tests for the cyclic associated-graded comparison

Both tests take a DG algebra over a commutative ring and its mixed Hochschild, polynomial cyclic
and Hodge filtration models as inputs. The first checks that the right cone block at filtration
level zero reads the constant coefficient. The second uses the comparison to obtain the
first-page isomorphism without choosing a map on Hochschild homology.
-/

noncomputable section

open CategoryTheory
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeModels
open WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted

universe u

variable {k : Type u} [CommRing k] {A : DGAlgebra k} {M : HochschildMixedModel A}
  {C : PolynomialCyclicModel M} (H : HodgeFiltrationModel C)

example (r : ℤ) (x : (H.filtered.filtration.obj (Opposite.op 0)).X r) :
    (dg_cyclic_associated_graded_comparison k A M C H 0).map.f r
      ((CochainComplex.mappingCone.inr (consecutiveInclusion H 0)).f r x) =
        ((H.stepIso 0 r).hom x).val 0 := calc
  _ = coefficientProjection H 0 r x := ConcreteCategory.congr_hom
    ((dg_cyclic_associated_graded_comparison k A M C H 0).right_eq r) x
  _ = _ := congrArg (fun y : CyclicValues M r => y 0)
    (ConcreteCategory.congr_hom (H.inclusion_eq 0 r) x)

example (j : ℕ) (q : ℤ) :
    ((hodgeSpectralSequence H).page 1).X (-(j : ℤ), q) ≅
      hochschildHomology M.total (-(j : ℤ) - q) :=
  hodgeFirstPageIso H j (dg_cyclic_associated_graded_comparison k A M C H j) q
