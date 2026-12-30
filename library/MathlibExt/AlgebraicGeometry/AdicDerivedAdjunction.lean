/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.AdjunctionPlus
public import MathlibExt.AlgebraicGeometry.AdicDerivedContracts

/-!
# The derived adjunction on the pro-étale site

For a scheme morphism `f : Y ⟶ X` and a commutative ring `R`, inverse image is exact on
pro-étale sheaves of `R`-modules. Its derived comparison is therefore invertible on every
bounded-below complex of these sheaves. The derived adjunction needs no exactness assumption
on direct image. Its unit is the degreewise adjunction unit followed by both derived comparisons.

## References

* [The Stacks Project Authors, *The Stacks Project*
  (Tag 07A6)][stacks-project] (not read; unverified).
* [B. Bhatt and P. Scholze, *The pro-étale topology for schemes*
  (§5)][proetale2015] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.AdicDerivedComparisonsWanted

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry AdicDerivedContracts ProEtaleCohomologyFunctoriality

attribute [local instance] HasDerivedCategory.standard

/-- The adjunction `Lf^* ⊣ Rf_*` with the expected unit. -/
@[instance_reducible]
public def derivedAdjunction (R : Type) [CommRing R] {Y X : Scheme.{0}} (f : Y ⟶ X) :
    DerivedAdjunction R f := by
  letI pullIso : IsIso (pullback R f).rightDerivedFunctorPlusUnit := NatIso.isIso_of_isIso_app _
  obtain ⟨adj, unit⟩ := (pullbackAdjunction R f).rightDerivedFunctorPlusWithUnit
  exact ⟨adj, unit⟩

end WantedExt.AlgebraicGeometry.AdicDerivedComparisonsWanted
