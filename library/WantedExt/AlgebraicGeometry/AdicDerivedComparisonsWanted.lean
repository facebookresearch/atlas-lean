/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.AdicDerivedSectionsDirectImage

/-!
# The derived adjunction on the pro-étale site

For a morphism of schemes `f : Y ⟶ X`, the requested adjunction between derived inverse and
direct image on bounded-below complexes of pro-étale sheaves of modules has unit given by
the underived unit followed by the derived units.

For the comparison of global sections after derived direct image, see
`MathlibExt.AlgebraicGeometry.AdicDerivedSectionsDirectImage.globalSectionsPushforward`.

References: Stacks Project, Tag 07A6 (the derived adjunction for ringed topoi);
Bhatt–Scholze, *The pro-étale topology for schemes*, §5.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.AdicDerivedComparisonsWanted

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AdicDerivedContracts

@[deprecated MathlibExt.AlgebraicGeometry.AdicDerivedSectionsDirectImage.globalSectionsPushforward
  (since := "2026-12-03")]
alias globalSectionsPushforward :=
  MathlibExt.AlgebraicGeometry.AdicDerivedSectionsDirectImage.globalSectionsPushforward

/-- The adjunction `Lf^* ⊣ Rf_*` with the expected unit. -/
public def_wanted derivedAdjunction (R : Type) [CommRing R] {Y X : Scheme.{0}} (f : Y ⟶ X) :
    DerivedAdjunction R f

end WantedExt.AlgebraicGeometry.AdicDerivedComparisonsWanted
