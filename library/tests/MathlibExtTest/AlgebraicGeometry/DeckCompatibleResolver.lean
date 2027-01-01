/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.DeckCompatibleResolver

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.NearbyCycleGeometry
open MathlibExt.AlgebraicGeometry.NearbyCycleComplexes
open MathlibExt.AlgebraicGeometry.NearbyCycleMonodromy
open WantedExt.AlgebraicGeometry.NearbyCycles

namespace DeckCompatibleResolverTest

example {V : TopCat.{0}} (d : V ≅ V) (K : QCochain V) :
    let R := homeomorphismResolution d
    (cochainPushforward d.hom).map (R.1.inclusion.app K) ≫ R.2.comparison.inv.app K =
      R.1.inclusion.app ((cochainPushforward d.hom).obj K) := by
  intro R
  rw [← R.2.inclusion_eq, Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id (R.1.inclusion.app _)

variable (X : ComplexScheme) [IsComplexVariety X] (s : Γ(X.left, ⊤))

example (K : QCochain (exponentialCover X s)) :
    let R := (deckCompatibleResolver X s).resolution
    QuasiIso (R.inclusion.app K) ∧ (R.functor.obj K).IsKInjective := by
  intro R
  exact ⟨R.quasiIso K, R.isKInjective K⟩

example (A : ZeroFiber X s) :
    let R := deckCompatibleResolver X s
    specializationCochain A R.resolution ≫
      (nearbyCochainMonodromy A R.resolution R.comparison).hom =
        specializationCochain A R.resolution := by
  intro R
  exact specializationDeckCompatibility A R.resolution R.comparison

end DeckCompatibleResolverTest
