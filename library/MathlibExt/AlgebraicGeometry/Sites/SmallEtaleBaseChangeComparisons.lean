/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

/-
Portions adapted from AxiomMath/Stacks, licensed under Apache 2.0.

Source files:
* StacksFrontier/AlgebraicGeometry/EtaleCohomology/GlobalSectionsClosed/InverseImage.lean
* StacksFrontier/AlgebraicGeometry/EtaleCohomology/BaseChangeContinuous.lean
Repository: https://github.com/AxiomMath/Stacks
Revision: ea58435651f8d008abd1b5ec5e534e75a56957bb
License: Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications: use the restricted-over pullback functor and its finite-limit
instance, and compare it with the existing geometric and Kummer functors.
-/

public import MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleBaseChangeContinuity
public import MathlibExt.AlgebraicGeometry.SmallEtaleGeometry
public import MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality

/-!
# Comparisons of base-change functors on small étale sites

A scheme morphism `f : X ⟶ Y` induces the base-change functor `etaleBaseChange f` from
`Y.Etale` to `X.Etale`. It is compared with the geometric and the Kummer base-change functors.
Its compositor is the compositor for restricted over categories. Direct images of sheaves
consequently compose for arbitrary coefficient categories.

## References

* The Stacks Project, Section 59.36, Tags 03PZ, 03Q0 and 03Q1.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels (etaleBaseChange)
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence (etaleBaseChangeComp)

universe u uA vA

namespace AlgebraicGeometry.Scheme

attribute [local instance] DerivedSections.smallEtaleBaseChange_isContinuous
attribute [local instance] DerivedSections.smallEtaleBaseChange_preservesFiniteLimits

/-- For `f : X ⟶ Y`, the restricted-over pullback `Y.Etale ⥤ X.Etale`
is naturally isomorphic to the functor sending `V ⟶ Y` to `V ×_Y X ⟶ X`
and each étale morphism to its pullback map. -/
def smallEtaleBaseChangeGeometryIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    etaleBaseChange f ≅
      MathlibExt.AlgebraicGeometry.SmallEtaleGeometry.etaleBaseChange f :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro U V a
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    apply (Scheme.Etale.forget X).map_injective
    rfl)

/-- For universe-zero schemes and `f : X ⟶ Y`, the functors
`etaleBaseChange f` and `SmallEtaleKummerFunctoriality.baseChange f`
are naturally isomorphic. -/
def smallEtaleBaseChangeKummerIso {X Y : Scheme.{0}} (f : X ⟶ Y) :
    etaleBaseChange f ≅
      MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality.baseChange f :=
  Iso.refl _

/-- Small étale base change is representably flat. -/
instance smallEtaleBaseChange_representablyFlat {X Y : Scheme.{u}} (f : X ⟶ Y) :
    RepresentablyFlat (etaleBaseChange f) :=
  flat_of_preservesFiniteLimits _

/-- Direct images of sheaves compose along scheme morphisms for any coefficient
category. No limits or exactness condition on the coefficients is needed. -/
def smallEtaleDirectImageCompIso {A : Type uA} [Category.{vA} A]
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (etaleBaseChange f).sheafPushforwardContinuous A
        Y.smallEtaleTopology X.smallEtaleTopology ⋙
      (etaleBaseChange g).sheafPushforwardContinuous A
        Z.smallEtaleTopology Y.smallEtaleTopology ≅
      (etaleBaseChange (f ≫ g)).sheafPushforwardContinuous A
        Z.smallEtaleTopology X.smallEtaleTopology :=
  Functor.sheafPushforwardContinuousComp' (etaleBaseChangeComp f g).symm A _ _ _

end AlgebraicGeometry.Scheme
