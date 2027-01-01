/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions are adapted from AxiomMath/Stacks,
StacksFrontier/AlgebraicGeometry/EtaleCohomology/PropertyAPushforward.lean
commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Upstream project authors: Kenny Lau, Brian Nugent, Ashvin A. Swaminathan, Yunzhou Xie.
-/
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleAbelianSheafInstances
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleBaseChangeContinuity
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleDirectImage
public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Native inverse image adjoint to the original direct image
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u v

namespace AlgebraicGeometry.Scheme.DerivedSections

open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels (etaleBaseChange)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Scheme.DerivedSections.smallEtaleBaseChange_isContinuous
attribute [local instance] AlgebraicGeometry.Scheme.DerivedSections.smallEtaleBaseChange_preservesFiniteLimits

/-- Inverse image of abelian sheaves on the small étale sites along `f : X ⟶ Y`: the left
adjoint of `smallEtaleDirectImage.{u, u + 1} f`. -/
public abbrev smallEtalePullbackAb {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Sheaf (smallEtaleTopology Y) Ab.{u + 1} ⥤ Sheaf (smallEtaleTopology X) Ab.{u + 1} :=
  (etaleBaseChange f).sheafPullback Ab.{u + 1}
    (smallEtaleTopology Y) (smallEtaleTopology X)

/-- The inverse-image/direct-image adjunction for abelian sheaves on the small étale sites of
`X` and `Y`, induced by a morphism `f : X ⟶ Y`. -/
public def smallEtaleAdjunctionAb {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (etaleBaseChange f).sheafPullback Ab.{u + 1}
        (smallEtaleTopology Y) (smallEtaleTopology X) ⊣ smallEtaleDirectImage.{u, u + 1} f :=
  Functor.sheafAdjunctionContinuous (etaleBaseChange f) Ab.{u + 1}
    (smallEtaleTopology Y) (smallEtaleTopology X)

end AlgebraicGeometry.Scheme.DerivedSections
