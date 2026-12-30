/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupports
public import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# Derived extension by zero and restriction

Let `E` be a topological commutative ring. Assume sheaves of modules over the continuous
coefficient ring on small pro-étale sites have enough injectives. For an open immersion
along which restriction and extension by zero exist and are exact, their derived functors
are adjoint on bounded-below derived categories, with extension by zero on the left and
unit `normalizedExtensionUnit` on complexes.

References: Stacks Project, Tags 07A6, 0D6E and 09AH; Bhatt--Scholze, *The pro-étale topology for
schemes*, §6.1.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AdicRingedSiteOperations
open MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupports

attribute [local instance] HasDerivedCategory.standard

/-- The derived adjunction for extension by zero along an open immersion. -/
@[instance_reducible]
public def openDerivedAdjunction (E : Type) [CommRing E] [TopologicalSpace E]
    [IsTopologicalRing E] {X Y : Scheme} (j : X ⟶ Y) [IsOpenImmersion j]
    [(pushforward E j).IsRightAdjoint] [(pullback E j).IsRightAdjoint] [ModuleInjectives E]
    [PreservesFiniteLimits (extensionByZero E j)] [PreservesFiniteLimits (pullback E j)] :
    OpenDerivedAdjunction E j := by
  let adj : (extensionByZero E j).mapCochainComplexPlus ⊣ (pullback E j).mapCochainComplexPlus :=
    { unit := extensionCochainUnit E j
      counit := (extensionAdjunction E j).counit.mapCochainComplexPlus
      left_triangle_components K := by
        apply ObjectProperty.hom_ext
        exact HomologicalComplex.hom_ext _ _ fun i ↦
          (extensionAdjunction E j).left_triangle_components (K.obj.X i)
      right_triangle_components K := by
        apply ObjectProperty.hom_ext
        exact HomologicalComplex.hom_ext _ _ fun i ↦
          (extensionAdjunction E j).right_triangle_components (K.obj.X i) }
  have : IsIso (extensionByZero E j).rightDerivedFunctorPlusUnit := NatIso.isIso_of_isIso_app _
  have : IsIso (pullback E j).rightDerivedFunctorPlusUnit := NatIso.isIso_of_isIso_app _
  let extIso := asIso (extensionByZero E j).rightDerivedFunctorPlusUnit
  let resIso := asIso (pullback E j).rightDerivedFunctorPlusUnit
  letI : CatCommSq (extensionByZero E j).mapCochainComplexPlus DerivedCategory.Plus.Q
      DerivedCategory.Plus.Q (derivedExtensionByZero E j) := ⟨extIso⟩
  letI : CatCommSq (pullback E j).mapCochainComplexPlus DerivedCategory.Plus.Q
      DerivedCategory.Plus.Q (derivedPullback E j) := ⟨resIso⟩
  exact
    { adjunction := adj.localization DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _)
        DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) _ _
      unit_normalization K := by rw [Adjunction.localization_unit_app]; rfl }

end WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted
