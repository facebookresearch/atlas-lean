/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.NerveLocalizationForFamilies.Components
public import MathlibExt.AlgebraicTopology.NativeSZeroFoldModels
public import MathlibExt.AlgebraicTopology.NativeDiagramFamilies
import MathlibExt.AlgebraicTopology.StableInfinitySFunctorMaps

/-!
# Components of functor cores

The two tests with values in source and target give inverse maps on
components of the cores of quasicategories.
-/

open CategoryTheory SSet Opposite
open scoped Simplicial

universe u

namespace MathlibExt.AlgebraicTopology.QuasicategoricalModels

open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open NativeSZeroFoldModels NativeDiagramFamilies StableInfinitySFunctorMaps

variable {X Y Z : SSet.{u}}

/-- The component of the vertex representing a map in the maximal
core of the simplicial mapping object. -/
@[expose] public def functorClass (f : X ⟶ Y) : π₀ (core (mapping X Y)) :=
  π₀.mk (coreVertex _ (mappingZero X Y f))

private lemma functorClass_surjective (X Y : SSet.{u}) :
    Function.Surjective (functorClass (X := X) (Y := Y)) := by
  intro a
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  obtain ⟨f, hf⟩ := (mappingZero X Y).surjective x.val
  exact ⟨f, congrArg π₀.mk (Subtype.ext hf : coreVertex _ (mappingZero X Y f) = x)⟩

/-- Evaluation of the vertex of a simplicial map gives its value at the chosen vertex. -/
public lemma evaluateAt_mappingZero (x : X _⦋0⦌) (f : X ⟶ Y) :
    (evaluateAt X Y x).app _ (mappingZero _ _ f) = f.app _ x := by
  change f.app _ (X.map (⦋0⦌.const ⦋0⦌ 0).op x) = f.app _ x
  simp

private lemma retract {f : X ⟶ Y} {g : Y ⟶ X}
    (h : functorClass (f ≫ g) = functorClass (𝟙 X)) :
    Function.LeftInverse (mapπ₀ (coreMap g)) (mapπ₀ (coreMap f)) := by
  intro a
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  have he := congrArg (mapπ₀ (coreMap (evaluateAt X X x.val))) h
  have ev (k : X ⟶ X) : mapπ₀ (coreMap (evaluateAt X X x.val)) (functorClass k) =
      π₀.mk (coreVertex _ (k.app _ x.val)) :=
    congrArg π₀.mk (Subtype.ext (evaluateAt_mappingZero x.val k))
  rw [ev, ev] at he
  exact he

/-- For a categorical weak equivalence between quasicategories, the map
on the components of the maximal cores is bijective. -/
public theorem CategoricalWeakEquivalence.bijective_core [Quasicategory X] [Quasicategory Y]
    {f : X ⟶ Y} (h : CategoricalWeakEquivalence f) :
    Function.Bijective (mapπ₀ (coreMap f)) := by
  obtain ⟨a, ha⟩ := (h X inferInstance).bijective_mapπ₀.surjective (functorClass (𝟙 X))
  obtain ⟨g, rfl⟩ := functorClass_surjective Y X a
  change functorClass (f ≫ g) = functorClass (𝟙 X) at ha
  have hb : functorClass (g ≫ f) = functorClass (𝟙 Y) := by
    apply (h Y inferInstance).bijective_mapπ₀.injective
    change functorClass (f ≫ g ≫ f) = functorClass (f ≫ 𝟙 Y)
    have he : functorClass ((f ≫ g) ≫ f) = functorClass (𝟙 X ≫ f) :=
      congrArg (mapπ₀ (coreMap (postcomposition X f))) ha
    simpa only [Category.assoc, Category.id_comp, Category.comp_id] using he
  exact ⟨(retract ha).injective, (retract hb).surjective⟩

end MathlibExt.AlgebraicTopology.QuasicategoricalModels
