/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Maps
public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Biproduct
public import MathlibExt.Algebra.Homology.ShortComplex.SplittingPreservesBiproduct
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Split-neighbour transport through preserved row biproducts

The actual two mapped binary bicones provide native splittings in the target category.
Zero-morphism preservation retains endpoint support and the original differential
factorization. Projection, section and contraction components are the original
functor images, and conversion agrees with the existing complex splitting map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD w

namespace HomologicalComplex.NeighbourSplitRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {ι : Type w} {c : ComplexShape ι} {K L : HomologicalComplex C c}
  (R : NeighbourSplitRows K) (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- Actual bilimits of the two mapped row bicones transport all split-neighbour data. -/
def mapOfIsBinaryBilimits
    (h₁ : ∀ i, (F.mapBinaryBicone (R.boundarySplitting i).binaryBicone).IsBilimit)
    (h₂ : ∀ i, (F.mapBinaryBicone (R.termSplitting i).binaryBicone).IsBilimit) :
    NeighbourSplitRows ((F.mapHomologicalComplex c).obj K) where
  B i := F.obj (R.B i)
  Z i := F.obj (R.Z i)
  H i := F.obj (R.H i)
  D i := F.obj (R.D i)
  b i := F.map (R.b i)
  p i := F.map (R.p i)
  z i := F.map (R.z i)
  q i := F.map (R.q i)
  bp i := by rw [← F.map_comp, R.bp, F.map_zero]
  zq i := by rw [← F.map_comp, R.zq, F.map_zero]
  boundarySplitting i := (R.boundarySplitting i).mapOfIsBinaryBilimit F (h₁ i)
  termSplitting i := (R.termSplitting i).mapOfIsBinaryBilimit F (h₂ i)
  edgeIso i j h := F.mapIso (R.edgeIso i j h)
  differential i j h := by
    change F.map (K.d i j) = F.map (R.q i) ≫ F.map ((R.edgeIso i j h).hom) ≫
      F.map (R.b j) ≫ F.map (R.z j)
    rw [R.differential i j h]
    simp only [F.map_comp]
  incomingZero i h := Functor.map_isZero F (R.incomingZero i h)
  outgoingZero i h := Functor.map_isZero F (R.outgoingZero i h)

/-- Preservation of the two actual row biproducts supplies split-neighbour transport. -/
def mapOfPreservesBiproducts
    [∀ i, PreservesBinaryBiproduct (R.B i) (R.H i) F]
    [∀ i, PreservesBinaryBiproduct (R.Z i) (R.D i) F] :
    NeighbourSplitRows ((F.mapHomologicalComplex c).obj K) :=
  R.mapOfIsBinaryBilimits F
    (fun i => isBinaryBilimitOfPreserves F (R.boundarySplitting i).binaryBiconeIsBilimit)
    (fun i => isBinaryBilimitOfPreserves F (R.termSplitting i).binaryBiconeIsBilimit)

variable
  (h₁ : ∀ i, (F.mapBinaryBicone (R.boundarySplitting i).binaryBicone).IsBilimit)
  (h₂ : ∀ i, (F.mapBinaryBicone (R.termSplitting i).binaryBicone).IsBilimit)

/-- The target projection component is the actual image of the original projection. -/
lemma mapOfIsBinaryBilimits_projection_f (i : ι) :
    (R.mapOfIsBinaryBilimits F h₁ h₂).projection.f i = F.map (R.projection.f i) := by
  change F.map (R.termSplitting i).r ≫ F.map (R.p i) =
    F.map ((R.termSplitting i).r ≫ R.p i)
  rw [F.map_comp]

/-- The target section component is the actual image of the original section. -/
lemma mapOfIsBinaryBilimits_section_f (i : ι) :
    (R.mapOfIsBinaryBilimits F h₁ h₂).section.f i = F.map (R.section.f i) := by
  change F.map (R.boundarySplitting i).s ≫ F.map (R.z i) =
    F.map ((R.boundarySplitting i).s ≫ R.z i)
  rw [F.map_comp]

/-- The target contraction retains the original functor image on edges and non-edges. -/
lemma mapOfIsBinaryBilimits_component (i j : ι) :
    (R.mapOfIsBinaryBilimits F h₁ h₂).component i j = F.map (R.component i j) := by
  classical
  by_cases h : c.Rel j i
  · simp only [component, dif_pos h, mapOfIsBinaryBilimits,
      ShortComplex.Splitting.mapOfIsBinaryBilimit, Functor.mapIso_inv, F.map_comp]
  · simp only [component, dif_neg h, F.map_zero]

/-- The target conversion agrees with the existing zero-morphism complex splitting map. -/
lemma mapOfIsBinaryBilimits_toSplitting :
    (R.mapOfIsBinaryBilimits F h₁ h₂).toSplitting = R.toSplitting.map F := by
  apply HomologicalComplex.Splitting.ext
  intro i j
  exact R.mapOfIsBinaryBilimits_component F h₁ h₂ i j

variable (S : NeighbourSplitRows L)
  (h₁S : ∀ i, (F.mapBinaryBicone (S.boundarySplitting i).binaryBicone).IsBilimit)
  (h₂S : ∀ i, (F.mapBinaryBicone (S.termSplitting i).binaryBicone).IsBilimit)

/-- Every target model-map component retains the original coefficient image. -/
lemma mapOfIsBinaryBilimits_modelMap_f (f : K ⟶ L) (i : ι) :
    ((R.mapOfIsBinaryBilimits F h₁ h₂).modelMap
      (S.mapOfIsBinaryBilimits F h₁S h₂S) ((F.mapHomologicalComplex c).map f)).f i =
      F.map ((R.modelMap S f).f i) := by
  rw [modelMap_f, modelMap_f]
  simp only [mapOfIsBinaryBilimits, ShortComplex.Splitting.mapOfIsBinaryBilimit,
    F.map_comp]

end HomologicalComplex.NeighbourSplitRows
