/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.PreservesBiproduct
public import MathlibExt.Algebra.Homology.SplitNeighbourRows.BiproductRealization
public import MathlibExt.Algebra.Homology.HomologicalComplex.ZeroDifferentialCoefficients
public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Choice

/-!
# Model and coefficient coherence from preserved row biproducts

Original maps and coefficient transformations retain their concrete split-neighbour
readouts. The native zero-model comparison gives the projection and section squares.
Realization identifies the actual mapped complex with the canonical mapped boundary
model and retains both original model maps.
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
  (h₁ : ∀ i, (F.mapBinaryBicone (R.boundarySplitting i).binaryBicone).IsBilimit)
  (h₂ : ∀ i, (F.mapBinaryBicone (R.termSplitting i).binaryBicone).IsBilimit)

/-- The original mapped projection agrees through the native zero-model comparison. -/
lemma mapOfIsBinaryBilimits_projection :
    (F.mapHomologicalComplex c).map R.projection ≫
        (zeroDifferentialCoefficientIso F R.H).hom =
      (R.mapOfIsBinaryBilimits F h₁ h₂).projection := by
  apply HomologicalComplex.hom_ext
  intro i
  change F.map (R.projection.f i) ≫ 𝟙 _ =
    (R.mapOfIsBinaryBilimits F h₁ h₂).projection.f i
  rw [R.mapOfIsBinaryBilimits_projection_f F h₁ h₂, Category.comp_id]

/-- The original mapped section agrees through the inverse native zero-model comparison. -/
lemma mapOfIsBinaryBilimits_section :
    (zeroDifferentialCoefficientIso F R.H).inv ≫
        (F.mapHomologicalComplex c).map R.section =
      (R.mapOfIsBinaryBilimits F h₁ h₂).section := by
  apply HomologicalComplex.hom_ext
  intro i
  change (𝟙 _) ≫ F.map (R.section.f i) =
    (R.mapOfIsBinaryBilimits F h₁ h₂).section.f i
  rw [R.mapOfIsBinaryBilimits_section_f F h₁ h₂, Category.id_comp]

variable (S : NeighbourSplitRows L)
  (h₁S : ∀ i, (F.mapBinaryBicone (S.boundarySplitting i).binaryBicone).IsBilimit)
  (h₂S : ∀ i, (F.mapBinaryBicone (S.termSplitting i).binaryBicone).IsBilimit)

/-- Original model maps commute with coefficients through the actual zero-model chart. -/
lemma mapOfIsBinaryBilimits_modelMap (f : K ⟶ L) :
    (F.mapHomologicalComplex c).map (R.modelMap S f) ≫
        (zeroDifferentialCoefficientIso F S.H).hom =
      (zeroDifferentialCoefficientIso F R.H).hom ≫
        (R.mapOfIsBinaryBilimits F h₁ h₂).modelMap
          (S.mapOfIsBinaryBilimits F h₁S h₂S) ((F.mapHomologicalComplex c).map f) := by
  apply HomologicalComplex.hom_ext
  intro i
  change F.map ((R.modelMap S f).f i) ≫ 𝟙 _ =
    (𝟙 _) ≫ ((R.mapOfIsBinaryBilimits F h₁ h₂).modelMap
      (S.mapOfIsBinaryBilimits F h₁S h₂S) ((F.mapHomologicalComplex c).map f)).f i
  rw [R.mapOfIsBinaryBilimits_modelMap_f F h₁ h₂ S h₁S h₂S,
    Category.comp_id, Category.id_comp]

/-- The original identity comparison of row choices is retained by the coefficient chart. -/
lemma mapOfIsBinaryBilimits_comparison (T : NeighbourSplitRows K)
    (h₁T : ∀ i, (F.mapBinaryBicone (T.boundarySplitting i).binaryBicone).IsBilimit)
    (h₂T : ∀ i, (F.mapBinaryBicone (T.termSplitting i).binaryBicone).IsBilimit) :
    (F.mapHomologicalComplex c).map (R.comparison T).hom ≫
        (zeroDifferentialCoefficientIso F T.H).hom =
      (zeroDifferentialCoefficientIso F R.H).hom ≫
        ((R.mapOfIsBinaryBilimits F h₁ h₂).comparison
          (T.mapOfIsBinaryBilimits F h₁T h₂T)).hom := by
  simpa only [comparison, modelIso, HomotopyEquiv.refl_hom, Functor.map_id] using
    R.mapOfIsBinaryBilimits_modelMap F h₁ h₂ T h₁T h₂T (𝟙 K)

variable (G : C ⥤ D) [G.PreservesZeroMorphisms]
  (h₁G : ∀ i, (G.mapBinaryBicone (R.boundarySplitting i).binaryBicone).IsBilimit)
  (h₂G : ∀ i, (G.mapBinaryBicone (R.termSplitting i).binaryBicone).IsBilimit)

/-- An original native coefficient transformation has its actual structural model component. -/
lemma modelMap_coefficientNatTrans (α : F ⟶ G) :
    (R.mapOfIsBinaryBilimits F h₁ h₂).modelMap
        (R.mapOfIsBinaryBilimits G h₁G h₂G) ((NatTrans.mapHomologicalComplex α c).app K) =
      (zeroDifferentialFunctor c).map (fun i => α.app (R.H i)) := by
  apply HomologicalComplex.hom_ext
  intro i
  simp only [modelMap, HomologicalComplex.comp_f]
  rw [R.mapOfIsBinaryBilimits_section_f F h₁ h₂,
    R.mapOfIsBinaryBilimits_projection_f G h₁G h₂G]
  change F.map (R.section.f i) ≫ α.app (K.X i) ≫ G.map (R.projection.f i) =
    α.app (R.H i)
  have hs : R.section.f i ≫ R.projection.f i = 𝟙 (R.H i) := by
    have hi := congrArg (fun f => f.f i) R.section_projection
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using hi
  rw [← Category.assoc, α.naturality (R.section.f i), Category.assoc,
    ← G.map_comp, hs, G.map_id, Category.comp_id]

/-- Natural coefficient transformations commute with every original model-map readout. -/
lemma coefficientNatTrans_modelMap (α : F ⟶ G)
    (h₁GS : ∀ i, (G.mapBinaryBicone (S.boundarySplitting i).binaryBicone).IsBilimit)
    (h₂GS : ∀ i, (G.mapBinaryBicone (S.termSplitting i).binaryBicone).IsBilimit)
    (f : K ⟶ L) :
    (zeroDifferentialFunctor c).map (fun i => α.app (R.H i)) ≫
        (R.mapOfIsBinaryBilimits G h₁G h₂G).modelMap
          (S.mapOfIsBinaryBilimits G h₁GS h₂GS) ((G.mapHomologicalComplex c).map f) =
      (R.mapOfIsBinaryBilimits F h₁ h₂).modelMap
          (S.mapOfIsBinaryBilimits F h₁S h₂S) ((F.mapHomologicalComplex c).map f) ≫
        (zeroDifferentialFunctor c).map (fun i => α.app (S.H i)) := by
  apply HomologicalComplex.hom_ext
  intro i
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    R.mapOfIsBinaryBilimits_modelMap_f G h₁G h₂G S h₁GS h₂GS,
    R.mapOfIsBinaryBilimits_modelMap_f F h₁ h₂ S h₁S h₂S]
  change α.app (R.H i) ≫ G.map ((R.modelMap S f).f i) =
    F.map ((R.modelMap S f).f i) ≫ α.app (S.H i)
  exact (α.naturality ((R.modelMap S f).f i)).symm

section Realization

variable
  [∀ i, HasBinaryBiproduct (F.obj (R.B i)) (F.obj (R.H i))]
  [∀ i, HasBinaryBiproduct (F.obj (R.B i) ⊞ F.obj (R.H i)) (F.obj (R.D i))]

/-- Preserved actual row bicones realize the mapped original complex by mapped boundary data. -/
def mapBiproductRealizationIso :
    (F.mapHomologicalComplex c).obj K ≅ (R.biproductData.map F).complex :=
  (R.mapOfIsBinaryBilimits F h₁ h₂).realizationIso

/-- Mapped realization retains the original projection through its coefficient comparison. -/
lemma mapBiproductRealizationIso_projection :
    (R.mapBiproductRealizationIso F h₁ h₂).hom ≫ (R.biproductData.map F).rows.projection =
      (F.mapHomologicalComplex c).map R.projection ≫
        (zeroDifferentialCoefficientIso F R.H).hom := by
  calc
    _ = (R.mapOfIsBinaryBilimits F h₁ h₂).projection :=
      (R.mapOfIsBinaryBilimits F h₁ h₂).realizationIso_projection
    _ = _ := (R.mapOfIsBinaryBilimits_projection F h₁ h₂).symm

/-- Mapped realization retains the original section through its inverse coefficient comparison. -/
lemma mapBiproductRealizationIso_section :
    (zeroDifferentialCoefficientIso F R.H).inv ≫
        (F.mapHomologicalComplex c).map R.section ≫
          (R.mapBiproductRealizationIso F h₁ h₂).hom =
      (R.biproductData.map F).rows.section := by
  rw [← Category.assoc, R.mapOfIsBinaryBilimits_section F h₁ h₂]
  exact (R.mapOfIsBinaryBilimits F h₁ h₂).realizationIso_section

end Realization
end HomologicalComplex.NeighbourSplitRows
