/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Choice
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Additive coefficients on endpoint-aware split-neighbour data

Both native splittings and the actual edge identifications are mapped. The original
support at missing neighbours is preserved by zero-morphism preservation. Identity
components compare the mapped graded model with the model of the mapped graded objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v u' v' w

namespace HomologicalComplex.NeighbourSplitRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {ι : Type w} {c : ComplexShape ι} {K L : HomologicalComplex C c}
  (R : NeighbourSplitRows K) (S : NeighbourSplitRows L)
  (F : C ⥤ D) [F.Additive]

/-- Additive coefficients map the actual split rows, edge isomorphisms and endpoint support. -/
def map : NeighbourSplitRows ((F.mapHomologicalComplex c).obj K) where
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
  boundarySplitting i := (R.boundarySplitting i).map F
  termSplitting i := (R.termSplitting i).map F
  edgeIso i j h := F.mapIso (R.edgeIso i j h)
  differential i j h := by
    change F.map (K.d i j) =
      F.map (R.q i) ≫ F.map ((R.edgeIso i j h).hom) ≫
        F.map (R.b j) ≫ F.map (R.z j)
    rw [R.differential i j h]
    simp only [F.map_comp]
  incomingZero i h := Functor.map_isZero F (R.incomingZero i h)
  outgoingZero i h := Functor.map_isZero F (R.outgoingZero i h)

/-- The mapped boundary projection retains the original coefficient image. -/
@[simp] lemma map_p (i : ι) : (R.map F).p i = F.map (R.p i) := rfl

/-- The mapped cycle inclusion retains the original coefficient image. -/
@[simp] lemma map_z (i : ι) : (R.map F).z i = F.map (R.z i) := rfl

/-- Identity components compare the mapped zero model and mapped graded family. -/
def modelCoefficientIso (H : ι → C) :
    (F.mapHomologicalComplex c).obj ((zeroDifferentialFunctor c).obj H) ≅
      (zeroDifferentialFunctor c).obj (fun i => F.obj (H i)) :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j h
    change (𝟙 _) ≫ (0 : F.obj (H i) ⟶ F.obj (H j)) =
      F.map (0 : H i ⟶ H j) ≫ 𝟙 _
    rw [F.map_zero, Category.id_comp, Category.comp_id])

/-- The coefficient model chart has identity forward components. -/
@[simp] lemma modelCoefficientIso_hom_f (H : ι → C) (i : ι) :
    (modelCoefficientIso (c := c) F H).hom.f i = 𝟙 (F.obj (H i)) := rfl

/-- The coefficient model chart has identity inverse components. -/
@[simp] lemma modelCoefficientIso_inv_f (H : ι → C) (i : ι) :
    (modelCoefficientIso (c := c) F H).inv.f i = 𝟙 (F.obj (H i)) := rfl

/-- Mapping the original projection agrees with the projection of the mapped rows. -/
lemma map_projection :
    (F.mapHomologicalComplex c).map R.projection ≫
        (modelCoefficientIso F R.H).hom = (R.map F).projection := by
  apply HomologicalComplex.hom_ext
  intro i
  change F.map ((R.termSplitting i).r ≫ R.p i) ≫ 𝟙 _ =
    F.map ((R.termSplitting i).r) ≫ F.map (R.p i)
  rw [F.map_comp, Category.comp_id]

/-- Mapping the original section agrees with the section of the mapped rows. -/
lemma map_section :
    (modelCoefficientIso F R.H).inv ≫ (F.mapHomologicalComplex c).map R.section =
      (R.map F).section := by
  apply HomologicalComplex.hom_ext
  intro i
  change (𝟙 _) ≫ F.map ((R.boundarySplitting i).s ≫ R.z i) =
    F.map ((R.boundarySplitting i).s) ≫ F.map (R.z i)
  rw [F.map_comp, Category.id_comp]

/-- The actual edge homotopy components are the coefficient images of the originals. -/
lemma map_component (i j : ι) : (R.map F).component i j = F.map (R.component i j) := by
  classical
  by_cases h : c.Rel j i
  · simp only [component, dif_pos h, map, ShortComplex.Splitting.map,
      Functor.mapIso_inv, F.map_comp]
  · simp only [component, dif_neg h, F.map_zero]

/-- Conversion to the existing complex splitting commutes with the native coefficient map. -/
lemma map_toSplitting : (R.map F).toSplitting = R.toSplitting.map F := by
  apply HomologicalComplex.Splitting.ext
  intro i j
  exact R.map_component F i j

/-- The mapped model map has the coefficient image of its original component. -/
lemma map_modelMap_f (f : K ⟶ L) (i : ι) :
    ((R.map F).modelMap (S.map F) ((F.mapHomologicalComplex c).map f)).f i =
      F.map ((R.modelMap S f).f i) := by
  rw [modelMap_f, modelMap_f]
  change F.map (R.boundarySplitting i).s ≫ F.map (R.z i) ≫ F.map (f.f i) ≫
      F.map (S.termSplitting i).r ≫ F.map (S.p i) =
    F.map ((R.boundarySplitting i).s ≫ R.z i ≫ f.f i ≫ (S.termSplitting i).r ≫ S.p i)
  simp only [F.map_comp]

/-- The model map assignment commutes with additive coefficients through the actual chart. -/
lemma map_modelMap (f : K ⟶ L) :
    (F.mapHomologicalComplex c).map (R.modelMap S f) ≫
        (modelCoefficientIso F S.H).hom =
      (modelCoefficientIso F R.H).hom ≫
        (R.map F).modelMap (S.map F) ((F.mapHomologicalComplex c).map f) := by
  apply HomologicalComplex.hom_ext
  intro i
  let m : R.H i ⟶ S.H i := (R.modelMap S f).f i
  let mF : F.obj (R.H i) ⟶ F.obj (S.H i) :=
    ((R.map F).modelMap (S.map F) ((F.mapHomologicalComplex c).map f)).f i
  have hF : mF = F.map m := R.map_modelMap_f S F f i
  change F.map m ≫ 𝟙 (F.obj (S.H i)) = 𝟙 (F.obj (R.H i)) ≫ mF
  rw [Category.comp_id, Category.id_comp, hF]

variable (G : C ⥤ D) [G.Additive]

/-- A natural coefficient transformation gives the original component map between zero models. -/
def coefficientModelMap (H : ι → C) (α : F ⟶ G) :
    (zeroDifferentialFunctor c).obj (fun i => F.obj (H i)) ⟶
      (zeroDifferentialFunctor c).obj (fun i => G.obj (H i)) :=
  (zeroDifferentialFunctor c).map (fun i => α.app (H i))

/-- Coefficient model maps retain the actual natural-transformation component. -/
@[simp] lemma coefficientModelMap_f (H : ι → C) (α : F ⟶ G) (i : ι) :
    (coefficientModelMap (c := c) F G H α).f i = α.app (H i) := rfl

/-- The identity natural transformation gives the model identity. -/
lemma coefficientModelMap_id (H : ι → C) :
    coefficientModelMap F F H (𝟙 F) =
      𝟙 ((zeroDifferentialFunctor c).obj (fun i => F.obj (H i))) := by
  apply HomologicalComplex.hom_ext
  intro i
  rfl

variable (T : C ⥤ D) [T.Additive]

/-- Composition of natural transformations is retained in every model degree. -/
lemma coefficientModelMap_comp (H : ι → C) (α : F ⟶ G) (β : G ⟶ T) :
    coefficientModelMap (c := c) F T H (α ≫ β) =
      coefficientModelMap (c := c) F G H α ≫ coefficientModelMap (c := c) G T H β := by
  apply HomologicalComplex.hom_ext
  intro i
  rfl

/-- Natural coefficient changes commute with original model maps. -/
lemma coefficientModelMap_naturality (f : K ⟶ L) (α : F ⟶ G) :
    coefficientModelMap F G R.H α ≫
        (R.map G).modelMap (S.map G) ((G.mapHomologicalComplex c).map f) =
      (R.map F).modelMap (S.map F) ((F.mapHomologicalComplex c).map f) ≫
        coefficientModelMap F G S.H α := by
  apply HomologicalComplex.hom_ext
  intro i
  let m : R.H i ⟶ S.H i := (R.modelMap S f).f i
  let mF : F.obj (R.H i) ⟶ F.obj (S.H i) :=
    ((R.map F).modelMap (S.map F) ((F.mapHomologicalComplex c).map f)).f i
  let mG : G.obj (R.H i) ⟶ G.obj (S.H i) :=
    ((R.map G).modelMap (S.map G) ((G.mapHomologicalComplex c).map f)).f i
  have hF : mF = F.map m := R.map_modelMap_f S F f i
  have hG : mG = G.map m := R.map_modelMap_f S G f i
  change α.app (R.H i) ≫ mG = mF ≫ α.app (S.H i)
  rw [hF, hG]
  exact (α.naturality m).symm

end HomologicalComplex.NeighbourSplitRows
