/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Projectors
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

/-!
# Native biproduct coordinates of split neighbours

Biproduct existence is used only here. The two native splitting isomorphisms identify an
original term with incoming boundary, structural homology and outgoing boundary. The
original differential uses only the last source coordinate and first target coordinate.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.NeighbourSplitRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex C c}
  (R : NeighbourSplitRows K)

/-- Compose the two existing native splitting charts, rather than constructing a biproduct. -/
def coordinates (i : ι) : K.X i ≅ (R.B i ⊞ R.H i) ⊞ R.D i :=
  (R.termSplitting i).isoBinaryBiproduct ≪≫
    biprod.mapIso (R.boundarySplitting i).isoBinaryBiproduct (Iso.refl _)

/-- The incoming coordinate is the two original retractions. -/
@[reassoc]
lemma coordinates_incoming (i : ι) :
    (R.coordinates i).hom ≫ biprod.fst ≫ biprod.fst =
      (R.termSplitting i).r ≫ (R.boundarySplitting i).r := by
  simp only [coordinates, Iso.trans_hom, biprod.mapIso_hom, Category.assoc,
    biprod.map_fst_assoc, ShortComplex.Splitting.isoBinaryBiproduct_hom,
    biprod.lift_fst_assoc, biprod.lift_fst]

/-- The middle coordinate is the actual structural homology projection. -/
@[reassoc]
lemma coordinates_homology (i : ι) :
    (R.coordinates i).hom ≫ biprod.fst ≫ biprod.snd = R.projection.f i := by
  simp only [coordinates, Iso.trans_hom, biprod.mapIso_hom, Category.assoc,
    biprod.map_fst_assoc, ShortComplex.Splitting.isoBinaryBiproduct_hom,
    biprod.lift_fst_assoc, biprod.lift_snd, projection_f]

/-- The last coordinate is the original outgoing boundary projection. -/
@[reassoc]
lemma coordinates_outgoing (i : ι) :
    (R.coordinates i).hom ≫ biprod.snd = R.q i := by
  simp only [coordinates, Iso.trans_hom, biprod.mapIso_hom, Category.assoc,
    biprod.map_snd, Iso.refl_hom, Category.comp_id,
    ShortComplex.Splitting.isoBinaryBiproduct_hom, biprod.lift_snd]

/-- The incoming coordinate inclusion is the original boundary and cycles inclusion. -/
@[reassoc]
lemma incoming_coordinates_inv (i : ι) :
    biprod.inl ≫ biprod.inl ≫ (R.coordinates i).inv = R.b i ≫ R.z i := by
  simp only [coordinates, Iso.trans_inv, biprod.mapIso_inv, Category.assoc,
    biprod.inl_map_assoc, ShortComplex.Splitting.isoBinaryBiproduct_inv,
    biprod.inl_desc_assoc, biprod.inl_desc]

/-- The middle coordinate inclusion is the original structural homology section. -/
@[reassoc]
lemma homology_coordinates_inv (i : ι) :
    biprod.inr ≫ biprod.inl ≫ (R.coordinates i).inv = R.section.f i := by
  simp only [coordinates, Iso.trans_inv, biprod.mapIso_inv, Category.assoc,
    biprod.inl_map_assoc, ShortComplex.Splitting.isoBinaryBiproduct_inv,
    biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.inl_desc, section_f]

/-- The outgoing coordinate inclusion is the original boundary section. -/
@[reassoc]
lemma outgoing_coordinates_inv (i : ι) :
    biprod.inr ≫ (R.coordinates i).inv = (R.termSplitting i).s := by
  simp only [coordinates, Iso.trans_inv, biprod.mapIso_inv, Category.assoc,
    biprod.inr_map_assoc, Iso.refl_inv, Category.id_comp,
    ShortComplex.Splitting.isoBinaryBiproduct_inv, biprod.inr_desc]

/-- The outgoing projection retains its native coordinate when precomposed by the inverse chart. -/
@[reassoc]
lemma coordinates_inv_outgoing (i : ι) :
    (R.coordinates i).inv ≫ R.q i = biprod.snd := by
  have h := congrArg (fun f => (R.coordinates i).inv ≫ f) (R.coordinates_outgoing i)
  simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using h.symm

/-- The boundary inclusion has the incoming coordinate of the original term. -/
@[reassoc]
lemma incoming_coordinates (i : ι) :
    R.b i ≫ R.z i ≫ (R.coordinates i).hom = biprod.inl ≫ biprod.inl := by
  have h := congrArg (fun f => f ≫ (R.coordinates i).hom) (R.incoming_coordinates_inv i)
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h.symm

/-- The actual edge differential in native three-summand coordinates. -/
def coordinateDifferential (i j : ι) (h : c.Rel i j) :
    (R.B i ⊞ R.H i) ⊞ R.D i ⟶ (R.B j ⊞ R.H j) ⊞ R.D j :=
  biprod.snd ≫ (R.edgeIso i j h).hom ≫ biprod.inl ≫ biprod.inl

/-- The original differential becomes the last-to-first coordinate map on each edge. -/
lemma differential_coordinates (i j : ι) (h : c.Rel i j) :
    (R.coordinates i).inv ≫ K.d i j ≫ (R.coordinates j).hom =
      R.coordinateDifferential i j h := by
  rw [R.differential i j h]
  simp only [Category.assoc, R.coordinates_inv_outgoing_assoc, R.incoming_coordinates,
    coordinateDifferential]

/-- The first source coordinate is killed by the coordinate differential. -/
lemma incoming_coordinate_differential (i j : ι) (h : c.Rel i j) :
    biprod.inl ≫ biprod.inl ≫ R.coordinateDifferential i j h = 0 := by
  simp only [coordinateDifferential, Category.assoc, biprod.inl_snd_assoc, comp_zero, zero_comp]

/-- The structural homology source coordinate is killed by the differential. -/
lemma homology_coordinate_differential (i j : ι) (h : c.Rel i j) :
    biprod.inr ≫ biprod.inl ≫ R.coordinateDifferential i j h = 0 := by
  simp only [coordinateDifferential, Category.assoc, biprod.inl_snd_assoc, comp_zero, zero_comp]

/-- The outgoing source coordinate is the edge identification into the incoming target. -/
lemma outgoing_coordinate_differential (i j : ι) (h : c.Rel i j) :
    biprod.inr ≫ R.coordinateDifferential i j h =
      (R.edgeIso i j h).hom ≫ biprod.inl ≫ biprod.inl := by
  simp only [coordinateDifferential, Category.assoc, biprod.inr_snd_assoc]

/-- The target structural homology coordinate receives no differential. -/
lemma coordinate_differential_homology (i j : ι) (h : c.Rel i j) :
    R.coordinateDifferential i j h ≫ biprod.fst ≫ biprod.snd = 0 := by
  simp only [coordinateDifferential, Category.assoc, biprod.inl_fst_assoc,
    biprod.inl_snd, comp_zero]

/-- The target outgoing coordinate receives no differential. -/
lemma coordinate_differential_outgoing (i j : ι) (h : c.Rel i j) :
    R.coordinateDifferential i j h ≫ biprod.snd = 0 := by
  simp only [coordinateDifferential, Category.assoc, biprod.inl_snd, comp_zero]

end HomologicalComplex.NeighbourSplitRows
