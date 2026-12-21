/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRows.Morphism
public import MathlibExt.Algebra.Homology.SplitCycleRows.Complement
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Coefficient transport of split-cycle projectors and complements

An additive coefficient functor transports the specified splitting data.
Its native biproduct comparison identifies the computed boundary complements.
Any coefficient natural transformation preserves these structural maps;
its components need not be invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v u' v' w

namespace HomologicalComplex.SplitCycleRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex C c}
  {e : ι ≃ ι} (R : SplitCycleRows K e)
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The native coefficient natural transformation preserves both specified mapped splittings. -/
def coefficientMorphism (η : F ⟶ G) :
    Morphism (R.mapCoefficient F) (R.mapCoefficient G) ((η.mapHomologicalComplex c).app K) where
  Bmap i := η.app (R.B i)
  Zmap i := η.app (R.Z i)
  Hmap i := η.app (R.H i)
  b_naturality i := η.naturality (R.b i)
  p_naturality i := η.naturality (R.p i)
  z_naturality i := η.naturality (R.z i)
  d_naturality i := η.naturality (R.d i)
  r₁_naturality i := η.naturality ((R.splitting₁ i).r)
  s₁_naturality i := η.naturality ((R.splitting₁ i).s)
  r₂_naturality i := η.naturality ((R.splitting₂ i).r)
  s₂_naturality i := η.naturality ((R.splitting₂ i).s)

/-- Coefficient transport gives the actual image of the incoming-boundary projector. -/
lemma map_boundaryProjector (F : C ⥤ D) [F.Additive] (i : ι) :
    (R.mapCoefficient F).boundaryProjector i = F.map (R.boundaryProjector i) := by
  change F.map ((R.splitting₂ i).r) ≫ F.map ((R.splitting₁ i).r) ≫
    F.map (R.b i) ≫ F.map (R.z i) =
      F.map ((R.splitting₂ i).r ≫ (R.splitting₁ i).r ≫ R.b i ≫ R.z i)
  simp only [F.map_comp]

/-- Coefficient transport gives the actual image of the homology-representative projector. -/
lemma map_homologyProjector (F : C ⥤ D) [F.Additive] (i : ι) :
    (R.mapCoefficient F).homologyProjector i = F.map (R.homologyProjector i) := by
  change F.map ((R.splitting₂ i).r) ≫ F.map (R.p i) ≫
    F.map ((R.splitting₁ i).s) ≫ F.map (R.z i) =
      F.map ((R.splitting₂ i).r ≫ R.p i ≫ (R.splitting₁ i).s ≫ R.z i)
  simp only [F.map_comp]

/-- Coefficient transport gives the actual image of the outgoing-boundary projector. -/
lemma map_outgoingProjector (F : C ⥤ D) [F.Additive] (i : ι) :
    (R.mapCoefficient F).outgoingProjector i = F.map (R.outgoingProjector i) := by
  change F.map (R.d i) ≫ F.map ((R.splitting₂ i).s) =
    F.map (R.d i ≫ (R.splitting₂ i).s)
  simp only [F.map_comp]

/-- The native biproduct comparison transports the actual complement inclusion. -/
lemma mapBiprod_hom_complementInclusion (F : C ⥤ D) [F.Additive] (i : ι) :
    (F.mapBiprod (R.B i) (R.B (e i))).hom ≫ (R.mapCoefficient F).complementInclusion i =
      F.map (R.complementInclusion i) := by
  simpa only [complementInclusion, map, F.map_comp] using
    biprod.mapBiprod_hom_desc F (R.B i) (R.B (e i))
      (R.b i ≫ R.z i) (R.splitting₂ i).s

/-- The native biproduct comparison transports the actual complement projection. -/
lemma map_complementProjection_mapBiprod_hom (F : C ⥤ D) [F.Additive] (i : ι) :
    F.map (R.complementProjection i) ≫ (F.mapBiprod (R.B i) (R.B (e i))).hom =
      (R.mapCoefficient F).complementProjection i := by
  simpa only [complementProjection, map, F.map_comp] using
    biprod.map_lift_mapBiprod F (R.B i) (R.B (e i))
      ((R.splitting₂ i).r ≫ (R.splitting₁ i).r) (R.d i)

/-- A coefficient natural transformation commutes with the actual incoming-boundary projector. -/
lemma coefficient_boundaryProjector_naturality (η : F ⟶ G) (i : ι) :
    (R.mapCoefficient F).boundaryProjector i ≫ η.app (K.X i) =
      η.app (K.X i) ≫ (R.mapCoefficient G).boundaryProjector i :=
  (R.coefficientMorphism η).boundaryProjector_naturality i

/-- A noninvertible coefficient component still commutes with the homology projector. -/
lemma coefficient_homologyProjector_naturality (η : F ⟶ G) (i : ι) :
    (R.mapCoefficient F).homologyProjector i ≫ η.app (K.X i) =
      η.app (K.X i) ≫ (R.mapCoefficient G).homologyProjector i :=
  (R.coefficientMorphism η).homologyProjector_naturality i

/-- A coefficient natural transformation commutes with the outgoing-boundary projector. -/
lemma coefficient_outgoingProjector_naturality (η : F ⟶ G) (i : ι) :
    (R.mapCoefficient F).outgoingProjector i ≫ η.app (K.X i) =
      η.app (K.X i) ≫ (R.mapCoefficient G).outgoingProjector i :=
  (R.coefficientMorphism η).outgoingProjector_naturality i

/-- The original specified homology coordinate is natural in arbitrary coefficient maps. -/
lemma coefficient_homologyProjection_naturality (η : F ⟶ G) (i : ι) :
    (R.mapCoefficient F).homologyProjection.f i ≫ η.app (R.H i) =
      η.app (K.X i) ≫ (R.mapCoefficient G).homologyProjection.f i :=
  (R.coefficientMorphism η).homologyProjection_naturality i

/-- The original specified representative section is natural in arbitrary coefficient maps. -/
lemma coefficient_homologySection_naturality (η : F ⟶ G) (i : ι) :
    (R.mapCoefficient F).homologySection.f i ≫ η.app (K.X i) =
      η.app (R.H i) ≫ (R.mapCoefficient G).homologySection.f i :=
  (R.coefficientMorphism η).homologySection_naturality i

/-- The supplied actual homology comparison is natural in a coefficient natural transformation. -/
lemma coefficient_mapHomologyIso_naturality (η : F ⟶ G) (i : ι) :
    homologyMap ((η.mapHomologicalComplex c).app K) i ≫ (R.mapHomologyIso G i).hom =
      (R.mapHomologyIso F i).hom ≫ η.app (R.H i) := by
  simpa only [Functor.id_map] using (R.coefficientMorphism η).homologyIso_naturality i

/-- The inverse comparison has the same natural coefficient component. -/
lemma coefficient_mapHomologyIso_inv_naturality (η : F ⟶ G) (i : ι) :
    (R.mapHomologyIso F i).inv ≫ homologyMap ((η.mapHomologicalComplex c).app K) i =
      η.app (R.H i) ≫ (R.mapHomologyIso G i).inv := by
  simpa only [Functor.id_map] using (R.coefficientMorphism η).homologyIso_inv_naturality i

end HomologicalComplex.SplitCycleRows
