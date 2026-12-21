/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRows.IsoTransport
public import MathlibExt.Algebra.Homology.SplitCycleRows.Coefficients

/-!
# Computational transport of the specified boundary contraction

The actual adjacent-boundary homotopy has a section/retraction reader.
Structural morphisms intertwine this homotopy. Additive coefficient
functors and chain isomorphisms transport its components, including the
zero components outside the given complex shape.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v u' v' w

namespace HomologicalComplex.SplitCycleRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {e : ι ≃ ι}
  {K L : HomologicalComplex C c} (R : SplitCycleRows K e)

/-- The actual adjacent contraction component is the two boundary retractions and section. -/
lemma homotopyIdProjectionSection_hom_successor (i : ι) :
    R.homotopyIdProjectionSection.hom (e i) i =
      (R.splitting₂ (e i)).r ≫ (R.splitting₁ (e i)).r ≫ (R.splitting₂ i).s := by
  classical
  change (if h : c.Rel i (e i) then
    (R.splitting₂ (e i)).r ≫ (R.splitting₁ (e i)).r ≫
      eqToHom (congrArg R.B ((R.rel_iff i (e i)).mp h).symm) ≫ (R.splitting₂ i).s
    else 0) = _
  have h : c.Rel i (e i) := (R.rel_iff i (e i)).mpr rfl
  simp only [dif_pos h, eqToHom_refl, Category.id_comp]

/-- Every structural morphism intertwines the specified complementary contractions. -/
lemma Morphism.contraction_naturality {S : SplitCycleRows L e} {f : K ⟶ L}
    (m : Morphism R S f) (i j : ι) :
    R.contractibleEndomorphismHomotopy.hom i j ≫ f.f j =
      f.f i ≫ S.contractibleEndomorphismHomotopy.hom i j := by
  by_cases h : c.Rel j i
  · have hi := (R.rel_iff j i).mp h
    subst i
    change R.homotopyIdProjectionSection.hom (e j) j ≫ f.f j =
      f.f (e j) ≫ S.homotopyIdProjectionSection.hom (e j) j
    rw [R.homotopyIdProjectionSection_hom_successor,
      S.homotopyIdProjectionSection_hom_successor]
    simp only [Category.assoc]
    rw [m.s₂_naturality, m.r₁_naturality_assoc, m.r₂_naturality_assoc]
  · rw [R.contractibleEndomorphismHomotopy.zero i j h,
      S.contractibleEndomorphismHomotopy.zero i j h, zero_comp, comp_zero]

variable {D : Type u'} [Category.{v'} D] [Abelian D]

/-- Additive coefficient transport carries each actual contraction component
to its functor image. -/
lemma map_contraction (F : C ⥤ D) [F.Additive] (i j : ι) :
    (R.mapCoefficient F).contractibleEndomorphismHomotopy.hom i j =
      F.map (R.contractibleEndomorphismHomotopy.hom i j) := by
  by_cases h : c.Rel j i
  · have hi := (R.rel_iff j i).mp h
    subst i
    change (R.mapCoefficient F).homotopyIdProjectionSection.hom (e j) j =
      F.map (R.homotopyIdProjectionSection.hom (e j) j)
    rw [(R.mapCoefficient F).homotopyIdProjectionSection_hom_successor,
      R.homotopyIdProjectionSection_hom_successor]
    change F.map ((R.splitting₂ (e j)).r) ≫ F.map ((R.splitting₁ (e j)).r) ≫
      F.map ((R.splitting₂ j).s) =
        F.map ((R.splitting₂ (e j)).r ≫ (R.splitting₁ (e j)).r ≫ (R.splitting₂ j).s)
    simp only [F.map_comp]
  · rw [(R.mapCoefficient F).contractibleEndomorphismHomotopy.zero i j h,
      R.contractibleEndomorphismHomotopy.zero i j h, F.map_zero]

/-- A noninvertible coefficient transformation intertwines the actual boundary corrections. -/
lemma coefficient_contraction_naturality {F G : C ⥤ D} [F.Additive] [G.Additive]
    (η : F ⟶ G) (i j : ι) :
    (R.mapCoefficient F).contractibleEndomorphismHomotopy.hom i j ≫ η.app (K.X j) =
      η.app (K.X i) ≫ (R.mapCoefficient G).contractibleEndomorphismHomotopy.hom i j :=
  (R.coefficientMorphism η).contraction_naturality i j

/-- A chain isomorphism transports the contraction with its actual inverse on the source term. -/
lemma transport_contraction (u : K ≅ L) (i j : ι) :
    (R.transport u).contractibleEndomorphismHomotopy.hom i j =
      u.inv.f i ≫ R.contractibleEndomorphismHomotopy.hom i j ≫ u.hom.f j := by
  by_cases h : c.Rel j i
  · have hi := (R.rel_iff j i).mp h
    subst i
    change (R.transport u).homotopyIdProjectionSection.hom (e j) j =
      u.inv.f (e j) ≫ R.homotopyIdProjectionSection.hom (e j) j ≫ u.hom.f j
    rw [(R.transport u).homotopyIdProjectionSection_hom_successor,
      R.homotopyIdProjectionSection_hom_successor]
    simp only [transport, Category.assoc]
  · rw [(R.transport u).contractibleEndomorphismHomotopy.zero i j h,
      R.contractibleEndomorphismHomotopy.zero i j h, zero_comp, comp_zero]

end HomologicalComplex.SplitCycleRows
