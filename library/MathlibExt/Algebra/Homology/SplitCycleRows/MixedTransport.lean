/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRows.Coefficients
public import MathlibExt.Algebra.Homology.SplitCycleRows.Contraction

/-!
# Mixed coefficient and chain-isomorphism transport

The actual original chain isomorphism appears on both sides of every
coefficient image of the specified projector and contraction. The equations
are computed by functoriality, without choosing a new homology model.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v u' v' w

namespace HomologicalComplex.SplitCycleRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {ι : Type w} {c : ComplexShape ι} {K L : HomologicalComplex C c}
  {e : ι ≃ ι} (R : SplitCycleRows K e)

/-- Coefficient transport retains both actual legs of boundary-projector conjugation. -/
lemma map_transport_boundaryProjector (F : C ⥤ D) [F.Additive] (u : K ≅ L) (i : ι) :
    ((R.transport u).map F).boundaryProjector i =
      F.map (u.inv.f i) ≫ (R.mapCoefficient F).boundaryProjector i ≫ F.map (u.hom.f i) := by
  rw [(R.transport u).map_boundaryProjector, R.transport_boundaryProjector]
  simp only [F.map_comp, R.map_boundaryProjector]

/-- Coefficient transport retains both actual legs of homology-projector conjugation. -/
lemma map_transport_homologyProjector (F : C ⥤ D) [F.Additive] (u : K ≅ L) (i : ι) :
    ((R.transport u).map F).homologyProjector i =
      F.map (u.inv.f i) ≫ (R.mapCoefficient F).homologyProjector i ≫ F.map (u.hom.f i) := by
  rw [(R.transport u).map_homologyProjector, R.transport_homologyProjector]
  simp only [F.map_comp, R.map_homologyProjector]

/-- Coefficient transport retains both actual legs of outgoing-projector conjugation. -/
lemma map_transport_outgoingProjector (F : C ⥤ D) [F.Additive] (u : K ≅ L) (i : ι) :
    ((R.transport u).map F).outgoingProjector i =
      F.map (u.inv.f i) ≫ (R.mapCoefficient F).outgoingProjector i ≫ F.map (u.hom.f i) := by
  rw [(R.transport u).map_outgoingProjector, R.transport_outgoingProjector]
  simp only [F.map_comp, R.map_outgoingProjector]

/-- Coefficient transport retains both actual legs of the native contraction correction. -/
lemma map_transport_contraction (F : C ⥤ D) [F.Additive] (u : K ≅ L) (i j : ι) :
    ((R.transport u).map F).contractibleEndomorphismHomotopy.hom i j =
      F.map (u.inv.f i) ≫ (R.mapCoefficient F).contractibleEndomorphismHomotopy.hom i j ≫
        F.map (u.hom.f j) := by
  rw [(R.transport u).map_contraction, R.transport_contraction]
  simp only [F.map_comp, R.map_contraction]

end HomologicalComplex.SplitCycleRows
