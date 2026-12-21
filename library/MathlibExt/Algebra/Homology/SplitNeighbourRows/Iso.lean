/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Maps

/-!
# Original complex isomorphisms and split-neighbour rows

The term isomorphism transports the cycle inclusion, outgoing projection and second
native splitting. Boundary and structural homology objects retain their original
values. The model maps therefore retain the original projection and section.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.NeighbourSplitRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} {K L : HomologicalComplex C c}
  (R : NeighbourSplitRows K) (e : K ≅ L)

/-- The original complex isomorphism transports the actual split rows and endpoint data. -/
def ofIso : NeighbourSplitRows L where
  B := R.B
  Z := R.Z
  H := R.H
  D := R.D
  b := R.b
  p := R.p
  z i := R.z i ≫ (Hom.isoApp e i).hom
  q i := (Hom.isoApp e i).inv ≫ R.q i
  bp := R.bp
  zq i := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, R.zq]
  boundarySplitting := R.boundarySplitting
  termSplitting i :=
    { r := (Hom.isoApp e i).inv ≫ (R.termSplitting i).r
      s := (R.termSplitting i).s ≫ (Hom.isoApp e i).hom
      f_r := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, (R.termSplitting i).f_r]
      s_g := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, (R.termSplitting i).s_g]
      id := by
        change ((Hom.isoApp e i).inv ≫ (R.termSplitting i).r) ≫
            (R.z i ≫ (Hom.isoApp e i).hom) +
          ((Hom.isoApp e i).inv ≫ R.q i) ≫
            ((R.termSplitting i).s ≫ (Hom.isoApp e i).hom) = 𝟙 (L.X i)
        calc
          _ = (Hom.isoApp e i).inv ≫
              ((R.termSplitting i).r ≫ R.z i + R.q i ≫ (R.termSplitting i).s) ≫
                (Hom.isoApp e i).hom := by
            simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
          _ = 𝟙 (L.X i) := by
            rw [(R.termSplitting i).id]
            simp only [Category.id_comp, Iso.inv_hom_id] }
  edgeIso := R.edgeIso
  differential i j h := by
    have hc := congrArg (fun f => f ≫ (Hom.isoApp e j).hom) (e.inv.comm i j)
    change ((Hom.isoApp e i).inv ≫ K.d i j) ≫ (Hom.isoApp e j).hom =
      (L.d i j ≫ (Hom.isoApp e j).inv) ≫ (Hom.isoApp e j).hom at hc
    have hd : L.d i j = (Hom.isoApp e i).inv ≫ K.d i j ≫ (Hom.isoApp e j).hom := by
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hc.symm
    rw [hd, R.differential i j h]
    simp only [Category.assoc]
  incomingZero := R.incomingZero
  outgoingZero := R.outgoingZero

/-- The transported projection is the original projection preceded by the inverse iso. -/
lemma ofIso_projection : (R.ofIso e).projection = e.inv ≫ R.projection := by
  apply HomologicalComplex.hom_ext
  intro i
  change ((Hom.isoApp e i).inv ≫ (R.termSplitting i).r) ≫ R.p i =
    e.inv.f i ≫ ((R.termSplitting i).r ≫ R.p i)
  simp only [Hom.isoApp, Functor.mapIso_inv, Category.assoc]

/-- The transported section is the original section followed by the complex iso. -/
lemma ofIso_section : (R.ofIso e).section = R.section ≫ e.hom := by
  apply HomologicalComplex.hom_ext
  intro i
  change (R.boundarySplitting i).s ≫ R.z i ≫ (Hom.isoApp e i).hom =
    ((R.boundarySplitting i).s ≫ R.z i) ≫ e.hom.f i
  simp only [Hom.isoApp, Functor.mapIso_hom, Category.assoc]

/-- The original contraction is conjugated by the actual degree isomorphisms. -/
lemma ofIso_component (i j : ι) :
    (R.ofIso e).component i j =
      (Hom.isoApp e i).inv ≫ R.component i j ≫ (Hom.isoApp e j).hom := by
  classical
  by_cases h : c.Rel j i
  · simp only [component, dif_pos h, ofIso, Category.assoc]
  · simp only [component, dif_neg h, comp_zero, zero_comp]

end HomologicalComplex.NeighbourSplitRows
