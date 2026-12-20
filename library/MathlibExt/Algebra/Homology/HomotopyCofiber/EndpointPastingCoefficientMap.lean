/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.EndpointPastingCoefficient

/-!
# Cofiber maps and additive coefficient comparisons

The native cofiber comparison intertwines a specified homotopy-square map with
its additive coefficient image. Applied to an endpoint-pasted square, it
intertwines the two pasted maps and retains the full transported homotopy.
These are equalities with the canonical comparison isomorphisms constructed by
the native cofiber, rather than additional comparison hypotheses.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Preadditive HomologicalComplex

universe u v u' v' w

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  (H : C ⥤ D) [H.Additive]
  {F G F' G' : HomologicalComplex C c}
  (φ : F ⟶ G) (φ' : F' ⟶ G')
  [HasHomotopyCofiber φ] [HasHomotopyCofiber φ']
  [HasHomotopyCofiber ((H.mapHomologicalComplex c).map φ)]
  [HasHomotopyCofiber ((H.mapHomologicalComplex c).map φ')]
  {u₀ u₁ : F ⟶ F'} {v₀ v₁ : G ⟶ G'}
  (h : Homotopy (φ ≫ v₀) (u₀ ≫ φ'))
  (hc : ∀ j, ∃ i, c.Rel i j)

/-- The native coefficient comparison intertwines the specified square maps. -/
lemma homotopySquareMap_coefficient :
    (mapHomologicalComplexObjIso φ H).inv ≫
        (H.mapHomologicalComplex c).map (homotopySquareMap φ φ' hc u₀ v₀ h) ≫
          (mapHomologicalComplexObjIso φ' H).hom =
      homotopySquareMap
        ((H.mapHomologicalComplex c).map φ) ((H.mapHomologicalComplex c).map φ') hc
        ((H.mapHomologicalComplex c).map u₀) ((H.mapHomologicalComplex c).map v₀)
        (endpointMappedSquareHomotopy H φ φ' h) := by
  apply HomologicalComplex.hom_ext
  intro j
  change (mapHomologicalComplexObjXIso φ H j).inv ≫
      H.map ((homotopySquareMap φ φ' hc u₀ v₀ h).f j) ≫
        (mapHomologicalComplexObjXIso φ' H j).hom = _
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X ((H.mapHomologicalComplex c).map φ) (c.next j) j hj
    · simp only [← Category.assoc]
      rw [inlX_mapHomologicalComplexObjXIso_inv, ← H.map_comp,
        inlX_homotopySquareMap_f, H.map_add, add_comp]
      simp only [H.map_comp, Category.assoc,
        map_inrX_mapHomologicalComplexObjXIso_hom,
        map_inlX_mapHomologicalComplexObjXIso_hom,
        inlX_homotopySquareMap_f, endpointMappedSquareHomotopy_hom]
    · simp only [← Category.assoc]
      rw [inrX_mapHomologicalComplexObjXIso_inv, ← H.map_comp,
        inrX_homotopySquareMap_f]
      simp only [H.map_comp, Category.assoc,
        map_inrX_mapHomologicalComplexObjXIso_hom, inrX_homotopySquareMap_f]
  · apply ext_from_X' ((H.mapHomologicalComplex c).map φ) j hj
    simp only [← Category.assoc]
    rw [inrX_mapHomologicalComplexObjXIso_inv, ← H.map_comp,
      inrX_homotopySquareMap_f]
    simp only [H.map_comp, Category.assoc,
      map_inrX_mapHomologicalComplexObjXIso_hom, inrX_homotopySquareMap_f]

variable (a : Homotopy u₀ u₁) (b : Homotopy v₀ v₁)

/-- The canonical comparison also intertwines the endpoint-pasted cofiber maps. -/
lemma endpointPastedCofiberMap_coefficient :
    (mapHomologicalComplexObjIso φ H).inv ≫
        (H.mapHomologicalComplex c).map (endpointPastedCofiberMap φ φ' h a b hc) ≫
          (mapHomologicalComplexObjIso φ' H).hom =
      endpointPastedCofiberMap
        ((H.mapHomologicalComplex c).map φ) ((H.mapHomologicalComplex c).map φ')
        (endpointMappedSquareHomotopy H φ φ' h) (H.mapHomotopy a) (H.mapHomotopy b) hc := by
  simp only [endpointPastedCofiberMap]
  rw [homotopySquareMap_coefficient, ← endpointMappedSquareHomotopy_pasting]

/-- Multiplying the comparison formula on the left gives the natural square
with the native forward comparison morphisms. -/
lemma endpointPastedCofiberMap_coefficient_naturality :
    (H.mapHomologicalComplex c).map (endpointPastedCofiberMap φ φ' h a b hc) ≫
        (mapHomologicalComplexObjIso φ' H).hom =
      (mapHomologicalComplexObjIso φ H).hom ≫
        endpointPastedCofiberMap
          ((H.mapHomologicalComplex c).map φ) ((H.mapHomologicalComplex c).map φ')
          (endpointMappedSquareHomotopy H φ φ' h) (H.mapHomotopy a) (H.mapHomotopy b) hc := by
  rw [← endpointPastedCofiberMap_coefficient H φ φ' h hc a b]
  simp only [← Category.assoc, Iso.hom_inv_id, id_comp]

/-- Coefficient transport preserves the original-versus-pasted difference in
canonical cofiber coordinates, with no homology-preservation hypothesis. -/
lemma endpointPastingDifference_coefficient :
    (mapHomologicalComplexObjIso φ H).inv ≫
        (H.mapHomologicalComplex c).map
          (homotopySquareMap φ φ' hc u₀ v₀ h - endpointPastedCofiberMap φ φ' h a b hc) ≫
            (mapHomologicalComplexObjIso φ' H).hom =
      homotopySquareMap
          ((H.mapHomologicalComplex c).map φ) ((H.mapHomologicalComplex c).map φ') hc
          ((H.mapHomologicalComplex c).map u₀) ((H.mapHomologicalComplex c).map v₀)
          (endpointMappedSquareHomotopy H φ φ' h) -
        endpointPastedCofiberMap
          ((H.mapHomologicalComplex c).map φ) ((H.mapHomologicalComplex c).map φ')
          (endpointMappedSquareHomotopy H φ φ' h) (H.mapHomotopy a) (H.mapHomotopy b) hc := by
  rw [Functor.map_sub]
  simp only [comp_sub, sub_comp, homotopySquareMap_coefficient,
    endpointPastedCofiberMap_coefficient]

end HomologicalComplex.homotopyCofiber
