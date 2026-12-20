/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.EndpointPastingCoherence

/-!
# Additive coefficient transport of endpoint-pasted squares

An additive functor transports the specified square homotopy and both endpoint
homotopies. Transporting before or after pasting gives the same homotopy data.
The component formula retains both arrow factors and their signed correction.
No exactness, flatness, faithfulness, or preservation of homology is required.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Preadditive HomologicalComplex

universe u v u' v' w

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {ι : Type w} {c : ComplexShape ι}
  (H : C ⥤ D) [H.Additive]
  {F G F' G' : HomologicalComplex C c}
  (φ : F ⟶ G) (φ' : F' ⟶ G')
  {u₀ u₁ : F ⟶ F'} {v₀ v₁ : G ⟶ G'}
  (h : Homotopy (φ ≫ v₀) (u₀ ≫ φ'))
  (a : Homotopy u₀ u₁) (b : Homotopy v₀ v₁)

/-- Transport a specified square homotopy through an additive functor, using
its actual composition laws for the two endpoints. -/
def endpointMappedSquareHomotopy :
    Homotopy
      ((H.mapHomologicalComplex c).map φ ≫ (H.mapHomologicalComplex c).map v₀)
      ((H.mapHomologicalComplex c).map u₀ ≫ (H.mapHomologicalComplex c).map φ') :=
  (Homotopy.ofEq ((H.mapHomologicalComplex c).map_comp φ v₀).symm).trans
    ((H.mapHomotopy h).trans
      (Homotopy.ofEq ((H.mapHomologicalComplex c).map_comp u₀ φ')))

/-- The transported square homotopy has the pointwise image of the original
components; the composition transports contribute zero components. -/
lemma endpointMappedSquareHomotopy_hom (i j : ι) :
    (endpointMappedSquareHomotopy H φ φ' h).hom i j = H.map (h.hom i j) := by
  simp only [endpointMappedSquareHomotopy, Homotopy.trans_hom,
    Homotopy.ofEq_hom, Functor.mapHomotopy_hom, zero_add, add_zero]

/-- Pasting the transported endpoint homotopies agrees with transporting the
pasted square homotopy, as equality of the full specified homotopy. -/
lemma endpointMappedSquareHomotopy_pasting :
    endpointPastedHomotopy
        ((H.mapHomologicalComplex c).map φ) ((H.mapHomologicalComplex c).map φ')
        (endpointMappedSquareHomotopy H φ φ' h) (H.mapHomotopy a) (H.mapHomotopy b) =
      endpointMappedSquareHomotopy H φ φ' (endpointPastedHomotopy φ φ' h a b) := by
  apply Homotopy.ext
  intro i j
  simp only [endpointPastedHomotopy_hom, endpointMappedSquareHomotopy_hom,
    Functor.mapHomotopy_hom]
  change -(H.map (φ.f i) ≫ H.map (b.hom i j)) + H.map (h.hom i j) +
      H.map (a.hom i j) ≫ H.map (φ'.f j) =
    H.map (-(φ.f i ≫ b.hom i j) + h.hom i j + a.hom i j ≫ φ'.f j)
  simp only [Functor.map_add, Functor.map_neg, Functor.map_comp]

/-- The transported pasted component retains both composed endpoint terms. -/
lemma endpointMappedSquareHomotopy_pasting_hom (i j : ι) :
    (endpointMappedSquareHomotopy H φ φ'
      (endpointPastedHomotopy φ φ' h a b)).hom i j =
      -(H.map (φ.f i) ≫ H.map (b.hom i j)) + H.map (h.hom i j) +
        H.map (a.hom i j) ≫ H.map (φ'.f j) := by
  rw [endpointMappedSquareHomotopy_hom, endpointPastedHomotopy_hom]
  simp only [Functor.map_add, Functor.map_neg, Functor.map_comp]

/-- The actual native cofiber comparison transports a shifted inclusion. -/
@[reassoc (attr := simp)]
lemma map_inlX_mapHomologicalComplexObjXIso_hom [DecidableRel c.Rel]
    [HasHomotopyCofiber φ] [HasHomotopyCofiber ((H.mapHomologicalComplex c).map φ)]
    (i j : ι) (hij : c.Rel j i) :
    H.map (inlX φ i j hij) ≫ (mapHomologicalComplexObjXIso φ H j).hom =
      inlX ((H.mapHomologicalComplex c).map φ) i j hij := by
  rw [← inlX_mapHomologicalComplexObjXIso_inv_assoc, Iso.inv_hom_id, comp_id]

/-- Coefficient transport of a shifted-input cofiber reader is the image of
its specified square component. -/
lemma map_endpointPastedCofiberMap_inl_snd [DecidableRel c.Rel]
    [HasHomotopyCofiber φ] [HasHomotopyCofiber φ']
    (hc : ∀ j, ∃ i, c.Rel i j) (i j : ι) (hij : c.Rel j i) :
    H.map (inlX φ i j hij ≫
      (endpointPastedCofiberMap φ φ' h a b hc).f j ≫ sndX φ' j) =
      -(H.map (φ.f i) ≫ H.map (b.hom i j)) + H.map (h.hom i j) +
        H.map (a.hom i j) ≫ H.map (φ'.f j) := by
  rw [inlX_endpointPastedCofiberMap_sndX]
  simp only [Functor.map_add, Functor.map_neg, Functor.map_comp]

/-- Coefficient transport preserves successive endpoint-pasting coherence. -/
lemma endpointMappedSquareHomotopy_trans
    {u₂ : F ⟶ F'} {v₂ : G ⟶ G'}
    (a₁₂ : Homotopy u₁ u₂) (b₁₂ : Homotopy v₁ v₂) :
    endpointMappedSquareHomotopy H φ φ'
        (endpointPastedHomotopy φ φ' (endpointPastedHomotopy φ φ' h a b) a₁₂ b₁₂) =
      endpointMappedSquareHomotopy H φ φ'
        (endpointPastedHomotopy φ φ' h (a.trans a₁₂) (b.trans b₁₂)) := by
  rw [endpointPastedHomotopy_trans]

/-- Coefficient transport also preserves cancellation of an endpoint pasting. -/
lemma endpointMappedSquareHomotopy_cancel :
    endpointMappedSquareHomotopy H φ φ'
        (endpointPastedHomotopy φ φ'
          (endpointPastedHomotopy φ φ' h a b) a.symm b.symm) =
      endpointMappedSquareHomotopy H φ φ' h := by
  apply Homotopy.ext
  intro i j
  simp only [endpointMappedSquareHomotopy_hom, endpointPastedHomotopy_hom,
    Homotopy.symm_hom, comp_neg, neg_comp, neg_neg,
    Functor.map_add, Functor.map_neg]
  abel

section Projections

variable [DecidableRel c.Rel] [HasHomotopyCofiber φ]
  [HasHomotopyCofiber ((H.mapHomologicalComplex c).map φ)]

/-- The native inverse coefficient comparison intertwines shifted projections. -/
lemma mapHomologicalComplexObjXIso_inv_map_fstX (i j : ι) (hij : c.Rel i j) :
    (mapHomologicalComplexObjXIso φ H i).inv ≫ H.map (fstX φ i j hij) =
      fstX ((H.mapHomologicalComplex c).map φ) i j hij := by
  apply ext_from_X ((H.mapHomologicalComplex c).map φ) j i hij
  · simp only [← Category.assoc]
    rw [inlX_mapHomologicalComplexObjXIso_inv, ← H.map_comp,
      inlX_fstX, H.map_id, inlX_fstX]
  · simp only [← Category.assoc]
    rw [inrX_mapHomologicalComplexObjXIso_inv, ← H.map_comp,
      inrX_fstX, H.map_zero, inrX_fstX]

/-- The native inverse coefficient comparison intertwines unshifted projections. -/
lemma mapHomologicalComplexObjXIso_inv_map_sndX (i : ι) :
    (mapHomologicalComplexObjXIso φ H i).inv ≫ H.map (sndX φ i) =
      sndX ((H.mapHomologicalComplex c).map φ) i := by
  by_cases hi : c.Rel i (c.next i)
  · apply ext_from_X ((H.mapHomologicalComplex c).map φ) (c.next i) i hi
    · simp only [← Category.assoc]
      rw [inlX_mapHomologicalComplexObjXIso_inv, ← H.map_comp,
        inlX_sndX, H.map_zero, inlX_sndX]
    · simp only [← Category.assoc]
      rw [inrX_mapHomologicalComplexObjXIso_inv, ← H.map_comp,
        inrX_sndX, H.map_id, inrX_sndX]
  · apply ext_from_X' ((H.mapHomologicalComplex c).map φ) i hi
    simp only [← Category.assoc]
    rw [inrX_mapHomologicalComplexObjXIso_inv, ← H.map_comp,
      inrX_sndX, H.map_id, inrX_sndX]

/-- The forward native comparison commutes with shifted projection. -/
@[reassoc (attr := simp)]
lemma mapHomologicalComplexObjXIso_hom_fstX (i j : ι) (hij : c.Rel i j) :
    (mapHomologicalComplexObjXIso φ H i).hom ≫
        fstX ((H.mapHomologicalComplex c).map φ) i j hij =
      H.map (fstX φ i j hij) := by
  rw [← mapHomologicalComplexObjXIso_inv_map_fstX H φ i j hij]
  simp only [← Category.assoc, Iso.hom_inv_id, id_comp]

/-- The forward native comparison commutes with unshifted projection. -/
@[reassoc (attr := simp)]
lemma mapHomologicalComplexObjXIso_hom_sndX (i : ι) :
    (mapHomologicalComplexObjXIso φ H i).hom ≫
        sndX ((H.mapHomologicalComplex c).map φ) i = H.map (sndX φ i) := by
  rw [← mapHomologicalComplexObjXIso_inv_map_sndX H φ i]
  simp only [← Category.assoc, Iso.hom_inv_id, id_comp]

end Projections

end HomologicalComplex.homotopyCofiber
