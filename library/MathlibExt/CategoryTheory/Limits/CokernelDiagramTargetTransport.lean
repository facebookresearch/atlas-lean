/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CokernelDiagramNaturality

/-!
# Target-functor transport of colimit cokernels

An additive target functor preserving the pointwise cokernels and the three
indexing colimits carries the colimit quotient to the cokernel of the mapped
comparison. The transport isomorphism is built from these universal properties.
It identifies the native cokernel comparison map and proves preservation of
the aggregated cokernel; preservation of that cokernel is not an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe v u vD uD vJ uJ

namespace CategoryTheory.Limits.CokernelDiagram

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {J : Type uJ} [Category.{vJ} J]
  [HasColimitsOfShape J C] [HasColimitsOfShape J D]
  {X Y : J ⥤ C} {α : X ⟶ Y}
  (c : CokernelCofork α)
  (hc : ∀ j : J, IsColimit (c.map ((evaluation J C).obj j)))
  (L : C ⥤ D) [L.Additive]
  [∀ j : J, PreservesColimit (parallelPair (α.app j) 0) L]

omit [HasColimitsOfShape J C] [HasColimitsOfShape J D] in
/-- The image cofork is pointwise colimiting when the target functor preserves each cokernel. -/
def mappedPointwiseIsColimit (j : J) :
    IsColimit ((c.map ((Functor.whiskeringRight J C D).obj L)).map
      ((evaluation J D).obj j)) := by
  simpa only [CokernelCofork.map] using
    (c.map ((evaluation J C).obj j)).mapIsColimit (hc j) L

section IndexingColimits

variable [PreservesColimit X L] [PreservesColimit Y L]

omit [Preadditive C] [Preadditive D] [L.Additive]
  [∀ j : J, PreservesColimit (parallelPair (α.app j) 0) L] in
/-- The comparison map on colimit objects commutes with their preservation isomorphisms. -/
theorem targetColimitSquare :
    L.map (colim.map α) ≫ (preservesColimitIso L Y).hom =
      (preservesColimitIso L X).hom ≫ colim.map (Functor.whiskerRight α L) := by
  apply (cancel_epi (preservesColimitIso L X).inv).1
  apply colimit.hom_ext
  intro j
  calc
    colimit.ι (X ⋙ L) j ≫ ((preservesColimitIso L X).inv ≫
        (L.map (colim.map α) ≫ (preservesColimitIso L Y).hom)) =
        L.map (colimit.ι X j) ≫
          (L.map (colim.map α) ≫ (preservesColimitIso L Y).hom) := by
      rw [← Category.assoc, ι_preservesColimitIso_inv]
    _ = L.map (colimit.ι X j ≫ colim.map α) ≫ (preservesColimitIso L Y).hom := by
      rw [← Category.assoc, ← L.map_comp]
    _ = L.map (α.app j ≫ colimit.ι Y j) ≫ (preservesColimitIso L Y).hom := by
      rw [colimit.ι_map]
    _ = L.map (α.app j) ≫ colimit.ι (Y ⋙ L) j := by
      rw [L.map_comp, Category.assoc, ι_preservesColimitIso_hom]
    _ = colimit.ι (X ⋙ L) j ≫ colim.map (Functor.whiskerRight α L) := by
      simp only [colimit.ι_map, Functor.whiskerRight_app]
    _ = colimit.ι (X ⋙ L) j ≫
        (((preservesColimitIso L X).inv ≫ (preservesColimitIso L X).hom) ≫
          colim.map (Functor.whiskerRight α L)) := by
      rw [Iso.inv_hom_id, Category.id_comp]
    _ = colimit.ι (X ⋙ L) j ≫ ((preservesColimitIso L X).inv ≫
        ((preservesColimitIso L X).hom ≫ colim.map (Functor.whiskerRight α L))) := by
      rw [Category.assoc]

end IndexingColimits

variable [PreservesColimit X L] [PreservesColimit Y L] [PreservesColimit c.pt L]
  [HasCokernel (colim.map α)] [HasCokernel (L.map (colim.map α))]
  [HasCokernel (colim.map (Functor.whiskerRight α L))]

omit [HasCokernel (colim.map α)] in
/-- Target transport of the quotient is derived from pointwise and indexing colimits. -/
def targetTransportIso :
    cokernel (L.map (colim.map α)) ≅ L.obj (colimit c.pt) :=
  cokernel.mapIso (f := L.map (colim.map α)) (colim.map (Functor.whiskerRight α L))
      (preservesColimitIso L X) (preservesColimitIso L Y)
      (targetColimitSquare (α := α) L) ≪≫
    colimitPointIso (c.map ((Functor.whiskeringRight J C D).obj L))
      (mappedPointwiseIsColimit c hc L) ≪≫
    (preservesColimitIso L c.pt).symm

omit [HasCokernel (colim.map α)] in
/-- The transport isomorphism identifies the image of the quotient projection. -/
@[reassoc]
theorem π_targetTransportIso_hom :
    cokernel.π (L.map (colim.map α)) ≫ (targetTransportIso c hc L).hom =
      L.map (colim.map c.π) := by
  let e := cokernel.mapIso (f := L.map (colim.map α))
    (colim.map (Functor.whiskerRight α L))
    (preservesColimitIso L X) (preservesColimitIso L Y) (targetColimitSquare (α := α) L)
  have he : cokernel.π (L.map (colim.map α)) ≫ e.hom =
      (preservesColimitIso L Y).hom ≫
        cokernel.π (colim.map (Functor.whiskerRight α L)) := by
    simp only [e, cokernel.mapIso_hom, cokernel.map, cokernel.π_desc]
  have hπ : L.map (colim.map c.π) ≫ (preservesColimitIso L c.pt).hom =
      (preservesColimitIso L Y).hom ≫ colim.map (Functor.whiskerRight c.π L) :=
    targetColimitSquare (α := c.π) L
  change cokernel.π (L.map (colim.map α)) ≫
    (e.hom ≫ (colimitPointIso (c.map ((Functor.whiskeringRight J C D).obj L))
      (mappedPointwiseIsColimit c hc L)).hom ≫ (preservesColimitIso L c.pt).inv) = _
  calc
    cokernel.π (L.map (colim.map α)) ≫
        (e.hom ≫ (colimitPointIso (c.map ((Functor.whiskeringRight J C D).obj L))
          (mappedPointwiseIsColimit c hc L)).hom ≫ (preservesColimitIso L c.pt).inv) =
        ((preservesColimitIso L Y).hom ≫
          cokernel.π (colim.map (Functor.whiskerRight α L))) ≫
          ((colimitPointIso (c.map ((Functor.whiskeringRight J C D).obj L))
            (mappedPointwiseIsColimit c hc L)).hom ≫ (preservesColimitIso L c.pt).inv) := by
      rw [← Category.assoc, he]
    _ = (preservesColimitIso L Y).hom ≫
        ((cokernel.π (colim.map (Functor.whiskerRight α L)) ≫
          (colimitPointIso (c.map ((Functor.whiskeringRight J C D).obj L))
            (mappedPointwiseIsColimit c hc L)).hom) ≫ (preservesColimitIso L c.pt).inv) := by
      simp only [Category.assoc]
    _ = (preservesColimitIso L Y).hom ≫
        (colim.map (Functor.whiskerRight c.π L) ≫ (preservesColimitIso L c.pt).inv) := by
      rw [π_colimitPointIso_hom]
    _ = ((preservesColimitIso L Y).hom ≫ colim.map (Functor.whiskerRight c.π L)) ≫
        (preservesColimitIso L c.pt).inv := by rw [Category.assoc]
    _ = (L.map (colim.map c.π) ≫ (preservesColimitIso L c.pt).hom) ≫
        (preservesColimitIso L c.pt).inv := by rw [← hπ]
    _ = L.map (colim.map c.π) := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [HasCokernel (colim.map α)] in
/-- The inverse transport isomorphism has the corresponding projection equation. -/
@[reassoc]
theorem mapped_π_targetTransportIso_inv :
    L.map (colim.map c.π) ≫ (targetTransportIso c hc L).inv =
      cokernel.π (L.map (colim.map α)) := by
  rw [← π_targetTransportIso_hom c hc L, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The native cokernel comparison agrees with the isomorphism built from the diagram. -/
theorem cokernelComparison_colimitPointIso :
    cokernelComparison (colim.map α) L ≫ L.map (colimitPointIso c hc).hom =
      (targetTransportIso c hc L).hom := by
  apply (cancel_epi (cokernel.π (L.map (colim.map α)))).1
  rw [← Category.assoc, π_comp_cokernelComparison, ← L.map_comp,
    π_colimitPointIso_hom, π_targetTransportIso_hom]

include c hc in
/-- The cokernel comparison is an isomorphism under the pointwise transport hypotheses. -/
theorem isIso_cokernelComparison_colimit :
    IsIso (cokernelComparison (colim.map α) L) := by
  have h : cokernelComparison (colim.map α) L =
      (targetTransportIso c hc L).hom ≫ L.map (colimitPointIso c hc).inv := by
    calc
      cokernelComparison (colim.map α) L =
          (cokernelComparison (colim.map α) L ≫ L.map (colimitPointIso c hc).hom) ≫
            L.map (colimitPointIso c hc).inv := by
        rw [Category.assoc, ← L.map_comp, Iso.hom_inv_id, L.map_id, Category.comp_id]
      _ = (targetTransportIso c hc L).hom ≫ L.map (colimitPointIso c hc).inv := by
        rw [cokernelComparison_colimitPointIso]
  rw [h]
  infer_instance

include c hc in
/-- Preservation of the aggregated cokernel follows from pointwise and indexing preservation. -/
theorem preservesCokernel_colimit : PreservesColimit (parallelPair (colim.map α) 0) L := by
  letI := isIso_cokernelComparison_colimit c hc L
  exact PreservesCokernel.of_iso_comparison L (colim.map α)

end CategoryTheory.Limits.CokernelDiagram
