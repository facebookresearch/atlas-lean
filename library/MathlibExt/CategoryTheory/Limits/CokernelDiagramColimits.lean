/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CokernelDiagramCocones
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Colimits of pointwise cokernel diagrams

The colimit functor is additive and preserves colimits. A pointwise cokernel
cofork therefore gives a cokernel cofork on the colimit objects. Its universal
factorization is described on every diagram leg, and its point is canonically
isomorphic to the chosen cokernel of the colimit comparison map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe v u vJ uJ

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {J : Type uJ} [Category.{vJ} J] [HasColimitsOfShape J C]

/-- Addition of diagram maps commutes with taking their colimit maps. -/
instance colimitFunctor_additive : Functor.Additive (colim (J := J) (C := C)) where
  map_add := by
    intro X Y α β
    apply colimit.hom_ext
    intro j
    simp only [Preadditive.comp_add, colimit.ι_map, NatTrans.app_add,
      Preadditive.add_comp]

namespace CokernelDiagram

variable {X Y : J ⥤ C} {α : X ⟶ Y}
  (c : CokernelCofork α)
  (hc : ∀ j : J, IsColimit (c.map ((evaluation J C).obj j)))

/-- Taking colimits sends the pointwise cokernel cofork to a cokernel cofork. -/
def colimitIsColimit : IsColimit (c.map (colim (J := J) (C := C))) :=
  c.mapIsColimit (pointwiseIsColimit c hc) (colim (J := J) (C := C))

/-- A map killing the colimit comparison factors through the colimit of quotient objects. -/
def colimitDesc {W : C} (k : colimit Y ⟶ W) (hk : colim.map α ≫ k = 0) :
    colimit c.pt ⟶ W :=
  (colimitIsColimit c hc).desc (CokernelCofork.ofπ k hk)

/-- The quotient map on colimits followed by the descended map recovers the input. -/
@[reassoc]
theorem colimitMap_π_desc {W : C} (k : colimit Y ⟶ W) (hk : colim.map α ≫ k = 0) :
    colim.map c.π ≫ colimitDesc c hc k hk = k :=
  (colimitIsColimit c hc).fac (CokernelCofork.ofπ k hk) WalkingParallelPair.one

/-- The factorization on the colimit objects is unique. -/
theorem colimitDesc_unique {W : C} (k : colimit Y ⟶ W) (hk : colim.map α ≫ k = 0)
    (z : colimit c.pt ⟶ W) (hz : colim.map c.π ≫ z = k) :
    z = colimitDesc c hc k hk := by
  apply Cofork.IsColimit.hom_ext (colimitIsColimit c hc)
  rw [colimitMap_π_desc]
  exact hz

/-- The map from a diagram object to a target kills its comparison map. -/
theorem sourceLeg_condition {W : C} (k : colimit Y ⟶ W)
    (hk : colim.map α ≫ k = 0) (j : J) :
    α.app j ≫ (colimit.ι Y j ≫ k) = 0 := by
  rw [← Category.assoc, ← colimit.ι_map α j, Category.assoc, hk, comp_zero]

/-- Each colimit leg of the quotient factors the corresponding source leg. -/
theorem colimitDesc_sourceLeg {W : C} (k : colimit Y ⟶ W)
    (hk : colim.map α ≫ k = 0) (j : J) :
    colimit.ι c.pt j ≫ colimitDesc c hc k hk =
      (hc j).desc (CokernelCofork.ofπ (colimit.ι Y j ≫ k)
        (sourceLeg_condition k hk j)) := by
  apply Cofork.IsColimit.hom_ext (hc j)
  change c.π.app j ≫ (colimit.ι c.pt j ≫ colimitDesc c hc k hk) = _
  rw [← Category.assoc, ← colimit.ι_map c.π j, Category.assoc,
    colimitMap_π_desc]
  exact ((hc j).fac _ WalkingParallelPair.one).symm

/-- Changing the target commutes with factorization on the colimit objects. -/
theorem colimitDesc_postcompose {W W' : C} (k : colimit Y ⟶ W)
    (hk : colim.map α ≫ k = 0) (a : W ⟶ W') :
    colimitDesc c hc k hk ≫ a =
      colimitDesc c hc (k ≫ a) (by rw [← Category.assoc, hk, zero_comp]) := by
  apply colimitDesc_unique c hc
  rw [← Category.assoc, colimitMap_π_desc]

/-- Maps out of the colimit quotient correspond to maps killing the colimit comparison. -/
def colimitCompatibleMapsEquiv (W : C) :
    (colimit c.pt ⟶ W) ≃ { k : colimit Y ⟶ W // colim.map α ≫ k = 0 } where
  toFun z := ⟨colim.map c.π ≫ z, by
    rw [← Category.assoc, ← Functor.map_comp, c.condition, Functor.map_zero, zero_comp]⟩
  invFun k := colimitDesc c hc k.val k.property
  left_inv z := by
    apply Cofork.IsColimit.hom_ext (colimitIsColimit c hc)
    rw [colimitMap_π_desc]
  right_inv k := by
    apply Subtype.ext
    exact colimitMap_π_desc c hc k.val k.property

/-- A source cocone kills the comparison exactly when its colimit descent does. -/
theorem sourceCoconeCondition (s : Cocone Y) :
    colim.map α ≫ colimit.desc Y s = 0 ↔ α ≫ s.ι = 0 := by
  constructor
  · intro h
    apply NatTrans.ext
    funext j
    change α.app j ≫ s.ι.app j = 0
    rw [← colimit.ι_desc s j, ← Category.assoc, ← colimit.ι_map α j,
      Category.assoc, h, comp_zero]
  · intro h
    apply colimit.hom_ext
    intro j
    rw [← Category.assoc, colimit.ι_map, Category.assoc, colimit.ι_desc, comp_zero]
    exact congrArg (fun q => q.app j) h

/-- Descending the quotient cocone agrees with factoring the source colimit descent. -/
theorem colimitDesc_fromCocone (s : Cocone Y) (hs : α ≫ s.ι = 0) :
    colimitDesc c hc (colimit.desc Y s) ((sourceCoconeCondition s).2 hs) =
      colimit.desc c.pt (descCocone c hc s hs) := by
  apply Cofork.IsColimit.hom_ext (colimitIsColimit c hc)
  rw [colimitMap_π_desc]
  apply colimit.hom_ext
  intro j
  rw [colimit.ι_desc, ← Category.assoc, colimit.ι_map, Category.assoc, colimit.ι_desc]
  exact (π_descCocone_app c hc s hs j).symm

include hc in
/-- The colimit quotient is zero exactly when every compatible map out of the source is zero. -/
theorem colimit_isZero_iff_compatibleMaps :
    IsZero (colimit c.pt) ↔
      ∀ (W : C) (k : colimit Y ⟶ W), colim.map α ≫ k = 0 → k = 0 := by
  constructor
  · intro h W k hk
    have hd : colimitDesc c hc k hk = 0 := h.eq_zero_of_src _
    calc
      k = colim.map c.π ≫ colimitDesc c hc k hk :=
        (colimitMap_π_desc c hc k hk).symm
      _ = 0 := by rw [hd, comp_zero]
  · intro h
    apply (IsZero.iff_id_eq_zero _).2
    apply Cofork.IsColimit.hom_ext (colimitIsColimit c hc)
    simp only [Category.comp_id, comp_zero]
    exact h (colimit c.pt) (colim.map c.π)
      (c.map_condition (colim (J := J) (C := C)))

include hc in
/-- Vanishing of the colimit quotient can be tested on all compatible source cocones. -/
theorem colimit_isZero_iff_compatibleCocones :
    IsZero (colimit c.pt) ↔ ∀ (s : Cocone Y), α ≫ s.ι = 0 → s.ι = 0 := by
  rw [colimit_isZero_iff_compatibleMaps c hc]
  constructor
  · intro h s hs
    have hd : colimit.desc Y s = 0 :=
      h s.pt (colimit.desc Y s) ((sourceCoconeCondition s).2 hs)
    apply NatTrans.ext
    funext j
    change s.ι.app j = 0
    rw [← colimit.ι_desc s j, hd, comp_zero]
  · intro h W k hk
    let s : Cocone Y :=
      { pt := W
        ι := (colimit.cocone Y).ι ≫ (Functor.const J).map k }
    have hs : α ≫ s.ι = 0 := by
      apply NatTrans.ext
      funext j
      change α.app j ≫ (colimit.ι Y j ≫ k) = 0
      exact sourceLeg_condition k hk j
    have hz := h s hs
    apply colimit.hom_ext
    intro j
    simpa [s] using congrArg (fun q => q.app j) hz

variable [HasCokernel (colim.map α)]

/-- The chosen cokernel of the colimit comparison is the colimit of the quotient diagram. -/
def colimitPointIso : cokernel (colim.map α) ≅ colimit c.pt :=
  (cokernelIsCokernel (colim.map α)).coconePointUniqueUpToIso (colimitIsColimit c hc)

/-- The isomorphism identifies the two quotient projections. -/
@[reassoc]
theorem π_colimitPointIso_hom :
    cokernel.π (colim.map α) ≫ (colimitPointIso c hc).hom = colim.map c.π :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (colim.map α)) (colimitIsColimit c hc) WalkingParallelPair.one

/-- The inverse isomorphism sends the colimit quotient projection to the chosen projection. -/
@[reassoc]
theorem colimitMap_π_colimitPointIso_inv :
    colim.map c.π ≫ (colimitPointIso c hc).inv = cokernel.π (colim.map α) := by
  rw [← π_colimitPointIso_hom c hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The universal factorization agrees with the chosen cokernel descent. -/
theorem colimitPointIso_hom_desc {W : C} (k : colimit Y ⟶ W)
    (hk : colim.map α ≫ k = 0) :
    (colimitPointIso c hc).hom ≫ colimitDesc c hc k hk =
      cokernel.desc (colim.map α) k hk := by
  apply (cancel_epi (cokernel.π (colim.map α))).1
  rw [← Category.assoc, π_colimitPointIso_hom, colimitMap_π_desc, cokernel.π_desc]

/-- The quotient isomorphism has the expected formula on every source diagram object. -/
theorem sourceLeg_colimitPointIso_inv (j : J) :
    colimit.ι Y j ≫ colim.map c.π ≫ (colimitPointIso c hc).inv =
      colimit.ι Y j ≫ cokernel.π (colim.map α) := by
  rw [colimitMap_π_colimitPointIso_inv]

end CokernelDiagram

end CategoryTheory.Limits
