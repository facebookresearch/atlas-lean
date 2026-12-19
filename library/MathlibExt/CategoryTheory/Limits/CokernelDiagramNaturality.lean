/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CokernelDiagramColimits

/-!
# Naturality of cokernel cocones and their colimits

A commuting map between two diagram coforks transports compatible cocones.
Its colimit map commutes with the quotient factorizations and with the
canonical isomorphisms from the chosen cokernels. The square data are the
given diagram maps; no invertibility condition is imposed on them.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe v u vJ uJ

namespace CategoryTheory.Limits.CokernelDiagram

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {J : Type uJ} [Category.{vJ} J]
  {X Y X' Y' : J ⥤ C} {α : X ⟶ Y} {β : X' ⟶ Y'}
  (c : CokernelCofork α) (d : CokernelCofork β)
  (hc : ∀ j : J, IsColimit (c.map ((evaluation J C).obj j)))
  (hd : ∀ j : J, IsColimit (d.map ((evaluation J C).obj j)))
  (p : X ⟶ X') (q : Y ⟶ Y') (r : c.pt ⟶ d.pt)
  (w : α ≫ q = p ≫ β) (wr : c.π ≫ r = q ≫ d.π)

include p w in
/-- Pulling back compatible legs along a commuting source square preserves compatibility. -/
theorem compatibleLegs_pullback_condition {W : C}
    (k : Y' ⟶ (Functor.const J).obj W) (hk : β ≫ k = 0) :
    α ≫ (q ≫ k) = 0 := by
  rw [← Category.assoc, w, Category.assoc, hk, comp_zero]

include wr in
/-- The quotient map intertwines the two cocone factorizations. -/
theorem descLegs_naturality {W : C}
    (k : Y' ⟶ (Functor.const J).obj W) (hk : β ≫ k = 0) :
    r ≫ descLegs d hd k hk =
      descLegs c hc (q ≫ k) (compatibleLegs_pullback_condition p q w k hk) := by
  apply descLegs_unique c hc
  rw [← Category.assoc, wr, Category.assoc, π_descLegs]

include w in
/-- A commuting source square induces the commuting square on colimit objects. -/
theorem colimitSquare [HasColimitsOfShape J C] :
    colim.map α ≫ colim.map q = colim.map p ≫ colim.map β := by
  rw [← Functor.map_comp, w, Functor.map_comp]

include wr in
/-- The quotient square is preserved on colimit objects. -/
theorem colimitProjectionSquare [HasColimitsOfShape J C] :
    colim.map c.π ≫ colim.map r = colim.map q ≫ colim.map d.π := by
  rw [← Functor.map_comp, wr, Functor.map_comp]

variable [HasColimitsOfShape J C]

include p w in
/-- Pulling back a map annihilating the target comparison preserves its zero relation. -/
theorem compatibleColimitMaps_pullback_condition {W : C}
    (k : colimit Y' ⟶ W) (hk : colim.map β ≫ k = 0) :
    colim.map α ≫ (colim.map q ≫ k) = 0 := by
  rw [← Category.assoc, colimitSquare p q w, Category.assoc, hk, comp_zero]

include wr in
/-- Factoring through the colimit quotient commutes with a map of diagram coforks. -/
theorem colimitDesc_naturality {W : C}
    (k : colimit Y' ⟶ W) (hk : colim.map β ≫ k = 0) :
    colim.map r ≫ colimitDesc d hd k hk =
      colimitDesc c hc (colim.map q ≫ k)
        (compatibleColimitMaps_pullback_condition p q w k hk) := by
  apply colimitDesc_unique c hc
  rw [← Category.assoc, colimitProjectionSquare c d q r wr,
    Category.assoc, colimitMap_π_desc]

variable [HasCokernel (colim.map α)] [HasCokernel (colim.map β)]

include wr in
/-- The chosen-cokernel isomorphisms intertwine the induced map on the two quotients. -/
theorem colimitPointIso_hom_naturality :
    cokernel.map (colim.map α) (colim.map β) (colim.map p) (colim.map q)
        (colimitSquare p q w) ≫ (colimitPointIso d hd).hom =
      (colimitPointIso c hc).hom ≫ colim.map r := by
  let a := cokernel.map (colim.map α) (colim.map β) (colim.map p) (colim.map q)
    (colimitSquare p q w)
  have ha : cokernel.π (colim.map α) ≫ a =
      colim.map q ≫ cokernel.π (colim.map β) := by
    simp only [a, cokernel.map, cokernel.π_desc]
  apply (cancel_epi (cokernel.π (colim.map α))).1
  change cokernel.π (colim.map α) ≫ (a ≫ (colimitPointIso d hd).hom) = _
  calc
    cokernel.π (colim.map α) ≫ (a ≫ (colimitPointIso d hd).hom) =
        colim.map q ≫ (cokernel.π (colim.map β) ≫ (colimitPointIso d hd).hom) := by
      rw [← Category.assoc, ha, Category.assoc]
    _ = colim.map q ≫ colim.map d.π := by rw [π_colimitPointIso_hom]
    _ = colim.map c.π ≫ colim.map r :=
      (colimitProjectionSquare c d q r wr).symm
    _ = cokernel.π (colim.map α) ≫ ((colimitPointIso c hc).hom ≫ colim.map r) := by
      rw [← Category.assoc, π_colimitPointIso_hom]

include wr in
/-- The inverse chosen-cokernel charts satisfy the same naturality square. -/
theorem colimitPointIso_inv_naturality :
    (colimitPointIso c hc).inv ≫
        cokernel.map (colim.map α) (colim.map β) (colim.map p) (colim.map q)
          (colimitSquare p q w) =
      colim.map r ≫ (colimitPointIso d hd).inv := by
  let a := cokernel.map (colim.map α) (colim.map β) (colim.map p) (colim.map q)
    (colimitSquare p q w)
  have ha : a ≫ (colimitPointIso d hd).hom =
      (colimitPointIso c hc).hom ≫ colim.map r :=
    colimitPointIso_hom_naturality c d hc hd p q r w wr
  apply (cancel_mono (colimitPointIso d hd).hom).1
  change ((colimitPointIso c hc).inv ≫ a) ≫ (colimitPointIso d hd).hom = _
  calc
    ((colimitPointIso c hc).inv ≫ a) ≫ (colimitPointIso d hd).hom =
        (colimitPointIso c hc).inv ≫ (a ≫ (colimitPointIso d hd).hom) :=
      Category.assoc _ _ _
    _ = (colimitPointIso c hc).inv ≫ ((colimitPointIso c hc).hom ≫ colim.map r) := by
      rw [ha]
    _ = colim.map r := by
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    _ = (colim.map r ≫ (colimitPointIso d hd).inv) ≫ (colimitPointIso d hd).hom := by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

include hc wr in
/-- The source legs determine the colimit map between quotient diagrams. -/
theorem colimitMap_quotient_unique (z : colimit c.pt ⟶ colimit d.pt)
    (hz : colim.map c.π ≫ z = colim.map q ≫ colim.map d.π) :
    z = colim.map r := by
  apply Cofork.IsColimit.hom_ext (colimitIsColimit c hc)
  exact hz.trans (colimitProjectionSquare c d q r wr).symm

end CategoryTheory.Limits.CokernelDiagram
