/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CokernelDiagramCoefficients
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Final changes of index for cokernel colimit charts

A final functor identifies the two indexing colimits. These native
isomorphisms commute with the derived cokernel-colimit charts and with
their universal factorizations. Coefficient actions are transported by
the same finality square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe v u vI uI vJ uJ uB

namespace CategoryTheory.Limits.CokernelDiagram

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {I : Type uI} [Category.{vI} I] {J : Type uJ} [Category.{vJ} J]
  [HasColimitsOfShape I C] [HasColimitsOfShape J C]
  (r : I ⥤ J) [r.Final]
  {X Y : J ⥤ C} {α : X ⟶ Y} (c : CokernelCofork α)
  (hc : ∀ j : J, IsColimit (c.map ((evaluation J C).obj j)))

omit [r.Final] [HasColimitsOfShape I C] [HasColimitsOfShape J C] in
/-- Precomposition retains each original pointwise cokernel cofork. -/
def precomposePointwiseIsColimit (i : I) :
    IsColimit ((c.map ((Functor.whiskeringLeft I J C).obj r)).map
      ((evaluation I C).obj i)) := by
  simpa only [CokernelCofork.map] using hc (r.obj i)

local notation "pc" => c.map ((Functor.whiskeringLeft I J C).obj r)
local notation "ph" => precomposePointwiseIsColimit r c hc

/-- Finality transports the universal factorization of compatible colimit maps. -/
theorem final_colimitDesc_naturality {W : C} (k : colimit Y ⟶ W)
    (hk : (colim (J := J) (C := C)).map α ≫ k = 0) :
    (Functor.Final.colimitIso r c.pt).hom ≫ colimitDesc c hc k hk =
      colimitDesc pc ph ((Functor.Final.colimitIso r Y).hom ≫ k)
        (by rw [← Category.assoc, (Functor.Final.colimIso r).hom.naturality α,
          Category.assoc, hk, comp_zero]) := by
  apply colimitDesc_unique pc ph
  have hp := (Functor.Final.colimIso r).hom.naturality c.π
  rw [← Category.assoc, hp, Category.assoc, colimitMap_π_desc]

variable [HasCokernel ((colim (J := I) (C := C)).map (Functor.whiskerLeft r α))]
  [HasCokernel ((colim (J := J) (C := C)).map α)]

/-- Final changes of index commute with the chosen cokernel-colimit chart. -/
theorem final_colimitPointIso_hom_naturality :
    cokernel.map ((colim (J := I) (C := C)).map (Functor.whiskerLeft r α))
        ((colim (J := J) (C := C)).map α)
        (Functor.Final.colimitIso r X).hom (Functor.Final.colimitIso r Y).hom
        ((Functor.Final.colimIso r).hom.naturality α) ≫ (colimitPointIso c hc).hom =
      (colimitPointIso pc ph).hom ≫ (Functor.Final.colimitIso r c.pt).hom := by
  let a := cokernel.map ((colim (J := I) (C := C)).map (Functor.whiskerLeft r α))
    ((colim (J := J) (C := C)).map α)
    (Functor.Final.colimitIso r X).hom (Functor.Final.colimitIso r Y).hom
    ((Functor.Final.colimIso r).hom.naturality α)
  have ha : cokernel.π ((colim (J := I) (C := C)).map (Functor.whiskerLeft r α)) ≫ a =
      (Functor.Final.colimitIso r Y).hom ≫ cokernel.π ((colim (J := J) (C := C)).map α) := by
    simp only [a, cokernel.map, cokernel.π_desc]
  have hp := (Functor.Final.colimIso r).hom.naturality c.π
  apply (cancel_epi
    (cokernel.π ((colim (J := I) (C := C)).map (Functor.whiskerLeft r α)))).1
  change cokernel.π ((colim (J := I) (C := C)).map (Functor.whiskerLeft r α)) ≫
    (a ≫ (colimitPointIso c hc).hom) = _
  calc
    cokernel.π ((colim (J := I) (C := C)).map (Functor.whiskerLeft r α)) ≫
        (a ≫ (colimitPointIso c hc).hom) =
        (Functor.Final.colimitIso r Y).hom ≫
          (cokernel.π ((colim (J := J) (C := C)).map α) ≫ (colimitPointIso c hc).hom) := by
      rw [← Category.assoc, ha, Category.assoc]
    _ = (Functor.Final.colimitIso r Y).hom ≫ (colim (J := J) (C := C)).map c.π := by
      rw [π_colimitPointIso_hom]
    _ = (colim (J := I) (C := C)).map (Functor.whiskerLeft r c.π) ≫
        (Functor.Final.colimitIso r c.pt).hom := hp.symm
    _ = cokernel.π ((colim (J := I) (C := C)).map (Functor.whiskerLeft r α)) ≫
        ((colimitPointIso pc ph).hom ≫ (Functor.Final.colimitIso r c.pt).hom) := by
      rw [← Category.assoc, π_colimitPointIso_hom]

/-- The inverse charts satisfy the corresponding finality square. -/
theorem final_colimitPointIso_inv_naturality :
    (colimitPointIso pc ph).inv ≫
        cokernel.map ((colim (J := I) (C := C)).map (Functor.whiskerLeft r α))
          ((colim (J := J) (C := C)).map α)
          (Functor.Final.colimitIso r X).hom (Functor.Final.colimitIso r Y).hom
          ((Functor.Final.colimIso r).hom.naturality α) =
      (Functor.Final.colimitIso r c.pt).hom ≫ (colimitPointIso c hc).inv := by
  apply (cancel_mono (colimitPointIso c hc).hom).1
  rw [Category.assoc, final_colimitPointIso_hom_naturality,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

section Coefficients

variable {B : Type uB} [Ring B] (Q : J ⥤ C) (θ : B →+* End Q)

/-- Native finality isomorphisms intertwine the two transported coefficient actions. -/
theorem final_colimitCoefficient_naturality (b : B) :
    ((colim.mapEndRingHom (r ⋙ Q)).comp
        ((((Functor.whiskeringLeft I J C).obj r).mapEndRingHom Q).comp θ) b).asHom ≫
        (Functor.Final.colimitIso r Q).hom =
      (Functor.Final.colimitIso r Q).hom ≫
        (((colim (J := J) (C := C)).mapEndRingHom Q).comp θ b).asHom :=
  (Functor.Final.colimIso r).hom.naturality (θ b).asHom

end Coefficients

end CategoryTheory.Limits.CokernelDiagram
