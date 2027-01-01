/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Whiskering

/-!
# Computing transported transposes under a contravariant realization

A full, faithful contravariant realization and a natural isomorphism between realized scalar
extension and pullback give coordinate maps for morphisms into and out of the pullback.
If realization intertwines the two dualities and their base-change comparisons, a geometric
duality equation transports to the corresponding transpose equation on coordinate maps.
-/

@[expose] public noncomputable section

namespace MathlibExt.CartierFV

open _root_.CategoryTheory Opposite

variable {H C : Type*} [Category H] [Category C] (E : Hᵒᵖ ⥤ C) [E.Full] [E.Faithful]
    (B : H ⥤ H) (P : C ⥤ C) (t : B.op ⋙ E ≅ E ⋙ P)

/-- The coordinate morphism of a map from a realization into its pullback. -/
def coordF (F : 𝟭 C ⟶ P) (A : H) : B.obj A ⟶ A :=
  (E.preimage (X := op A) (Y := op (B.obj A)) (F.app (E.obj (op A)) ≫ t.inv.app (op A))).unop

/-- The coordinate morphism of a map from the pullback to the original realization. -/
def coordV (V : P ⟶ 𝟭 C) (A : H) : A ⟶ B.obj A :=
  (E.preimage (X := op (B.obj A)) (Y := op A) (t.hom.app (op A) ≫ V.app (E.obj (op A)))).unop

omit [E.Faithful] in
/-- Realizing the coordinates recovers the original map to the pullback. -/
theorem coordF_eq (F : 𝟭 C ⟶ P) (A : H) :
    E.map (coordF E B P t F A).op = F.app (E.obj (op A)) ≫ t.inv.app (op A) := E.map_preimage _

omit [E.Faithful] in
/-- Realizing the coordinates recovers the original map out of the pullback. -/
theorem coordV_eq (V : P ⟶ 𝟭 C) (A : H) :
    E.map (coordV E B P t V A).op = t.hom.app (op A) ≫ V.app (E.obj (op A)) := E.map_preimage _

/-- When the geometric dual of `V` is `F` on dual objects, the algebraic dual of its coordinate
map is the coordinate map of `F`, transported by scalar extension of the dual. -/
theorem coord_transpose (D : Cᵒᵖ ⥤ C) (d : Hᵒᵖ ⥤ H) (u : E.rightOp ⋙ D ≅ d.rightOp ⋙ E)
    (b : d ⋙ B ≅ B.op ⋙ d) (F : 𝟭 C ⟶ P) (V : P ⟶ 𝟭 C) (A : H)
    (hv : D.map (V.app (E.obj (op A))).op = F.app (D.obj (op (E.obj (op A)))) ≫
      P.map (u.app A).hom ≫ (t.app (op (d.obj (op A)))).inv ≫
      (E.mapIso (b.app (op A)).op).inv ≫ (u.app (B.obj A)).inv ≫ (D.mapIso (t.app (op A)).op).inv) :
    (b.app (op A)).hom ≫ d.map (coordV E B P t V A).op = coordF E B P t F (d.obj (op A)) := by
  let v := coordV E B P t V A
  let U := d.obj (op A)
  let j := u.app A
  let k := u.app (B.obj A)
  let l := E.mapIso (b.app (op A)).op
  let m := D.mapIso (t.app (op A)).op
  have hn : D.map (E.map v.op).op ≫ k.hom = j.hom ≫ E.map (d.map v.op).op :=
    u.hom.naturality v
  have hv' : D.map (V.app (E.obj (op A))).op = F.app _ ≫ P.map j.hom ≫
      t.inv.app (op U) ≫ l.inv ≫ k.inv ≫ m.inv := hv
  have hf : j.hom ≫ F.app (E.obj (op U)) = F.app _ ≫ P.map j.hom := F.naturality j.hom
  have hvv : D.map (E.map v.op).op = D.map (V.app (E.obj (op A))).op ≫ m.hom := by
    rw [show E.map v.op = _ from coordV_eq E B P t V A, op_comp, D.map_comp]
    rfl
  apply Quiver.Hom.op_inj
  apply E.map_injective
  rw [op_comp, E.map_comp]
  change E.map (d.map v.op).op ≫ l.hom = E.map (coordF E B P t F U).op
  rw [coordF_eq]
  apply (cancel_epi j.hom).mp
  rw [← Category.assoc, ← hn, hvv, hv']
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, ← hf, Category.assoc]

end MathlibExt.CartierFV
