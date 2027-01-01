/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Shift.SingleFunctors
public import Mathlib.CategoryTheory.Shift.ShiftSequence
public import Mathlib.Tactic

/-!
# Shift compatibility for families of single functors

A shift-compatible natural transformation `τ : F ⟶ G` satisfies, on a family `S` of single
functors, the shift equation required of a morphism `S.postcomp F ⟶ S.postcomp G`.

Separately, let `f : F ⟶ G` be a morphism of families of single functors and `H` a functor with a
shift sequence. The maps that `H` induces on `f` in degrees `q` and `0` agree through the shift
isomorphisms of the two families and of `H`.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory.SingleFunctors

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D] [HasShift D ℤ]
  {E : Type uE} [Category.{vE} E]

/-- Every actual shift-compatible natural transformation satisfies the postcomposed single-family
morphism law. -/
lemma postcompNatTrans_shift_compat (S : SingleFunctors C D ℤ)
    {F G : D ⥤ E} [HasShift E ℤ] [F.CommShift ℤ] [G.CommShift ℤ]
    (τ : F ⟶ G) [NatTrans.CommShift τ ℤ] (r n m : ℤ) (h : r + n = m) :
    ((S.postcomp F).shiftIso r n m h).hom ≫ Functor.whiskerLeft (S.functor n) τ =
      Functor.whiskerRight (Functor.whiskerLeft (S.functor m) τ) (shiftFunctor E r) ≫
        ((S.postcomp G).shiftIso r n m h).hom := by
  ext X
  simp [NatTrans.shift_app τ r]

/-- The actual family morphism commutes with the scalar homology shift coordinate. -/
lemma hom_shiftSequence_naturality (H : D ⥤ E) [H.ShiftSequence ℤ]
    {F G : SingleFunctors C D ℤ} (f : F ⟶ G) (p q : ℤ) (X : C) :
    (H.shift (p + q)).map ((f.hom q).app X) ≫
        (H.shift (p + q)).map ((G.shiftIso (-q) q 0 (by omega)).inv.app X) ≫
        (H.shiftIso (-q) (p + q) p (by omega)).hom.app ((G.functor 0).obj X) =
      (H.shift (p + q)).map ((F.shiftIso (-q) q 0 (by omega)).inv.app X) ≫
        (H.shiftIso (-q) (p + q) p (by omega)).hom.app ((F.functor 0).obj X) ≫
        (H.shift p).map ((f.hom 0).app X) := by
  let eF := (F.shiftIso (-q) q 0 (by omega)).app X
  let eG := (G.shiftIso (-q) q 0 (by omega)).app X
  have hc := congrArg (fun t => t.app X) (f.comm (-q) q 0 (by omega))
  change eF.hom ≫ (f.hom q).app X = ((f.hom 0).app X)⟦-q⟧' ≫ eG.hom at hc
  have hi : (f.hom q).app X ≫ eG.inv = eF.inv ≫ ((f.hom 0).app X)⟦-q⟧' := by
    apply (cancel_epi eF.hom).1
    rw [← Category.assoc, hc]
    simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id]
  let K := H.shift (p + q)
  let s := (f.hom q).app X
  let t := (f.hom 0).app X
  let ζ := (H.shiftIso (-q) (p + q) p (by omega)).hom
  let x := ζ.app ((F.functor 0).obj X)
  let y := ζ.app ((G.functor 0).obj X)
  have hMap : K.map s ≫ K.map eG.inv = K.map eF.inv ≫ K.map (t⟦-q⟧') :=
    (K.map_comp s eG.inv).symm.trans
      ((congrArg (fun g : (F.functor q).obj X ⟶ ((G.functor 0).obj X)⟦-q⟧ => K.map g) hi).trans
        (K.map_comp eF.inv (t⟦-q⟧')))
  have hNat : K.map (t⟦-q⟧') ≫ y = x ≫ (H.shift p).map t := ζ.naturality t
  change K.map s ≫ K.map eG.inv ≫ y = K.map eF.inv ≫ x ≫ (H.shift p).map t
  have hComp : K.map s ≫ K.map eG.inv ≫ y = (K.map eF.inv ≫ K.map (t⟦-q⟧')) ≫ y :=
    (Category.assoc (K.map s) (K.map eG.inv) y).symm.trans
      (congrArg (fun g => g ≫ y) hMap)
  exact hComp.trans ((Category.assoc (K.map eF.inv) (K.map (t⟦-q⟧')) y).trans
    (congrArg (fun g => K.map eF.inv ≫ g) hNat))

end CategoryTheory.SingleFunctors
