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
# Shift naturality of single-family maps

Shift-compatible natural transformations induce morphisms of postcomposed
single families. A shift sequence gives the degree-shift naturality square
for those morphisms.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory.SingleFunctors

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D] [HasShift D ℤ]
  {E : Type uE} [Category.{vE} E]

/-- Every shift-compatible natural transformation satisfies the postcomposed single-family
morphism law. -/
lemma postcompNatTrans_shift_compat (S : SingleFunctors C D ℤ)
    {F G : D ⥤ E} [HasShift E ℤ] [F.CommShift ℤ] [G.CommShift ℤ]
    (τ : F ⟶ G) [NatTrans.CommShift τ ℤ] (r n m : ℤ) (h : r + n = m) :
    ((S.postcomp F).shiftIso r n m h).hom ≫ whiskerLeft (S.functor n) τ =
      whiskerRight (whiskerLeft (S.functor m) τ) (shiftFunctor E r) ≫
        ((S.postcomp G).shiftIso r n m h).hom := by
  ext X
  simp [NatTrans.shift_app τ r]

/-- A single-family morphism commutes with the homology shift coordinate. -/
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
  rw [← Category.assoc, ← Functor.map_comp, hi, Functor.map_comp, Category.assoc]
  exact congrArg
    (fun t => (H.shift (p + q)).map eF.inv ≫ t)
    ((H.shiftIso (-q) (p + q) p (by omega)).hom.naturality ((f.hom 0).app X))

end CategoryTheory.SingleFunctors
