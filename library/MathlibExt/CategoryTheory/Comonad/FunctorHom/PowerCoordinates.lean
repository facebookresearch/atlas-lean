/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Comonad.FunctorHom

/-!
# Successor coordinates for comonad powers

The successor isomorphism identifies the power at `n + 1` with the comonad
applied to the preceding power. It is natural in the object and identifies
the power comparison of a comonad morphism with its expression in these
successor coordinates.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe uC vC uD vD

namespace CategoryTheory.Comonad

variable {C : Type uC} [Category.{vC} C]

/-- The original native successor-object equality as its canonical isomorphism. -/
def comonadPowSuccObjIso (G : Comonad C) (n : ℕ) (X : C) :
    (comonadPow G (n + 1)).obj X ≅ G.obj ((comonadPow G n).obj X) :=
  eqToIso (comonadPow_succ_obj_eq G n X)

/-- For `n = 0`, the successor isomorphism is the identity of `G.obj X`. -/
@[simp]
theorem comonadPowSuccObjIso_zero (G : Comonad C) (X : C) :
    comonadPowSuccObjIso G 0 X = Iso.refl (G.obj X) := by
  apply Iso.ext
  rfl

/-- The original left-associated recursion retains the same successor coordinates. -/
@[simp]
theorem comonadPowSuccObjIso_succ (G : Comonad C) (n : ℕ) (X : C) :
    comonadPowSuccObjIso G (n + 1) X = comonadPowSuccObjIso G n (G.obj X) := by
  apply Iso.ext
  rfl

/-- The actual successor equality transport is natural in every original map. -/
@[reassoc]
theorem comonadPowSuccObjIso_naturality (G : Comonad C) (n : ℕ)
    {X Y : C} (g : X ⟶ Y) :
    (comonadPow G (n + 1)).map g ≫ (comonadPowSuccObjIso G n Y).hom =
      (comonadPowSuccObjIso G n X).hom ≫ G.map ((comonadPow G n).map g) := by
  induction n generalizing X Y with
  | zero =>
    change G.map g ≫ 𝟙 _ = 𝟙 _ ≫ G.map g
    simp only [Category.comp_id, Category.id_comp]
  | succ n ih =>
    exact ih (G.map g)

namespace FunctorHom

variable {D : Type uD} [Category.{vD} D]
  {G : Comonad C} {H : Comonad D} {F : C ⥤ D}
  (f : FunctorHom G H F)

/-- The existing actual power comparison respects outer successor coordinates.
The primitive map and preceding native comparison are the constructed factors. -/
@[reassoc]
theorem powerComparison_comonadPowSuccObjIso (n : ℕ) (X : C) :
    (f.powerComparison (n + 1)).app X ≫
        (comonadPowSuccObjIso H n (F.obj X)).hom =
      F.map (comonadPowSuccObjIso G n X).hom ≫
        f.map.app ((comonadPow G n).obj X) ≫
          H.map ((f.powerComparison n).app X) := by
  induction n generalizing X with
  | zero =>
    change (𝟙 (F.obj (G.obj X)) ≫ f.map.app X) ≫ 𝟙 (H.obj (F.obj X)) =
      F.map (𝟙 (G.obj X)) ≫ f.map.app X ≫ H.map (𝟙 (F.obj X))
    rw [F.map_id, H.map_id]
    simp only [Category.id_comp, Category.comp_id]
  | succ n ih =>
    rw [f.powerComparison_succ (n + 1) X]
    change ((f.powerComparison (n + 1)).app (G.obj X) ≫
        (comonadPow H (n + 1)).map (f.map.app X)) ≫
          (comonadPowSuccObjIso H n (H.obj (F.obj X))).hom =
      F.map (comonadPowSuccObjIso G n (G.obj X)).hom ≫
        f.map.app ((comonadPow G n).obj (G.obj X)) ≫
          H.map ((f.powerComparison (n + 1)).app X)
    calc
      _ = ((f.powerComparison (n + 1)).app (G.obj X) ≫
          (comonadPowSuccObjIso H n (F.obj (G.obj X))).hom) ≫
            H.map ((comonadPow H n).map (f.map.app X)) := by
        have hNat : (comonadPow H (n + 1)).map (f.map.app X) ≫
            (comonadPowSuccObjIso H n (H.obj (F.obj X))).hom =
          (comonadPowSuccObjIso H n (F.obj (G.obj X))).hom ≫
            H.map ((comonadPow H n).map (f.map.app X)) :=
          comonadPowSuccObjIso_naturality H n (f.map.app X)
        exact (Category.assoc _ _ _).trans
          ((congrArg (fun m => (f.powerComparison (n + 1)).app (G.obj X) ≫ m) hNat).trans
            (Category.assoc _ _ _).symm)
      _ = (F.map (comonadPowSuccObjIso G n (G.obj X)).hom ≫
          f.map.app ((comonadPow G n).obj (G.obj X)) ≫
            H.map ((f.powerComparison n).app (G.obj X))) ≫
              H.map ((comonadPow H n).map (f.map.app X)) := by
        rw [ih (G.obj X)]
      _ = F.map (comonadPowSuccObjIso G n (G.obj X)).hom ≫
          f.map.app ((comonadPow G n).obj (G.obj X)) ≫
            H.map ((f.powerComparison n).app (G.obj X) ≫
              (comonadPow H n).map (f.map.app X)) := by
        rw [H.map_comp]
        simp only [Category.assoc]
      _ = _ := by
        rw [f.powerComparison_succ n X]

end FunctorHom

end CategoryTheory.Comonad

end
