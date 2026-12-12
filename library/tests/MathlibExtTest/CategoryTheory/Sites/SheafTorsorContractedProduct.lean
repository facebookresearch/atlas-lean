/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.SheafTorsorContractedProduct
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-!
# Tests for the contracted product of a sheaf torsor and change of group
-/

@[expose] public section

namespace MathlibExtTest.CategoryTheory.Sites.SheafTorsorContractedProduct

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe t v u

section General

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type (max u v)} [Ring R]
  {M M' M'' : Sheaf J (ModuleCat.{max u v} R)} [J.HasSheafCompose (forget (ModuleCat.{max u v} R))]

/-- The contracted product is the sheafification of the presheaf contracted product. -/
example (T : SheafTorsor M) (f : M ⟶ M') :
    T.contractedProduct f = (T.contractedProductPresheaf f).sheafify :=
  rfl

/-- On sections, the map to the contracted product is `p ↦ [p, 0]`, sheafified. -/
example (T : SheafTorsor M) (f : M ⟶ M') (U : _root_.Opposite C) (p : T.P.obj.obj U) :
    (T.toContractedProduct f).hom.app U p =
      (T.contractedProductPresheaf f).toSheafify.app U
        (show (T.contractedProductPresheaf f).Q.obj U from
          _root_.Quotient.mk (T.contractedSetoid f U) (p, 0)) :=
  rfl

/-- `[p · m, 0] = [p, 0] · f(m)`. -/
example (T : SheafTorsor M) (f : M ⟶ M') (U : _root_.Opposite C) (p : T.P.obj.obj U)
    (m : M.obj.obj U) :
    (T.toContractedProduct f).hom.app U (T.act U p m) =
      (T.contractedProduct f).act U ((T.toContractedProduct f).hom.app U p)
        ((f.hom.app U).hom m) :=
  T.toContractedProduct_act f U p m

variable [HasSheafify J (ModuleCat.{max u v} R)]
  [J.PreservesSheafification (forget (ModuleCat.{max u v} R))]
  [HasExt.{t} (Sheaf J (ModuleCat.{max u v} R))]

/-- Change of group: the class of `P ×^M M'` is `f_* [P]`. -/
example (T : SheafTorsor M) (f : M ⟶ M') :
    (T.contractedProduct f).torsorClass =
      T.torsorClass.comp (Abelian.Ext.mk₀ f) (zero_add 1) :=
  T.torsorClass_contractedProduct f

/-- The contracted product along the identity has the class of the torsor. -/
example (T : SheafTorsor M) : (T.contractedProduct (𝟙 M)).torsorClass = T.torsorClass := by
  rw [SheafTorsor.torsorClass_contractedProduct, Abelian.Ext.comp_mk₀_id]

/-- Contracting along `f` and then along `g` gives the class of contracting along `f ≫ g`. -/
example (T : SheafTorsor M) (f : M ⟶ M') (g : M' ⟶ M'') :
    ((T.contractedProduct f).contractedProduct g).torsorClass =
      (T.contractedProduct (f ≫ g)).torsorClass := by
  rw [SheafTorsor.torsorClass_contractedProduct, SheafTorsor.torsorClass_contractedProduct,
    SheafTorsor.torsorClass_contractedProduct, Abelian.Ext.comp_assoc_of_second_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀]

/-- The twist of a torsor by `s` and the contracted product along `s⁻¹` have the same class. -/
example (T : SheafTorsor M) (s : M ≅ M) :
    (T.contractedProduct s.inv).torsorClass = (T.twist s).torsorClass := by
  rw [SheafTorsor.torsorClass_contractedProduct, SheafTorsor.torsorClass_twist]

end General

/-- On the small étale site of a scheme, with the integer coefficients of the étale torsion
cohomology, change of group holds for the classes in `Ext¹` from the constant sheaf. -/
example (X : Scheme.{0}) (M M' : Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} ℤ)))
    [HasExt.{2} (Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} ℤ)))]
    (T : SheafTorsor M) (f : M ⟶ M') :
    (T.contractedProduct f).torsorClass = T.torsorClass.comp (Abelian.Ext.mk₀ f) (zero_add 1) :=
  T.torsorClass_contractedProduct f

end MathlibExtTest.CategoryTheory.Sites.SheafTorsorContractedProduct
