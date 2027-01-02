/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGRestrictionComposition

/-! The composite restriction comparison, followed by the two value identifications, is the value
identification of the composite in every degree, and its component at a module value is the
composite identification followed by the inverses of the two others. -/

namespace MathlibExtTest.CategoryTheory.DGRestrictionComposition

open _root_.CategoryTheory _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

universe u

variable {k : Type u} [Field k] {A B C : DGCat k} (f : A ⟶ B) (g : B ⟶ C)
  (Tf : EnvelopingMap f) (Tg : EnvelopingMap g) (Tfg : EnvelopingMap (f ≫ g))
  (Rf : RestrictionModel Tf.functor) (Rg : RestrictionModel Tg.functor)
  (Rfg : RestrictionModel Tfg.functor) (N : RightModule k (enveloping C C)) (x : A) (y : Aᵒᵖ)

example (n : ℤ) :
    (moduleComponent ((dg_restriction_composition k A B C f g Tf Tg Tfg Rf Rg Rfg).iso N).hom
        (moduleIndex A A x y) ≫ (restrictionValueIso Tf Rf (Rg.functor.obj N) x y).hom ≫
      (restrictionValueIso Tg Rg N (f.obj x) (op (f.obj y.unop))).hom).f n =
      (restrictionValueIso Tfg Rfg N x y).hom.f n := by
  rw [(dg_restriction_composition k A B C f g Tf Tg Tfg Rf Rg Rfg).value_eq N x y]

set_option backward.isDefEq.respectTransparency false in
example :
    moduleComponent ((dg_restriction_composition k A B C f g Tf Tg Tfg Rf Rg Rfg).iso N).hom
        (moduleIndex A A x y) =
      (restrictionValueIso Tfg Rfg N x y).hom ≫
        (restrictionValueIso Tg Rg N (f.obj x) (op (f.obj y.unop))).inv ≫
          (restrictionValueIso Tf Rf (Rg.functor.obj N) x y).inv := by
  rw [← (dg_restriction_composition k A B C f g Tf Tg Tfg Rf Rg Rfg).value_eq N x y]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

end MathlibExtTest.CategoryTheory.DGRestrictionComposition
