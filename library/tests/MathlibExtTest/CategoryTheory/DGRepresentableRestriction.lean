/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGRepresentableRestriction

open CategoryTheory CategoryTheory.MonoidalCategory Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u

variable {k : Type u} [Field k] (A B : DGCat k) (x z : A) (y w : Aᵒᵖ)

example (f : A ⟶ B) (T : EnvelopingMap f) (R : RestrictionModel T.functor) :
    moduleComponent (dg_representable_restriction k A B f T R x y).map (moduleIndex A A z w) ≫
      (restrictionValueIso T R
        ((dgYoneda k (C := enveloping B B)).obj (op (f.obj y.unop), f.obj x)) z w).hom =
      f.map y.unop z ⊗ₘ f.map w.unop x := by
  ext1 r
  exact (dg_representable_restriction k A B f T R x y).normalized z w r

example (T : EnvelopingMap (𝟙 A)) (R : RestrictionModel T.functor) :
    moduleComponent (dg_representable_restriction k A A (𝟙 A) T R x y).map (moduleIndex A A z w) =
      (restrictionValueIso T R
        ((dgYoneda k (C := enveloping A A)).obj (op y.unop, x)) z w).inv := by
  apply (cancel_mono (restrictionValueIso T R
    ((dgYoneda k (C := enveloping A A)).obj (op y.unop, x)) z w).hom).mp
  erw [Iso.inv_hom_id]
  ext1 r
  refine ((dg_representable_restriction k A A (𝟙 A) T R x y).normalized z w r).trans ?_
  change ((𝟙 (dgHomComplex k y.unop z)) ⊗ₘ (𝟙 (dgHomComplex k w.unop x))).f r = _
  rw [tensorHom_id, id_whiskerRight]
  rfl

#print axioms dg_representable_restriction
