/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.ReplacementFunctor
import Mathlib.Data.ZMod.Basic

/-!
# Testing simplicial algebra replacement over the integers

For the constant algebra of integers modulo two, the replacement augmentation is a trivial
fibration. Maps from the replacement of the integers lift against this augmentation, and the
augmentation on vertices is natural under reduction modulo two.
-/

noncomputable section

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry

example :
    let Q := simplicial_algebra_replacement_functor ℤ
    let A : SAlg ℤ := (Functor.const _).obj (CommAlgCat.of ℤ ℤ)
    let B : SAlg ℤ := (Functor.const _).obj (CommAlgCat.of ℤ (ZMod 2))
    IsAlgebraTrivialFibration (Q.augmentation.app B) ∧
      ∀ f : Q.functor.obj A ⟶ B, ∃ g : Q.functor.obj A ⟶ Q.functor.obj B,
        g ≫ Q.augmentation.app B = f := by
  intro Q A B
  exact ⟨Q.trivialFibration B, Q.cofibrant A _ _ _ (Q.trivialFibration B)⟩

example :
    let Q := simplicial_algebra_replacement_functor ℤ
    let A : SAlg ℤ := (Functor.const _).obj (CommAlgCat.of ℤ ℤ)
    let B : SAlg ℤ := (Functor.const _).obj (CommAlgCat.of ℤ (ZMod 2))
    let q : A ⟶ B := (Functor.const _).map (CommAlgCat.ofHom (Algebra.ofId ℤ (ZMod 2)))
    ∀ x : (Q.functor.obj A).obj (op (SimplexCategory.mk 0)),
      ((Q.augmentation.app B).app _).hom (((Q.functor.map q).app _).hom x) =
        (q.app _).hom (((Q.augmentation.app A).app _).hom x) := by
  intro Q A B q x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (Q.augmentation.naturality q) _) x
