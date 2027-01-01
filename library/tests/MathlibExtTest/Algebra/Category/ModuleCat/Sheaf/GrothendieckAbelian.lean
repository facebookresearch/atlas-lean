/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.GrothendieckAbelian

/-!
# Tests for sheaves of modules on a site with a small dense family of objects

The small étale site of a scheme `S` is not a small category, but the affine schemes that are étale
over `S` form an essentially small dense subcategory. Hence the sheaves of modules over a sheaf of
rings on this site form a Grothendieck abelian category. The other checks describe the morphisms
from a free sheaf of modules on an object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe v u

namespace MathlibExtTest.Algebra.Category.ModuleCat.Sheaf.GrothendieckAbelian

section Etale

variable (S : Scheme.{u}) (R : Sheaf S.smallEtaleTopology RingCat.{u})

/-- A small category with a cover-dense functor to the small étale site of `S`. -/
noncomputable abbrev smallAffineEtale : SmallModel.{u} S.AffineEtale ⥤ S.Etale :=
  (equivSmallModel S.AffineEtale).inverse ⋙ Scheme.AffineEtale.Spec S

instance instIsCoverDenseSmallAffineEtale :
    (smallAffineEtale S).IsCoverDense S.smallEtaleTopology where
  is_cover U := by
    refine GrothendieckTopology.superset_covering _ ?_
      (Functor.is_cover_of_isCoverDense (Scheme.AffineEtale.Spec S) S.smallEtaleTopology U)
    rintro V f ⟨⟨X, a, b, rfl⟩⟩
    let e := (Scheme.AffineEtale.Spec S).mapIso ((equivSmallModel S.AffineEtale).unitIso.app X)
    exact ⟨⟨(equivSmallModel S.AffineEtale).functor.obj X, a ≫ e.hom, e.inv ≫ b, by simp⟩⟩

example : IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) :=
  SheafOfModules.isGrothendieckAbelian_of_isCoverDense R (smallAffineEtale S)

end Etale

section Free

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{v})
  [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

example (X : C) (M : SheafOfModules.{v} R) (m : M.val.obj (op X)) :
    SheafOfModules.freeYonedaEquiv R ((SheafOfModules.freeYonedaEquiv R).symm m) = m := by
  simp

example (X : C) {M N : SheafOfModules.{v} R} (f : M ⟶ N) (m : M.val.obj (op X)) :
    SheafOfModules.freeYonedaEquiv R ((SheafOfModules.freeYonedaEquiv R).symm m ≫ f) =
      f.val.app (op X) m := by
  rw [SheafOfModules.freeYonedaEquiv_comp, Equiv.apply_symm_apply]

/-- On a small site, the identity functor is a cover-dense functor from a small category. -/
example {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u}) :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) :=
  SheafOfModules.isGrothendieckAbelian_of_isCoverDense R (𝟭 C)

end Free

end MathlibExtTest.Algebra.Category.ModuleCat.Sheaf.GrothendieckAbelian
