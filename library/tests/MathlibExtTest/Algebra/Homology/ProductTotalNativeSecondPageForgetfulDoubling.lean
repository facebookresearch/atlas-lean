/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalNativeSecondPageTargetFunctor
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Tactic

/-! # Exact forgetful transport and a noninvertible target transformation -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂.NativeSecondPageTargetFunctorClient

abbrev forgetful : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} := forget₂ _ _

/-- Doubling is an actual natural endomorphism of the exact forgetful functor. -/
def doubleTarget : forgetful ⟶ forgetful where
  app X := (2 : ℤ) • 𝟙 (forgetful.obj X)
  naturality X Y f := by
    simp [Preadditive.comp_zsmul, Preadditive.zsmul_comp]

theorem doubleTarget_integer_apply (z : ℤ) :
    (doubleTarget.app (ModuleCat.of ℤ ℤ)) z = 2 * z := by
  change (2 : ℤ) • z = 2 * z
  simp [smul_eq_mul]

/-- The target transformation is noninvertible on the original integer module. -/
theorem doubleTarget_integer_not_isIso :
    ¬ IsIso (doubleTarget.app (ModuleCat.of ℤ ℤ)) := by
  intro h
  letI := h
  have hi := congrArg
    (fun g : forgetful.obj (ModuleCat.of ℤ ℤ) ⟶ forgetful.obj (ModuleCat.of ℤ ℤ) => g (1 : ℤ))
    (IsIso.inv_hom_id (doubleTarget.app (ModuleCat.of ℤ ℤ)))
  change (doubleTarget.app (ModuleCat.of ℤ ℤ))
    (inv (doubleTarget.app (ModuleCat.of ℤ ℤ)) (1 : ℤ)) = 1 at hi
  rw [doubleTarget_integer_apply] at hi
  omega

variable {J : Type*} [Category* J]
  (M : J ⥤ HomologicalComplex₂ (ModuleCat.{0} ℤ)ᵒᵖ (.down ℤ) (.down ℤ))
  [∀ j, (M.obj j).HasTotal (.down ℤ)]
  (hneg : ∀ j i r, r < 0 → IsZero (((M.obj j).X i).X r))

local notation "S" => productTotalNativeIntegerCoefficientSpectralSequenceFunctor M hneg
local notation "R" q => productTotalOriginalColumnHomologyCoefficientFunctor M q
local notation "e" j p q => productTotalNativeSecondPageTargetRowHomologyIso
  M hneg forgetful j p q

/-- The concrete noninvertible transformation preserves the same actual native page-two reader. -/
theorem doubleTarget_nativeSecondPage_reader (j : Jᵒᵖ) (p q : ℤ) :
    doubleTarget.app (((S.obj j).page 2).X (p, q)) ≫ (e j p q).hom =
      (e j p q).hom ≫
        homologyMap ((doubleTarget.mapHomologicalComplex (.up ℤ)).app ((R q).obj j)) p :=
  productTotalNativeSecondPageTargetRowHomologyIso_target
    M hneg forgetful forgetful doubleTarget j p q

/-- Doubling and an arbitrary original coefficient arrow commute through the actual row reader. -/
theorem doubleTarget_coefficient_square {j k : Jᵒᵖ} (f : j ⟶ k) (p q : ℤ) :
    forgetful.map (((S.map f).hom 2 (by omega)).f (p, q)) ≫
        doubleTarget.app (((S.obj k).page 2).X (p, q)) ≫ (e k p q).hom =
      doubleTarget.app (((S.obj j).page 2).X (p, q)) ≫ (e j p q).hom ≫
        homologyMap ((forgetful.mapHomologicalComplex (.up ℤ)).map ((R q).map f)) p := by
  have ht := doubleTarget.naturality (((S.map f).hom 2 (by omega)).f (p, q))
  have hc := productTotalNativeSecondPageTargetRowHomologyIso_coefficient
    M hneg forgetful f p q
  rw [← Category.assoc, ht, Category.assoc, hc]

end HomologicalComplex₂.NativeSecondPageTargetFunctorClient
