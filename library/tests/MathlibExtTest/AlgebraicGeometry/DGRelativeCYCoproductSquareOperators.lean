/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGRelativeCYCoproductSquareOperators

/-!
# The second summand of the coproduct square
-/

open WantedExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerWanted

open CategoryTheory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open MathlibExt.CategoryTheory.DGRelativeCalabiYauModels
open MathlibExt.CategoryTheory.DGRelativeCYDiagramLedger
open MathlibExt.CategoryTheory.DGMoritaCospanModels
open MathlibExt.Algebra.Homology.DGCategoryTraceModels

universe u

open MathlibExt.CategoryTheory.DGBimodulePushforwardModels

example (k : Type u) [Field k] (A B X : DGCat k)
    (S : NegativeTraceSystem k) (P : DGCoproductModel A B) (f : A ⟶ X) (g : B ⟶ X)
    (U : CoproductFunctorModel P f g) (DA : CYCategoryData S A) (DB : CYCategoryData S B)
    (DP : CYCategoryData S P.category) (DX : CYCategoryData S X)
    (E : RelativeCYContext S f DA DX) (F : RelativeCYContext S g DB DX)
    (EF : RelativeCYContext S U.functor DP DX)
    (K : CoproductSplitContext P f g U DA DB DP DX E F EF)
    (n : ℤ) (C : RelativeConeContext EF n)
    (SA : CofibrantShiftModel (⟨DA.bar.module, DA.bar.cofibrant⟩) (1 - n))
    (SB : CofibrantShiftModel (⟨DB.bar.module, DB.bar.cofibrant⟩) (1 - n)) :
    let O := relative_cy_coproduct_square_operators k A B X S P f g U DA DB DP DX E F EF K n C SA SB
    O.dualB = negatedModuleMap (F.dualBaseChange.map ≫ O.dualProjectionB.map ≫
      C.coneDual.inclusion) ∧
    ∀ (x : X) (y : Xᵒᵖ) (r : ℤ),
      (moduleComponent (O.fibreB ≫ O.shiftB.map) (moduleIndex X X x y)).f r ≫
        (O.targetShiftB.valueIso (moduleIndex X X x y)).hom.f r ≫
        (((pushedDiagonal F.induction DB.bar).obj.toEnrichedFunctor.obj
          (moduleIndex X X x y)).shiftFunctorObjXIso (1 - n) r (r + 1 - n) (by omega)).hom =
      -((C.leftShift.valueIso (moduleIndex X X x y)).hom.f r ≫
        ((C.coneCounit.module.toEnrichedFunctor.obj (moduleIndex X X x y)).shiftFunctorObjXIso
          (-n) r (r - n) (by omega)).hom ≫
        (C.coneCounit.valueIso (moduleIndex X X x y)).hom.f (r - n) ≫
        (CochainComplex.mappingCone.fst (moduleComponent EF.counit.map (moduleIndex X X x y))).val.v
          (r - n) (r + 1 - n) (by omega) ≫
        (moduleComponent K.projectionB (moduleIndex X X x y)).f (r + 1 - n)) := by
  intro O
  exact ⟨O.dualB_eq_negated, O.fibreB_eq⟩
