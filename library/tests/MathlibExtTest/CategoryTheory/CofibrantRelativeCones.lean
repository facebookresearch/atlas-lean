/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.CategoryTheory.CofibrantRelativeCones

/-!
# The shifted counit cone and the inclusion into the dual cone
-/

open CategoryTheory Opposite CochainComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGRelativeCalabiYauModels
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u

variable {k : Type u} [Field k] {A B : DGCat k} {S : NegativeTraceSystem k} {f : A ⟶ B}
  {DA : CYCategoryData S A} {DB : CYCategoryData S B} (F : RelativeCYContext S f DA DB) (n : ℤ)

example : ∃ X : DGDerivedModules k (enveloping B B), ∀ x : (enveloping B B)ᵒᵖ,
    Nonempty (X.obj.toEnrichedFunctor.obj x ≅
      (mappingCone (moduleComponent F.counit.map x))⟦-n⟧) := by
  let D := relative_cy_cone_context k A B S f DA DB F n
  exact ⟨⟨D.leftShift.module, D.leftShift.cofibrant⟩, fun x =>
    ⟨D.leftShift.valueIso x ≪≫
      (CategoryTheory.shiftFunctor (Cochains k) (-n)).mapIso (D.coneCounit.valueIso x)⟩⟩

example (x : (enveloping B B)ᵒᵖ) (i : ℤ) :
    let D := (relative_cy_cone_context k A B S f DA DB F n).coneDual
    (moduleComponent D.inclusion x).f i ≫ (D.valueIso x).hom.f i =
      (mappingCone.inr (moduleComponent F.dualCounit.map x)).f i :=
  (relative_cy_cone_context k A B S f DA DB F n).coneDual.inclusion_eq x i
