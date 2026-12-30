/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedStackFibreModels
import MathlibExt.AlgebraicTopology.SimplicialSet.RealizationProduct.ProductMaps
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
# Products of derived stacks

Fix a commutative ring `k` and an algebra replacement functor `Q` over `k`. For two derived
stacks `F G : DerivedStack Q`, `derived_stack_product` gives a derived-stack structure on
the literal binary product `F.functor ⨯ G.functor` in the prestack functor category.

## References

* [B. Toën and G. Vezzosi, *Homotopical Algebraic Geometry II: Geometric Stacks and
  Applications* (Part 2)][toenVezzosiHAGII] (not read; unverified).
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedEtaleStackModels
open MathlibExt.AlgebraicGeometry.DerivedStackFibreModels

universe u

variable {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}

private theorem prodFibrant (F G : DerivedStack Q) :
    IsInjectivelyFibrant (F.functor ⨯ G.functor) := by
  intro A B i hi a
  obtain ⟨b, hb⟩ := F.fibrant A B i hi (a ≫ prod.fst)
  obtain ⟨c, hc⟩ := G.fibrant A B i hi (a ≫ prod.snd)
  exact ⟨prod.lift b c, prod.hom_ext (by simpa using hb) (by simpa using hc)⟩

open HomotopicalAlgebra SSet.modelCategoryQuillen in
private theorem prodKan (F G : DerivedStack Q) (A : SAlg k) :
    SSet.KanComplex ((F.functor ⨯ G.functor).obj A) := by
  let stability : (fibrations SSet.{u + 1}).IsStableUnderBaseChange := by
    rw [fibrations_eq]
    infer_instance
  have hF := F.kan A
  have hG := G.kan A
  let E := (evaluation (SAlg k) SSet.{u + 1}).obj A
  have hPair : SSet.KanComplex (E.obj F.functor ⨯ E.obj G.functor) :=
    isFibrant_of_fibration (prod.fst : F.functor.obj A ⨯ G.functor.obj A ⟶ _)
  exact isFibrant_of_fibration (prodComparison E F.functor G.functor)

open CartesianMonoidalCategory in
private def pairSimplex (X F G : Prestack k) (n : SimplexCategoryᵒᵖ)
    (a : (mapping k X F).obj n) (b : (mapping k X G).obj n) :
    (mapping k X (F ⊗ G)).obj n where
  app m t := lift (a.app m t) (b.app m t)
  naturality {m r} f t := by
    change _ ≫ lift _ _ = lift _ _ ≫ (F.flip.map f ⊗ₘ G.flip.map f)
    apply CartesianMonoidalCategory.hom_ext
    · simpa [toSimplicial, Category.assoc, lift_fst, lift_fst_assoc] using a.naturality f t
    · simpa [toSimplicial, Category.assoc, lift_snd, lift_snd_assoc] using b.naturality f t

open CartesianMonoidalCategory in
private def splitMapping (X F G : Prestack k) :
    mapping k X (F ⊗ G) ≅ mapping k X F ⊗ mapping k X G :=
  NatIso.ofComponents (fun n => Equiv.toIso {
    toFun a := (((mappingBifunctor k).obj (op X) |>.map (fst F G)).app n a,
      ((mappingBifunctor k).obj (op X) |>.map (snd F G)).app n a)
    invFun ab := pairSimplex X F G n ab.1 ab.2
    left_inv a := by
      apply Functor.functorHom_ext
      intro m t
      apply CartesianMonoidalCategory.hom_ext (X := F.flip.obj m) (Y := G.flip.obj m)
      · exact lift_fst _ _
      · exact lift_snd _ _
    right_inv ab := by
      apply Prod.ext <;> apply Functor.functorHom_ext <;> intro m t
      · exact lift_fst _ _
      · exact lift_snd _ _ }) (by intros; rfl)

/-- Establish the stack laws of the literal native product. -/
def derived_stack_product (k : Type u) [CommRing k]
    (Q : AlgebraReplacementFunctor k) (F G : DerivedStack Q) : ProductStackModel F G := by
  let E : F.functor ⨯ G.functor ≅ F.functor ⊗ G.functor :=
    ((CartesianMonoidalCategory.tensorLeftIsoProd F.functor).app G.functor).symm
  refine ⟨{ functor := F.functor ⨯ G.functor, kan := prodKan F G, map_weak := ?_,
            fibrant := prodFibrant F G, hyperdescent := ?_ }, rfl⟩
  · intro A B f hf
    exact SSet.weakEquivalence_of_iso_square _ _ (E.app A) (E.app B) (E.hom.naturality f)
      (SSet.weakEquivalence_tensorHom (F.map_weak f hf) (G.map_weak f hf))
  · intro U V f hf
    let a := (mappingBifunctor k).map f.op
    apply SSet.weakEquivalence_of_iso_square _ (a.app (F.functor ⊗ G.functor))
      (((mappingBifunctor k).obj (op V.functor)).mapIso E)
      (((mappingBifunctor k).obj (op U.functor)).mapIso E) (a.naturality E.hom).symm
    apply SSet.weakEquivalence_of_iso_square _ (a.app F.functor ⊗ₘ a.app G.functor)
      (splitMapping V.functor F.functor G.functor) (splitMapping U.functor F.functor G.functor)
    · rfl
    · exact SSet.weakEquivalence_tensorHom (F.hyperdescent U V f hf) (G.hyperdescent U V f hf)

-- Preserve the name of the wanted declaration.
attribute [nolint defsWithUnderscore] derived_stack_product
