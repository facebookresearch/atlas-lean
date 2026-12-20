/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarRowFamilies

/-!
# Reindexing arbitrary coprime exact-row families

Precomposition keeps the original pointwise sections and retractions.
The native family splitting therefore agrees with its image under the native
additive precomposition functor. Every indexing category remains arbitrary.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v w w' z z'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {J : Type w} [Category.{w'} J] {I : Type z} [Category.{z'} I]
variable (F : J ⥤ ShortComplex C) (hF : ∀ j, (F.obj j).ShortExact)
variable (n m a b : ℤ)
variable (hn : ∀ j, n • 𝟙 (F.obj j).X₁ = 0) (hm : ∀ j, m • 𝟙 (F.obj j).X₃ = 0)
variable (L : I ⥤ J)

/-- The computed section of every reindexed row is its original component. -/
theorem coprimeScalarSectionNatTrans_reindex (hbez : a * n + b * m = 1) :
    coprimeScalarSectionNatTrans (L ⋙ F) (fun i => hF (L.obj i)) n m a b
        (fun i => hn (L.obj i)) (fun i => hm (L.obj i)) hbez =
      whiskerLeft L (coprimeScalarSectionNatTrans F hF n m a b hn hm hbez) := by
  apply NatTrans.ext
  funext i
  rfl

/-- The computed retraction of every reindexed row is its original component. -/
theorem coprimeScalarRetractionNatTrans_reindex (hbez : a * n + b * m = 1) :
    coprimeScalarRetractionNatTrans (L ⋙ F) (fun i => hF (L.obj i)) n m a b
        (fun i => hn (L.obj i)) (fun i => hm (L.obj i)) hbez =
      whiskerLeft L (coprimeScalarRetractionNatTrans F hF n m a b hn hm hbez) := by
  apply NatTrans.ext
  funext i
  rfl

/-- The actual whole-family splitting is retained by native additive precomposition. -/
theorem coprimeScalarFamilySplitting_reindex (hbez : a * n + b * m = 1) :
    coprimeScalarFamilySplitting (L ⋙ F) (fun i => hF (L.obj i)) n m a b
        (fun i => hn (L.obj i)) (fun i => hm (L.obj i)) hbez =
      (coprimeScalarFamilySplitting F hF n m a b hn hm hbez).map
        ((whiskeringLeft I J C).obj L) := by
  apply Splitting.ext_r
  apply NatTrans.ext
  funext i
  rfl

end CategoryTheory.ShortComplex
