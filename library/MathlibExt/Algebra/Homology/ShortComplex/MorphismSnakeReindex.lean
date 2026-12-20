/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.MorphismSnakeFamily

/-!
# Reindexing arbitrary row-defect diagrams

Reindexing the original row-morphism diagram gives exactly the native Snake
inputs and sequence maps obtained by reindexing its defect diagram. The
connecting maps and their exactness retain the original objectwise values.
Both indexing categories have independent object and morphism universes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v uJ vJ uK vK

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {J : Type uJ} [Category.{vJ} J] {K : Type uK} [Category.{vK} K]
variable (F : J ⥤ Arrow (ShortComplex C))
variable (hS : ∀ j, (F.obj j).left.Exact) (hT : ∀ j, (F.obj j).right.Exact)
variable (hE : ∀ j, Epi ((F.obj j).left.g)) (hM : ∀ j, Mono ((F.obj j).right.f))
variable (r : K ⥤ J)

/-- Reindexing preserves the actual native Snake input at each object. -/
theorem morphismSnakeFamilyInput_reindex (k : K) :
    morphismSnakeFamilyInput (r ⋙ F) (fun k => hS (r.obj k))
        (fun k => hT (r.obj k)) (fun k => hE (r.obj k)) (fun k => hM (r.obj k)) k =
      morphismSnakeFamilyInput F hS hT hE hM (r.obj k) := rfl

/-- Reindexing preserves the original native Snake map at every indexing arrow. -/
theorem morphismSnakeFamilyMap_reindex {k l : K} (a : k ⟶ l) :
    morphismSnakeFamilyMap (r ⋙ F) (fun k => hS (r.obj k))
        (fun k => hT (r.obj k)) (fun k => hE (r.obj k)) (fun k => hM (r.obj k)) a =
      morphismSnakeFamilyMap F hS hT hE hM (r.map a) := rfl

/-- The entire Snake-input functor commutes with arbitrary reindexing. -/
theorem morphismSnakeFamilyFunctor_reindex :
    morphismSnakeFamilyFunctor (r ⋙ F) (fun k => hS (r.obj k))
        (fun k => hT (r.obj k)) (fun k => hE (r.obj k)) (fun k => hM (r.obj k)) =
      r ⋙ morphismSnakeFamilyFunctor F hS hT hE hM := rfl

/-- The six-term exact-sequence functor commutes with arbitrary reindexing. -/
theorem morphismSnakeFamilySequenceFunctor_reindex :
    morphismSnakeFamilySequenceFunctor (r ⋙ F) (fun k => hS (r.obj k))
        (fun k => hT (r.obj k)) (fun k => hE (r.obj k)) (fun k => hM (r.obj k)) =
      r ⋙ morphismSnakeFamilySequenceFunctor F hS hT hE hM := rfl

/-- The canonical reindexing isomorphism retains the same six actual sequence terms. -/
def morphismSnakeFamilySequenceReindexIso :
    morphismSnakeFamilySequenceFunctor (r ⋙ F) (fun k => hS (r.obj k))
        (fun k => hT (r.obj k)) (fun k => hE (r.obj k)) (fun k => hM (r.obj k)) ≅
      r ⋙ morphismSnakeFamilySequenceFunctor F hS hT hE hM :=
  eqToIso (morphismSnakeFamilySequenceFunctor_reindex F hS hT hE hM r)

/-- The connecting component after reindexing is the original connecting component. -/
theorem morphismSnakeFamilyδ_reindex_app (k : K) :
    (morphismSnakeFamilyδ (r ⋙ F) (fun k => hS (r.obj k))
        (fun k => hT (r.obj k)) (fun k => hE (r.obj k)) (fun k => hM (r.obj k))).app k =
      (morphismSnakeFamilyδ F hS hT hE hM).app (r.obj k) := rfl

/-- The reindexed actual six-term sequence is exact at every object. -/
theorem morphismSnakeFamilySequence_reindex_exact (k : K) :
    ((morphismSnakeFamilySequenceFunctor (r ⋙ F) (fun k => hS (r.obj k))
      (fun k => hT (r.obj k)) (fun k => hE (r.obj k)) (fun k => hM (r.obj k))).obj k).
        Exact :=
  morphismSnakeFamilySequenceFunctor_exact F hS hT hE hM (r.obj k)

end CategoryTheory.ShortComplex
