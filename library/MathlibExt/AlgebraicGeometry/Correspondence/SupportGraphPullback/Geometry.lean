/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.DrinfeldBasis

/-!
# The support fiber product as the intersection of two graphs

For two support maps `a : V ⟶ Y` and `b : W ⟶ Y` over `S`, the two composites
`V ×_S W ⟶ Y` have graphs in `(V ×_S W) ×_S Y`. The pullback of these two graph
morphisms is isomorphic to `V ×_Y W`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

variable {S V W Y : Scheme.{u}}

/-- The product of the two support schemes over the base. -/
abbrev supportProductScheme (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) : Scheme.{u} :=
  pullback (a ≫ p) (b ≫ p)

/-- The base map of the support product. -/
abbrev supportProductBase (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :=
  pullback.fst (a ≫ p) (b ≫ p) ≫ (a ≫ p)

/-- The left map of the support product to the common target. -/
abbrev supportProductLeftTarget (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :=
  pullback.fst (a ≫ p) (b ≫ p) ≫ a

/-- The right map of the support product to the common target. -/
abbrev supportProductRightTarget (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :=
  pullback.snd (a ≫ p) (b ≫ p) ≫ b

theorem supportProductLeftTarget_base (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    supportProductLeftTarget a b p ≫ p = supportProductBase a b p :=
  Category.assoc _ _ _

theorem supportProductRightTarget_base (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    supportProductRightTarget a b p ≫ p = supportProductBase a b p := by
  exact (Category.assoc _ _ _).trans pullback.condition.symm

/-- The ambient scheme for the two support graphs. -/
abbrev supportGraphAmbientScheme (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) : Scheme.{u} :=
  pullback (supportProductBase a b p) p

/-- The graph of the left map of the support product to the common target. -/
def supportProductLeftGraph (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    supportProductScheme a b p ⟶ supportGraphAmbientScheme a b p :=
  graphOver p (supportProductLeftTarget a b p) (supportProductLeftTarget_base a b p) ≫
    (pullbackSymmetry p (supportProductBase a b p)).hom

/-- The graph of the right map of the support product to the common target. -/
def supportProductRightGraph (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    supportProductScheme a b p ⟶ supportGraphAmbientScheme a b p :=
  graphOver p (supportProductRightTarget a b p) (supportProductRightTarget_base a b p) ≫
    (pullbackSymmetry p (supportProductBase a b p)).hom

@[reassoc (attr := simp)]
theorem supportProductLeftGraph_fst (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    supportProductLeftGraph a b p ≫ pullback.fst (supportProductBase a b p) p =
      𝟙 (supportProductScheme a b p) := by
  rw [supportProductLeftGraph, Category.assoc, pullbackSymmetry_hom_comp_fst, graphOver_snd]

@[reassoc (attr := simp)]
theorem supportProductRightGraph_fst (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    supportProductRightGraph a b p ≫ pullback.fst (supportProductBase a b p) p =
      𝟙 (supportProductScheme a b p) := by
  rw [supportProductRightGraph, Category.assoc, pullbackSymmetry_hom_comp_fst, graphOver_snd]

@[reassoc (attr := simp)]
theorem supportProductLeftGraph_snd (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    supportProductLeftGraph a b p ≫ pullback.snd (supportProductBase a b p) p =
      supportProductLeftTarget a b p := by
  rw [supportProductLeftGraph, Category.assoc, pullbackSymmetry_hom_comp_snd, graphOver_fst]

@[reassoc (attr := simp)]
theorem supportProductRightGraph_snd (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    supportProductRightGraph a b p ≫ pullback.snd (supportProductBase a b p) p =
      supportProductRightTarget a b p := by
  rw [supportProductRightGraph, Category.assoc, pullbackSymmetry_hom_comp_snd, graphOver_fst]

/-- The map from the support intersection to the support product. -/
def supportIntersectionToProduct (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    pullback a b ⟶ supportProductScheme a b p :=
  pullback.lift (pullback.fst a b) (pullback.snd a b)
    (by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f : pullback a b ⟶ Y => f ≫ p) pullback.condition).trans
          (Category.assoc _ _ _)))

@[reassoc (attr := simp)]
theorem supportIntersectionToProduct_fst (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    supportIntersectionToProduct a b p ≫ pullback.fst (a ≫ p) (b ≫ p) =
      pullback.fst a b :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem supportIntersectionToProduct_snd (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    supportIntersectionToProduct a b p ≫ pullback.snd (a ≫ p) (b ≫ p) =
      pullback.snd a b :=
  pullback.lift_snd _ _ _

/-- The two graph maps agree on the support intersection. -/
theorem supportIntersectionToProduct_graph_eq
    (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    supportIntersectionToProduct a b p ≫ supportProductLeftGraph a b p =
      supportIntersectionToProduct a b p ≫ supportProductRightGraph a b p := by
  apply pullback.hom_ext
  · simp only [Category.assoc, supportProductLeftGraph_fst,
      supportProductRightGraph_fst, Category.comp_id]
  · simp only [Category.assoc, supportProductLeftGraph_snd, supportProductRightGraph_snd]
    simpa only [supportProductLeftTarget, supportProductRightTarget, ← Category.assoc,
      supportIntersectionToProduct_fst, supportIntersectionToProduct_snd] using
      (show pullback.fst a b ≫ a = pullback.snd a b ≫ b from pullback.condition)

/-- The scheme-theoretic intersection of the two support graphs. -/
abbrev supportGraphIntersectionScheme (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) : Scheme.{u} :=
  pullback (supportProductLeftGraph a b p) (supportProductRightGraph a b p)

/-- The map from the support intersection to the pullback of the two graphs. -/
def supportIntersectionToGraphPullback (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    pullback a b ⟶ supportGraphIntersectionScheme a b p :=
  pullback.lift (supportIntersectionToProduct a b p) (supportIntersectionToProduct a b p)
    (supportIntersectionToProduct_graph_eq a b p)

@[reassoc (attr := simp)]
theorem supportIntersectionToGraphPullback_fst (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    supportIntersectionToGraphPullback a b p ≫
      pullback.fst (supportProductLeftGraph a b p) (supportProductRightGraph a b p) =
        supportIntersectionToProduct a b p :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem supportIntersectionToGraphPullback_snd (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    supportIntersectionToGraphPullback a b p ≫
      pullback.snd (supportProductLeftGraph a b p) (supportProductRightGraph a b p) =
        supportIntersectionToProduct a b p :=
  pullback.lift_snd _ _ _

/-- The two projections of the graph pullback to the support product are equal. -/
theorem supportGraphIntersection_fst_eq_snd (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    pullback.fst (supportProductLeftGraph a b p) (supportProductRightGraph a b p) =
      pullback.snd (supportProductLeftGraph a b p) (supportProductRightGraph a b p) := by
  have h := congrArg (fun f : supportGraphIntersectionScheme a b p ⟶
      supportGraphAmbientScheme a b p => f ≫ pullback.fst (supportProductBase a b p) p)
    (show pullback.fst _ _ ≫ supportProductLeftGraph a b p =
      pullback.snd _ _ ≫ supportProductRightGraph a b p from pullback.condition)
  simpa only [Category.assoc, supportProductLeftGraph_fst,
    supportProductRightGraph_fst, Category.comp_id] using h

theorem supportGraphPullbackToIntersection_condition
    (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    (pullback.fst (supportProductLeftGraph a b p) (supportProductRightGraph a b p) ≫
        pullback.fst (a ≫ p) (b ≫ p)) ≫ a =
      (pullback.snd (supportProductLeftGraph a b p) (supportProductRightGraph a b p) ≫
        pullback.snd (a ≫ p) (b ≫ p)) ≫ b := by
  have h := congrArg (fun f : supportGraphIntersectionScheme a b p ⟶
      supportGraphAmbientScheme a b p => f ≫ pullback.snd (supportProductBase a b p) p)
    (show pullback.fst _ _ ≫ supportProductLeftGraph a b p =
      pullback.snd _ _ ≫ supportProductRightGraph a b p from pullback.condition)
  simpa only [Category.assoc, supportProductLeftGraph_snd, supportProductRightGraph_snd,
    supportProductLeftTarget, supportProductRightTarget] using h

/-- The map from the pullback of the two graphs to the support intersection. -/
def supportGraphPullbackToIntersection (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    supportGraphIntersectionScheme a b p ⟶ pullback a b :=
  pullback.lift
    (pullback.fst (supportProductLeftGraph a b p) (supportProductRightGraph a b p) ≫
      pullback.fst (a ≫ p) (b ≫ p))
    (pullback.snd (supportProductLeftGraph a b p) (supportProductRightGraph a b p) ≫
      pullback.snd (a ≫ p) (b ≫ p))
    (supportGraphPullbackToIntersection_condition a b p)

@[reassoc (attr := simp)]
theorem supportGraphPullbackToIntersection_fst (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    supportGraphPullbackToIntersection a b p ≫ pullback.fst a b =
      pullback.fst (supportProductLeftGraph a b p) (supportProductRightGraph a b p) ≫
        pullback.fst (a ≫ p) (b ≫ p) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem supportGraphPullbackToIntersection_snd (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    supportGraphPullbackToIntersection a b p ≫ pullback.snd a b =
      pullback.snd (supportProductLeftGraph a b p) (supportProductRightGraph a b p) ≫
        pullback.snd (a ≫ p) (b ≫ p) :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem supportGraphPullbackToIntersection_product
    (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    supportGraphPullbackToIntersection a b p ≫ supportIntersectionToProduct a b p =
      pullback.fst (supportProductLeftGraph a b p) (supportProductRightGraph a b p) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, supportIntersectionToProduct_fst,
      supportGraphPullbackToIntersection_fst]
  · simp only [Category.assoc, supportIntersectionToProduct_snd,
      supportGraphPullbackToIntersection_snd]
    rw [supportGraphIntersection_fst_eq_snd]

/-- The support intersection is isomorphic to the pullback of the two graphs. -/
def supportGraphIntersectionIso (a : V ⟶ Y) (b : W ⟶ Y) (p : Y ⟶ S) :
    pullback a b ≅ supportGraphIntersectionScheme a b p where
  hom := supportIntersectionToGraphPullback a b p
  inv := supportGraphPullbackToIntersection a b p
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, supportGraphPullbackToIntersection_fst, ← Category.assoc,
        supportIntersectionToGraphPullback_fst, supportIntersectionToProduct_fst, Category.id_comp]
    · rw [Category.assoc, supportGraphPullbackToIntersection_snd, ← Category.assoc,
        supportIntersectionToGraphPullback_snd, supportIntersectionToProduct_snd, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, supportIntersectionToGraphPullback_fst,
        supportGraphPullbackToIntersection_product, Category.id_comp]
    · simp only [Category.assoc, supportIntersectionToGraphPullback_snd,
        supportGraphPullbackToIntersection_product, Category.id_comp]
      exact supportGraphIntersection_fst_eq_snd a b p

end AlgebraicGeometry
