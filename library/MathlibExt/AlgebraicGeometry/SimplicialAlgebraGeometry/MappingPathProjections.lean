/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPathObject

/-!
# Projections of the mapping path algebra

The source projection is split by constant paths. Evaluation at the other end maps to the
target algebra.
-/

@[expose] public noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPath

open CategoryTheory SimplexCategory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open scoped Simplicial

variable {k : Type u} [CommRing k] {A B : SAlg k} (f : A ⟶ B)

/-- Forget the path and retain the source simplex. -/
def down : obj f ⟶ A where
  app n := CommAlgCat.ofHom (src f (n := n))
  naturality _ _ _ := rfl

/-- Evaluation at the terminal vertex of the interval. -/
def finish : obj f ⟶ B where
  app n := CommAlgCat.ofHom (sample f n (𝟙 n) (endpoint n 1))
  naturality n m θ := by
    apply CommAlgCat.hom_ext
    ext1 z
    change z.1.2 m (θ ≫ 𝟙 _) _ = (B.map θ).hom (z.1.2 _ _ _)
    rw [z.2.1, Category.id_comp, Category.comp_id]
    rfl

/-- The degreewise algebra map inserting the stationary path at the image of a simplex. -/
def stationaryAt (n : SimplexCategoryᵒᵖ) : A.obj n →ₐ[k] sections f n := by
  refine ((AlgHom.id _ _).prod (AlgHom.pi fun m => AlgHom.pi fun g =>
    AlgHom.pi fun _ => (B.map g).hom.comp (f.app n).hom)).codRestrict _ ?_
  intro a
  constructor
  · intro m l g h t
    exact (ConcreteCategory.congr_hom (B.map_comp g h) ((f.app n).hom a)).symm
  · intro m g
    rfl

/-- Insert the constant path at the image of a source simplex. -/
def stationary : A ⟶ obj f where
  app n := CommAlgCat.ofHom (stationaryAt f n)
  naturality n m θ := by
    apply CommAlgCat.hom_ext
    ext1 z
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext l g t
    change (B.map g).hom ((f.app m).hom ((A.map θ).hom z)) = (B.map (θ ≫ g)).hom ((f.app n).hom z)
    rw [B.map_comp]
    exact congrArg (B.map g).hom (ConcreteCategory.congr_hom (f.naturality θ) z)

end MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPath
