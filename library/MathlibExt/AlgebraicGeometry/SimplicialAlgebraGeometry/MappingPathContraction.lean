/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPathProjections

/-!
# Contraction of mapping paths

For a map `f` of simplicial commutative algebras, the stationary-path inclusion is a section
of the source projection, and its composite with the endpoint projection is `f`. On the
mapping path algebra, `contract` is directed from `down f ≫ stationary f` to the identity.
-/

public noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPath

open CategoryTheory SimplexCategory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open scoped Simplicial

variable {k : Type u} [CommRing k] {A B : SAlg k} (f : A ⟶ B)

private def shorten (n : SimplexCategoryᵒᵖ) (t : Time n) : sections f n →ₐ[k] sections f n := by
  refine ((src f).prod (AlgHom.pi fun m => AlgHom.pi fun g => AlgHom.pi fun s =>
    sample f m g (cut s (g.unop ≫ t)))).codRestrict _ ?_
  intro z
  constructor
  · intro m l g h s
    exact z.2.1 m l g h (cut s (g.unop ≫ t))
  · intro m g
    change z.1.2 m g (cut (endpoint m 0) _) = _
    rw [cut_first]
    exact z.2.2 ..

/-- A homotopy from the constant-path retraction composite to the identity. -/
def contract : Homotopy (down f ≫ stationary f) (𝟙 (obj f)) where
  app n t := CommAlgCat.ofHom (shorten f n (SSet.stdSimplex.objEquiv t))
  naturality θ t := rfl
  zero n := by
    apply CommAlgCat.hom_ext
    ext1 z
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext m g s
    exact z.2.2 m g
  one n := by
    apply CommAlgCat.hom_ext
    ext1 z
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext m g s
    change z.1.2 m g (cut s (endpoint m 1)) = _
    rw [cut_one]
    rfl

/-- The constant-path inclusion is a section of the source projection. -/
lemma stationary_down : stationary f ≫ down f = 𝟙 A := by
  apply NatTrans.ext
  funext n
  apply CommAlgCat.hom_ext
  exact AlgHom.ext fun _ => rfl

/-- The endpoint of a constant path is the image of the original map. -/
lemma stationary_finish : stationary f ≫ finish f = f := by
  apply NatTrans.ext
  funext n
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact ConcreteCategory.congr_hom (B.map_id n) ((f.app n).hom x)

end MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPath
