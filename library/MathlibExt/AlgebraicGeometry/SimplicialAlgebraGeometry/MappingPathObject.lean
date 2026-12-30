/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPathSections

/-!
# The simplicial mapping path algebra

Restriction of the compatible families gives a simplicial commutative algebra.
-/

@[expose] public noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPath

open CategoryTheory SimplexCategory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open scoped Simplicial

variable {k : Type u} [CommRing k] {A B : SAlg k} (f : A ⟶ B)

/-- The mapping path algebra of a map of simplicial commutative algebras. -/
def obj : SAlg k where
  obj n := CommAlgCat.of k (sections f n)
  map θ := CommAlgCat.ofHom (restrict f θ)
  map_id n := by
    apply CommAlgCat.hom_ext
    ext1 z
    apply Subtype.ext
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (A.map_id n) z.1.1
    · funext m g t
      exact congrArg (fun h => z.1.2 m h t) (Category.id_comp g)
  map_comp θ η := by
    apply CommAlgCat.hom_ext
    ext1 z
    apply Subtype.ext
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (A.map_comp θ η) z.1.1
    · funext m g t
      exact congrArg (fun h => z.1.2 m h t) (Category.assoc θ η g)

end MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPath
