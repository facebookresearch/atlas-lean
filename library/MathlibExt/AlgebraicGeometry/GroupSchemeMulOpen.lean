/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import MathlibExt.AlgebraicGeometry.GroupSchemeTranslates

/-!
# Multiplication on a group scheme over a field is open

* `AlgebraicGeometry.isOpenMap_mul_of_grpObj`: for a group scheme `G` over a ring `k` whose
  structure morphism `G ⟶ Spec k` is universally open, the multiplication `G ×_k G ⟶ G` is an
  open map. Over a field `k` the structure morphism is always universally open, which gives the
  Stacks project, Groupoid Schemes, Lemma 39.7.1 (Tag 047K) as a special case.

The proof is the one of the Stacks project: the shearing automorphism `(g, g') ↦ (g, g * g')` of
`G ×_k G` over `G` carries the multiplication to the second projection `G ×_k G ⟶ G`, which is
open, being a base change of the universally open structure morphism `G ⟶ Spec k`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] {G : Scheme.{u}} (f : G ⟶ Spec (.of k)) [UniversallyOpen f]
  [GrpObj (Over.mk f)]

/-- **Multiplication on a group scheme over a field is open.** Let `G` be a group scheme over a
ring `k` (`f : G ⟶ Spec k` with a group object structure on `Over.mk f`) whose structure morphism
`f` is universally open. Then the multiplication `G ×_k G ⟶ G` is an open map of the underlying
topological spaces. Over a field `k`, `f` is always universally open, so this holds for every group
scheme over a field (the Stacks project, Groupoid Schemes, Lemma 39.7.1, Tag 047K), as a special
case. -/
theorem isOpenMap_mul_of_grpObj : IsOpenMap (μ[Over.mk f]).left.base := by
  have key : μ[Over.mk f] = (GrpObj.shearIso (𝟙 (Over.mk f))).hom ≫ snd _ _ := by
    rw [GrpObj.shearIso_hom, lift_snd, Category.comp_id, lift_fst_snd, Category.id_comp]
  rw [key, Over.comp_left, Over.snd_left]
  have : UniversallyOpen (Over.mk f).hom := ‹UniversallyOpen f›
  exact (Scheme.Hom.isOpenMap (pullback.snd (Over.mk f).hom (Over.mk f).hom)).comp
    (GrpObj.shearIso (𝟙 (Over.mk f))).hom.left.isOpenEmbedding.isOpenMap

end AlgebraicGeometry
