/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.ConormalMap

/-!
# Applying the stalk quotient construction

Extract the map to the reduction ideal from an actual conormal
extension and check surjectivity of all its stalk maps.
-/

open CategoryTheory AlgebraicGeometry Scheme.Modules
open MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

example {X Y : Scheme} (i : X ⟶ Y) [IsClosedImmersion i] (N : ConormalExtension i) :
    letI := N.neighborhood.closed_reduction
    ∃ l : N.bundle ⟶ idealModule N.neighborhood.reduction,
      ∀ s, Function.Surjective ((stalk s).map l) := by
  obtain ⟨N, L, _, _, u⟩ := N
  cases N with
  | mk S j r h e hs =>
    subst i
    have ht (x : X) : RingHom.ker (j.stalkMap (r x)).hom =
        RingHom.ker ((r ≫ j).stalkMap x).hom ^ 2 := by
      have he := hs x
      erw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
        Category.id_comp] at he
      exact he
    obtain ⟨l, hl⟩ := exists_conormal_map r j ht h L u
    refine ⟨l, fun s => ?_⟩
    obtain ⟨x, rfl⟩ := h s
    exact (hl x).1
