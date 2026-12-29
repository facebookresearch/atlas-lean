/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.ChainCriterion

/-!
# Negative cochain degrees

Check the map at degree minus two and vanishing of the extended
differential out of that degree for a complex with zero differential.
-/

open CategoryTheory AlgebraicGeometry ComplexShape
open MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

variable {Y : Scheme} (P W : ChainComplex Y.Modules ℕ)

example (π : ∀ n, P.X n ⟶ W.X n) (h : embeddingDownNat.f 2 = -2) :
    ∃ g : ∀ j, (P.extend embeddingDownNat).X j ⟶ (W.extend embeddingDownNat).X j,
      g (-2) = (P.extendXIso embeddingDownNat h).hom ≫ π 2 ≫
        (W.extendXIso embeddingDownNat h).inv := by
  obtain ⟨g, hg⟩ := exists_extend_graded P W π
  exact ⟨g, hg 2 _ h⟩

example (h : ∀ n, P.d (n + 1) n = 0) :
    (P.extend embeddingDownNat).d (-2) (-1) = 0 :=
  map_extend_d_zero (𝟭 Y.Modules) P h _ _
