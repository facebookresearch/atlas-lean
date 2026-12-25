/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Algebra.Homology.Embedding.Restriction
public import Mathlib.Algebra.Homology.SpectralSequence.ComplexShape

/-!
# Restriction to a fixed second coordinate in the first cohomological page
-/

@[expose] public noncomputable section

namespace ComplexShape

/-- The embedding `p ↦ (p, q)` of `up ℤ` into the first-page shape `up' (1, 0)`, for a fixed
second coordinate `q`. -/
noncomputable def firstCoordinateEmbedding (q : ℤ) :
    (ComplexShape.up ℤ).Embedding (ComplexShape.up' ((1 : ℤ), (0 : ℤ))) :=
  ComplexShape.Embedding.mk' (ComplexShape.up ℤ)
    (ComplexShape.up' ((1 : ℤ), (0 : ℤ))) (fun p => (p, q))
    (by intro p r h; exact congrArg Prod.fst h)
    (by
      intro p r
      change (p + 1 = r) ↔ ((p, q) + ((1 : ℤ), (0 : ℤ)) = (r, q))
      constructor
      · intro h
        apply Prod.ext
        · change p + 1 = r
          exact h
        · change q + 0 = q
          exact add_zero q
      · intro h
        have hf := congrArg Prod.fst h
        change p + 1 = r at hf
        exact hf)

instance firstCoordinateEmbedding_isRelIff (q : ℤ) :
    (firstCoordinateEmbedding q).IsRelIff := by
  dsimp only [firstCoordinateEmbedding]
  infer_instance

end ComplexShape
