/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.SurfaceGraph

/-! # The degree-three bound and an empty subfamily -/

namespace MathlibExt.Geometry.MotionIncidences

example {S : Finset Line} {k : ℕ} (hk : 0 < k) (hs : S.card ≤ k ^ 2)
    {F : MvPolynomial (Fin 4) ℝ} (hF : F.IsHomogeneous 3) (hf : Irreducible F)
    (h : ∀ L ∈ S, Contains F L) :
    (pairs S (LightMeet S k)).card ≤ 5 * S.card * k :=
  surface_pairs (Finset.Subset.refl S) hk hs hF hf (by decide) h

example (S : Finset Line) : pairs ∅ (LightMeet S 0) = ∅ := by simp [pairs]

end MathlibExt.Geometry.MotionIncidences
