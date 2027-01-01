/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.ArtinHilbertMaps

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

universe u

variable {k : Type u} [Field k] {X S T : Over (Spec (.of k))} {n : ℕ}

-- Realize base change along any parameter map without choosing a presentation of the fibre.
example (M : HilbertPointsModel X n) (G : PointSubscheme X T n) (g : S ⟶ T) :
    ∃ (F : PointSubscheme X S n) (a : F.Z ⟶ G.Z),
      IsPullback a F.projection G.projection g.left ∧ a ≫ G.ambient = F.ambient := by
  obtain ⟨F, hF⟩ := M.classify_surjective S (g ≫ M.classify G)
  exact ⟨F, (M.classify_eq_comp_iff F G g).mp hF⟩
