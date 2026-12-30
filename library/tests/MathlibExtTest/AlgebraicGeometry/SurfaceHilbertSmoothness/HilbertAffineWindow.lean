/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.HilbertAffineWindow

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

universe u

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    {X : Over (Spec (.of k))} {n : ℕ}

-- A single affine chart gives a quotient at a rational point and a presentation
-- over the local test, even if the closed fibre has nontrivial nilpotents.
example [Infinite k] (M : HilbertPointsModel X n) (hproj : IsProjective X)
    (F : PointSubscheme X (testSpec k k) n) (G : PointSubscheme X (testSpec k R) n)
    (g : testSpec k k ⟶ testSpec k R) [Surjective g.left]
    (he : M.classify F = g ≫ M.classify G) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (j : Spec (.of A) ⟶ X.left)
      (a : AffinePresentation j F), Function.Surjective a.restrict ∧
      Nonempty (AffinePresentation j G) := by
  have : Finite (testSpec k k).left := inferInstanceAs (Finite (PrimeSpectrum k))
  obtain ⟨A, hA, hAk, j, hj, hw, hs⟩ := F.exists_affine_chart hproj
  obtain ⟨a⟩ := F.affinePresentation_nonempty j hw hs
  rw [M.range_ambient_eq F G g he] at hs
  exact ⟨A, hA, hAk, j, a, a.restrict_surjective, G.affinePresentation_nonempty j hw hs⟩
