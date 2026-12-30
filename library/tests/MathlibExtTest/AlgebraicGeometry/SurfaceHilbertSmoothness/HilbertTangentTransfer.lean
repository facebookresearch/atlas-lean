/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.HilbertTangentTransfer

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

universe u

example {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [Algebra k A]
    {n : ℕ} {X : Over (Spec (.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 2 X.hom]
    (M : HilbertPointsModel X n) (proj : IsProjective X)
    (j : testSpec k A ⟶ M.H) [IsOpenImmersion j.left] (a : A →ₐ[k] k) :
    Module.finrank k (Algebra.PointDerivations k A a k) = 2 * n := by
  obtain ⟨c⟩ := M.nonempty_surfaceChart proj (testMap a ≫ j)
  exact c.finrank_pointDerivations
