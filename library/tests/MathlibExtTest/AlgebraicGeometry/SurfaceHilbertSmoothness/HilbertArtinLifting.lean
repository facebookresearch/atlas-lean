/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.HilbertArtinLifting

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

universe u

-- The infinitesimal criterion applies to square-zero kernels of any dimension.
example {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 2 X.hom]
    {n : ℕ} (M : HilbertPointsModel X n) (proj : IsProjective X)
    {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [Module.Finite k R] [IsLocalRing R] [Module.Finite k S] [IsLocalRing S]
    (r : R →ₐ[k] S) (hr : Function.Surjective r) (hn : ∀ z, r z = 0 → z ^ 2 = 0)
    (f : testSpec k S ⟶ M.H) : ∃ g : testSpec k R ⟶ M.H, testMap r ≫ g = f :=
  M.lift_artin proj r hr (fun z hz ↦ ⟨2, hn z hz⟩) f
