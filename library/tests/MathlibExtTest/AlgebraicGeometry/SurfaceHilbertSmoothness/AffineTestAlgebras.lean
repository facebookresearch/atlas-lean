/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.AffineTestAlgebras

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

universe u

-- Restricting to the closed fibre suffices to test containment in the open.
example {k A R : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] [Module.Finite k R] [IsLocalRing R]
    {H : Over (Spec (.of k))} (j : testSpec k A ⟶ H) [IsOpenImmersion j.left]
    (a : A →ₐ[k] k) (p : R →ₐ[k] k) (f : testSpec k R ⟶ H)
    (h : testMap p ≫ f = testMap a ≫ j) :
    ∃! b : A →ₐ[k] R, testMap b ≫ j = f ∧ p.comp b = a := by
  obtain ⟨b, hb, he⟩ := exists_testMap_of_comp j p f a h
  exact ⟨b, ⟨hb, he⟩, fun c hc ↦ testMap_comp_injective j (hc.1.trans hb.symm)⟩
