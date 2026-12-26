/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.ResidueFrames

open MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

universe u

-- Cyclicity of the reduction suffices for the reconstruction over the test algebra.
example {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    {n : ℕ} (p : R →ₐ[k] k) (t : MatrixTriple R n)
    (h : (t.map p.toRingHom).Cyclic) (hc : Commute t.X t.Y) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B)
      (b : B ≃ₗ[R] (Fin n → R)) (x y : B),
      t.Represents b x y ∧ Algebra.adjoin R ({x, y} : Set B) = ⊤ := by
  have ht := t.cyclic_of_residue p h
  obtain ⟨B, hB, hR, b, x, y, h⟩ := ht.exists_representation hc
  exact ⟨B, hB, hR, b, x, y, h, h.adjoin_eq_top ht⟩
