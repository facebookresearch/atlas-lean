/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.CyclicAlgebraChart

open MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

universe u

-- A cyclic pair comes from multiplication by generators, and the recovered
-- multiplication matrices agree in every entry with the original data.
example {R : Type u} [CommRing R] {n : ℕ} (t : MatrixTriple R n) (ht : t.Cyclic)
    (hc : Commute t.X t.Y) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B)
      (b : B ≃ₗ[R] (Fin n → R)) (x y : B),
      Algebra.adjoin R ({x, y} : Set B) = ⊤ ∧ t = MatrixTriple.ofFrame b x y := by
  obtain ⟨B, hB, hR, b, x, y, h⟩ := ht.exists_representation hc
  exact ⟨B, hB, hR, b, x, y, h.adjoin_eq_top ht, h.unique (MatrixTriple.represents_ofFrame b x y)⟩
