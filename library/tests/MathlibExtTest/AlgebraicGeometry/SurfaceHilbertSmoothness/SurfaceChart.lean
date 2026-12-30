/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.SurfaceChart

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

universe u

-- Keep the basis functions fixed over a finite local deformation, including
-- one with nontrivial nilpotents in the base.
example {k R : Type u} [Field k] [CommRing R] [Algebra k R] [Module.Finite k R]
    [IsLocalRing R] {X : Over (Spec (.of k))} {n : ℕ} {M : HilbertPointsModel X n}
    {h : testSpec k k ⟶ M.H} (c : SurfaceChart M h) (p : R →ₐ[k] k)
    (f : testSpec k R ⟶ M.H) (hf : testMap p ≫ f = h) :
    ∃ t : MatrixTriple R n, Commute t.X t.Y ∧ t.Cyclic ∧ t.map p.toRingHom = c.triple := by
  obtain ⟨t, ⟨u⟩⟩ := c.exists_triple p f hf 1 (map_one _)
  exact ⟨t, u.represents.commute, t.cyclic_of_residue p (u.map_eq.symm ▸ c.cyclic), u.map_eq⟩
