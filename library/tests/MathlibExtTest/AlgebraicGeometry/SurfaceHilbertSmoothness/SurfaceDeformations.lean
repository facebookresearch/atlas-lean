/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.SurfaceDeformations

open AlgebraicGeometry CategoryTheory MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

universe u

-- At a fixed test, equality of the triples detects equality of both the
-- underlying deformations and the frame matrices.
example {k R : Type u} [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [Module.Finite k R] {X : Over (Spec (.of k))} {n : ℕ}
    {M : HilbertPointsModel X n} {h : testSpec k k ⟶ M.H} {c : SurfaceChart M h}
    {p : R →ₐ[k] k} {f f' : testSpec k R ⟶ M.H} {T T' : Matrix (Fin n) (Fin n) R}
    {t : MatrixTriple R n} (u : c.Witness p f T t) (v : c.Witness p f' T' t) :
    f = f' ∧ T = T' := by
  have he := u.map_forward v (AlgHom.id k R) rfl rfl
  rw [testMap_id, Category.id_comp] at he
  exact he
