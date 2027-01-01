/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.AffineFamilyMaps

open AlgebraicGeometry CategoryTheory
open MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

universe u

-- An algebra homomorphism preserving both structures is enough for equality,
-- without a separate assumption that the map is an isomorphism.
example {k A R B B' : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] [CommRing B] [Algebra R B] [Algebra k B]
    [CommRing B'] [Algebra R B'] [Algebra k B'] {X : Over (Spec (.of k))} {n : ℕ}
    (M : HilbertPointsModel X n) (j : Spec (.of A) ⟶ X.left)
    (f f' : testSpec k R ⟶ M.H) (a : A →ₐ[k] B) (a' : A →ₐ[k] B')
    (h : Realizes M j f a) (h' : Realizes M j f' a')
    (g : B →ₐ[R] B') (hg : ∀ x, g (a x) = a' x) : f = f' := by
  simpa only [testMap_id, Category.id_comp] using
    h.comp_eq h' (AlgHom.id k R) g.toRingHom g.commutes hg
