/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.SmallExtensionPair
import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.ResidueFrames

open MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

universe u

-- Over a local test ring the lifted triple is cyclic as well.
example {k R S : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [IsLocalRing R]
    [CommRing S] [Algebra k S] {q : R →ₐ[k] S} (e : S →ₐ[k] k)
    (s : SmallExtension q (e.comp q)) {n : ℕ} (t : MatrixTriple S n)
    (ht : Commute t.X t.Y) (hc : (t.map e.toRingHom).Cyclic) :
    ∃ w : MatrixTriple R n, w.map q.toRingHom = t ∧ Commute w.X w.Y ∧ w.Cyclic := by
  obtain ⟨w, hw, h⟩ := SmallExtension.exists_commuting_lift e s t ht hc
  refine ⟨w, hw, h, w.cyclic_of_residue (e.comp q) ?_⟩
  change ((w.map q.toRingHom).map e.toRingHom).Cyclic
  rwa [hw]
