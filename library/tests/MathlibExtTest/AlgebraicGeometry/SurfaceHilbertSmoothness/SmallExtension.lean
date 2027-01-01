/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.SmallExtension

open MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

universe u

-- Two kernel elements multiply to zero via the residue action.
example {k D E : Type u} [Field k] [CommRing D] [Algebra k D] [CommRing E] [Algebra k E]
    {q : D →ₐ[k] E} {p : D →ₐ[k] k} (s : SmallExtension q p) (a b : D)
    (ha : q a = 0) (hb : q b = 0) :
    a * b = 0 := by
  rw [s.mul_ker a b hb, ← s.recover a ha, map_smul, s.vanish, smul_zero, zero_smul]
