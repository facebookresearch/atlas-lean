/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.ArtinSmoothness

open Algebra MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

universe u

example {k P : Type u} [Field k] [CommRing P] [Algebra k P] [IsLocalRing P]
    [IsNoetherianRing P] [FormallySmooth k P] [Module.Free P Ω[P⁄k]]
    [Module.Finite P Ω[P⁄k]] (I : Ideal P) [IsLocalRing (P ⧸ I)]
    (p : (P ⧸ I) →ₐ[k] k) (h : LiftsArtin k (P ⧸ I)) :
    FormallySmooth k (P ⧸ I) :=
  h.formallySmooth p (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ_surjective k I)
