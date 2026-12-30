/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.PrescribedParameters

open Algebra
open MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

universe u

-- A change of test algebra preserving both parameters sends the lift to the lift.
example {k A B D E : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] [FormallySmooth k A] [CommRing B] [Algebra k B]
    [CommRing D] [Algebra k D] [CommRing E] [Algebra k E] [Module.Finite k E]
    (a : A →ₐ[k] B) (x y : A)
    (h : ∀ e : B →ₐ[k] k, Function.Bijective (evalPair (e.comp a) x y))
    (g : E →ₐ[k] B) (hg : Function.Surjective g) (hn : ∀ z, g z = 0 → IsNilpotent z)
    (u : A →ₐ[k] D) (v : A →ₐ[k] E) (r : D →ₐ[k] E)
    (hu : (g.comp r).comp u = a) (hv : g.comp v = a)
    (hx : r (u x) = v x) (hy : r (u y) = v y) : r.comp u = v := by
  apply (lift_prescribed a x y h g hg hn (v x) (v y)
    (DFunLike.congr_fun hv x) (DFunLike.congr_fun hv y)).unique
  · exact ⟨hu, hx, hy⟩
  · exact ⟨hv, rfl, rfl⟩
