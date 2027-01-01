/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.SmoothAtRationalPoints

open Algebra AlgebraicGeometry MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

universe u

example {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (h : LiftsArtin k A) (n : ℕ)
    (ht : ∀ e : A →ₐ[k] k, Module.finrank k (PointDerivations k A e k) = 2 * n) :
    AlgebraicGeometry.Smooth (Spec.algebraMap k A) := by
  have := h.smoothOfRelativeDimension (2 * n) ht
  exact SmoothOfRelativeDimension.smooth (2 * n) _
