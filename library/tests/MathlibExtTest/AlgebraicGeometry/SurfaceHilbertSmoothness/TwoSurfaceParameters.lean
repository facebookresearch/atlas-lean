/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.TwoSurfaceParameters

open Algebra AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

universe u

-- Apply the tangent rank criterion and the algebra generation theorem to the same
-- quotient. The source need only be smooth locally in the Zariski topology.
example {k A B : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Module.Finite k B]
    (hs : SmoothOfRelativeDimension 2 (Spec.algebraMap k A))
    (f : A →ₐ[k] B) (hf : Function.Surjective f) :
    ∃ x y : A, Algebra.adjoin k ({f x, f y} : Set B) = ⊤ ∧
      ∀ e : B →ₐ[k] k, Function.Bijective (evalPair (e.comp f) x y) :=
  exists_generating_parameters f hf fun e ↦
    finrank_pointDerivations_of_smooth (e.comp f) 2 hs
