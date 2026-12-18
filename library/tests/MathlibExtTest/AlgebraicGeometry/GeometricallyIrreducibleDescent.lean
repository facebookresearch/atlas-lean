/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricallyIrreducibleDescent

/-!
# Tests for the descent of geometric irreducibility along field extensions
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.GeometricallyIrreducibleDescent

open _root_.AlgebraicGeometry CategoryTheory Limits

/-- Geometric irreducibility of `X_{k'}` over `k'` gives it for `X` over `k`. -/
example {k k' : Type} [Field k] [Field k'] [Algebra k k'] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of k))
    [GeometricallyIrreducible
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k k'))))] :
    GeometricallyIrreducible f :=
  (geometricallyIrreducible_iff_pullback_snd (k' := k') f).2 inferInstance

end MathlibExtTest.AlgebraicGeometry.GeometricallyIrreducibleDescent
