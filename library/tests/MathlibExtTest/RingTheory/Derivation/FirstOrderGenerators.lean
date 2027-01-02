/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.Derivation.FirstOrderGenerators

/-!
# Generators on the first neighborhood

Test Nakayama for a singleton in a proper ideal of a Noetherian local ring
using the canonical quotient by the square.
-/

example {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (I : Ideal A) (hp : I ≠ ⊤) (x : A) (hx : x ∈ I)
    (h : I.map (Ideal.Quotient.mk (I ^ 2)) ≤
      Ideal.span {Ideal.Quotient.mk (I ^ 2) x}) :
    Ideal.span {x} = I := by
  simpa using Derivation.span_eq_of_map_sq (Ideal.Quotient.mk (I ^ 2))
    Ideal.Quotient.mk_surjective I hp Ideal.mk_ker (fun _ : Unit => x)
    (fun _ => hx) (by simpa using h)
