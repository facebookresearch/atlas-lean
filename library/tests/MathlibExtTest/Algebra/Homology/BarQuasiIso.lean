/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.BarQuasiIso

/-!
# Test the bar comparison

For the identity endofunctor of an abelian category with countable coproducts
and enough injectives, any natural endomorphism of the identity gives a bar
functor preserving quasi-isomorphisms, even the zero endomorphism.
-/

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
  [HasColimitsOfShape (Discrete ℕ) C] {X Y : CochainComplex C ℤ}
  (f : X ⟶ Y) [QuasiIso f]

example (ε : 𝟭 C ⟶ 𝟭 C) : QuasiIso (BarTotal.barMap f ε) :=
  BarTotal.quasiIso_barMap ε f (𝟭 C)
