/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ErdosProblem92.QuadraticStep
import Mathlib.Algebra.CharP.Frobenius

open NumberField Module

variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Algebra L K]

-- At 2 we need the generator itself, not twice the generator, to be fixed.
example (hd : finrank L K = 2) (h : 𝓞 K) (hg : Algebra.adjoin L {(h : K)} = ⊤)
    (a u : 𝓞 L) (hs : (2 * (h : K) - algebraMap L K a) ^ 2 = algebraMap L K u)
    (ho : ¬ (2 : ℤ) ∣ discr L ^ 2 * Algebra.norm ℤ u)
    {R : Type} [CommRing R] [CharP R 2] (f : 𝓞 K →+* R)
    (hl : ∀ x : 𝓞 L, f (algebraMap (𝓞 L) (𝓞 K) x) ^ 2 = f (algebraMap (𝓞 L) (𝓞 K) x))
    (hh : f h ^ 2 = f h) (x : 𝓞 K) : f x ^ 2 = f x := by
  have he := (quadratic_discr_and_ext hd h hg a u hs).2 Nat.prime_two ho
    ((frobenius R 2).comp f) f hl hh
  exact DFunLike.congr_fun he x

#print axioms NumberField.discr_quadratic_family
#print axioms NumberField.quadratic_discr_and_ext
