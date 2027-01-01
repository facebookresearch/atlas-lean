/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.QuotientHomology

/-!
# A quasi-isomorphism test in all degrees

Combine the quotient criterion at zero with exactness in positive degrees.
-/

open CategoryTheory ModuleCat ChainComplex

universe u

example {A B : Type u} [CommRing A] [CommRing B]
    {K P : ChainComplex (ModuleCat.{u} A) ℕ}
    (f : A →+* B) (hf : Function.Surjective f)
    (b : K ⟶ P) (hK : LinearMap.range (K.d 1 0).hom = RingHom.ker f • ⊤)
    (hP : LinearMap.range (P.d 1 0).hom = RingHom.ker f • ⊤)
    (hb : IsIso ((extendScalars f).map (b.f 0)))
    (k : ∀ n : ℕ, K.ExactAt (n + 1)) (p : ∀ n : ℕ, P.ExactAt (n + 1)) : QuasiIso b := by
  constructor
  rintro (_ | n)
  · exact quasiIsoAt_zero_of_extendScalars f hf b hK hP hb
  · exact (quasiIsoAt_iff_exactAt b _ (k n)).mpr (p n)
