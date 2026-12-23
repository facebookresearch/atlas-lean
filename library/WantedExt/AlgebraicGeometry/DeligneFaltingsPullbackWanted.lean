/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.DeligneFaltingsInverseImageFunctors

/-!
# Native Deligne--Faltings inverse images

For a scheme morphism `f : T ⟶ X` with `[HasInverseImage f]`, construct the inverse-image functor
on Deligne–Faltings structures over a monoid sheaf on `X`, normalized on the étale generators.

## References

* [N. Borne and A. Vistoli, *Parabolic sheaves on logarithmic schemes*
  (Proposition 3.9 and Remark 3.11)][BorneVistoliParabolicV2] (not read; unverified).
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsInverseImageFunctors

universe u

/-- The functor's native pullback and all generator morphisms are fixed. -/
def_wanted dfInverseImageFunctor (X T : Scheme.{u}) (f : T ⟶ X)
    [HasInverseImage f] (A : MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.MonoidSheaf X) : InverseImageFunctor f A
