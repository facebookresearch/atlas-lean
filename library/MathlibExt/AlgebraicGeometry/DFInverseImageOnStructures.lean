/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFInverseArrows
public import MathlibExt.AlgebraicGeometry.DeligneFaltingsInverseImageFunctors

/-!
# Inverse image of Deligne–Faltings structures

Use the native lines and sections descended from framed étale presentations.
The comparison on generators identifies the induced maps with the pullbacks
of the original comparison maps.

## References

* [N. Borne and A. Vistoli, *Parabolic sheaves on logarithmic schemes*
  (Proposition 3.9 and Remark 3.11)][BorneVistoliParabolicV2] (not read; unverified).
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsInverseImageFunctors

universe u

/-- The functor's native pullback and all generator morphisms are fixed. -/
public noncomputable def dfInverseImageFunctor (X T : Scheme.{u}) (f : T ⟶ X)
    [HasInverseImage f] (A : MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.MonoidSheaf X) : InverseImageFunctor f A where
  object D := D.inverseData f
  map h := inverseArrow f h
  map_id := inverseArrow_id f
  map_comp g h := inverseArrow_comp f g h
  normalization h := arrow_normalization f h
