/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFInverseImageOnStructures

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

open MathlibExt.AlgebraicGeometry.DeligneFaltingsInverseImageFunctors

variable {X T : Scheme.{u}} (f : T ⟶ X) [HasInverseImage f] (A : MonoidSheaf X)

noncomputable example : InverseImageFunctor f A := dfInverseImageFunctor X T f A

example {D E : Structure A} (h : D ⟶ E) (U : X.Etale) (a : Label A U) :
    let F := dfInverseImageFunctor X T f A
    (pullback (projection f U)).map (h.comparison U a).hom ≫
      ((F.object E).comparison U a).hom =
    ((F.object D).comparison U a).hom ≫
      ((F.functor.map h).comparison ((etaleBaseChange f).obj U) (generator f A U a)).hom :=
  (dfInverseImageFunctor X T f A).normalization h U a

example {D E G : Structure A} (g : D ⟶ E) (h : E ⟶ G) :
    let F := (dfInverseImageFunctor X T f A).functor
    F.map (g ≫ h) = F.map g ≫ F.map h :=
  (dfInverseImageFunctor X T f A).map_comp g h
