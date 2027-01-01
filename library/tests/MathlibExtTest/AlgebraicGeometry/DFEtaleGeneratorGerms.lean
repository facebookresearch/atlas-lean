/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFEtaleGeneratorGerms

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage

universe u

-- Equality between germs of generators reflects equality of the source germs.
example {X T : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ T) (f : T ⟶ X) [HasInverseImage f] (A : MonoidSheaf X)
    (U : X.Etale) (a : (Scheme.pointSmallEtale (s ≫ f)).fiber.obj U)
    (x y : A.obj.obj (op U))
    (e : (Scheme.pointSmallEtale s).toPresheafFiber _ (liftEquiv s f U a)
        ((monoidPullback f).obj A).obj (generator f A U x) =
      (Scheme.pointSmallEtale s).toPresheafFiber _ (liftEquiv s f U a)
        ((monoidPullback f).obj A).obj (generator f A U y)) :
    (Scheme.pointSmallEtale (s ≫ f)).toPresheafFiber U a A.obj x =
      (Scheme.pointSmallEtale (s ≫ f)).toPresheafFiber U a A.obj y := by
  apply (ConcreteCategory.bijective_of_isIso (germIso s f A).hom).1
  rw [germIso_generator, germIso_generator, e]
