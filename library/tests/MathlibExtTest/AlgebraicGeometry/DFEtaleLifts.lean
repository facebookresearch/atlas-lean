/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFEtaleLifts

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage

universe u

-- The geometric lift projects to the prescribed source map.
example {X T : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ T) (f : T ⟶ X) (U : X.Etale)
    (a : (Scheme.pointSmallEtale (s ≫ f)).fiber.obj U) :
    (liftEquiv s f U a).left ≫ projection f U = a.left :=
  congrArg Over.Hom.left ((liftEquiv s f U).symm_apply_apply a)
