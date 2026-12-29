/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DivisorPullbackTensors
import MathlibExt.AlgebraicGeometry.SheafTensorSections

open CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry
open ModuleTensorPullbackSections AlgebraicLineBundleFamilies GeometricHiggsFamilies

universe u

set_option backward.isDefEq.respectTransparency false

-- The comparison in any universe is uniquely determined by the normalization.
example {X Y : Scheme.{u}} (f : X ⟶ Y) (P : PullbackTensorData f) (L M : Y.Modules) :
    (P.comparison L M).hom = ((nativePullbackTensor f).comparison L M).hom := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply SheafTensorSections.tensor_hom_ext Y L M
  intro U x y
  have e := (P.local_normalization L M U (f ⁻¹ᵁ U) le_rfl x y).trans
    ((nativePullbackTensor f).local_normalization L M U (f ⁻¹ᵁ U) le_rfl x y).symm
  simp only [localPullbackOn, homOfLE_refl, op_id, CategoryTheory.Functor.map_id,
    ConcreteCategory.id_apply] at e
  exact e
