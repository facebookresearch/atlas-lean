/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PullbackLocalFibre

/-! # Pullback on preimages and smaller neighborhoods -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GenericSectionMaps
open MathlibExt.AlgebraicGeometry.MarkedHomEvaluationDifferentials (pb_eq)
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

variable {X Y : Scheme.{0}} (f : Y ⟶ X) (M : X.Modules) (U : X.Opens) (s : Γ(M,U))

example : localPullbackSection f M U (f ⁻¹ᵁ U) le_rfl s =
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U s := by
  rw [pb_eq]
  exact ConcreteCategory.congr_hom
    (((Scheme.Modules.pullback f).obj M).presheaf.map_id (Opposite.op (f ⁻¹ᵁ U)))
    (localPullback f M U s)

example (W V : Y.Opens) (h : W ≤ f ⁻¹ᵁ U) (i : V ≤ f ⁻¹ᵁ U) (y : Y) (hy : y ∈ W ⊓ V) :
    ((Scheme.Modules.pullback f).obj M).presheaf.germ W y hy.1
      (localPullbackSection f M U W h s) =
    ((Scheme.Modules.pullback f).obj M).presheaf.germ V y hy.2
      (localPullbackSection f M U V i s) :=
  (germ_localPullbackSection f M U W h s y hy.1).trans
    (germ_localPullbackSection f M U V i s y hy.2).symm
