/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PullbackFibreSkyscraper

/-! # Inverting the stalk comparison on germs of the unit -/

open CategoryTheory AlgebraicGeometry Scheme.Modules
open scoped TensorProduct

variable {X Y : Scheme.{0}} (f : Y ⟶ X) (M : X.Modules) (y : Y)

example (U : X.Opens) (h : f y ∈ U) (s : Γ(M,U)) :
    letI := (f.stalkMap y).hom.toAlgebra
    (pullbackStalkEquiv f M y).symm
      (((Scheme.Modules.pullback f).obj M).presheaf.germ (f ⁻¹ᵁ U) y h
        (((pullbackPushforwardAdjunction f).unit.app M).app U s)) =
      (1 : Y.presheaf.stalk y) ⊗ₜ[X.presheaf.stalk (f y)]
        TopCat.Presheaf.germ M.val.presheaf U (f y) h s := by
  let := (f.stalkMap y).hom.toAlgebra
  apply (pullbackStalkEquiv f M y).symm_apply_eq.mpr
  exact ((pullbackStalkEquiv_tmul f M y U h s 1).trans (one_smul _ _)).symm
