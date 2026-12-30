/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MetrizedTensorStalks

/-! # Tests for the tensor comparison on stalks -/

open AlgebraicGeometry TopCat.Presheaf
open MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels
open MathlibExt.AlgebraicGeometry.SchemeModulesTensor
open scoped TensorProduct

variable {X : Scheme.{0}} (L M : X.Modules) (x : X) (U : X.Opens) (h : x ∈ U)
  (s : Γ(L,U)) (t : Γ(M,U))

-- The inverse recovers the tensor of germs, including a local-ring coefficient.
example (a : X.presheaf.stalk x) :
    (tensorStalkEquiv L M x).symm
      (a • germ (moduleTensor X L M).val.presheaf U x h (tensorSectionAt L M U s t)) =
        a • (germ L.val.presheaf U x h s ⊗ₜ[X.presheaf.stalk x] germ M.val.presheaf U x h t) := by
  rw [map_smul, ← tensorStalkEquiv_tmul, LinearEquiv.symm_apply_apply]
