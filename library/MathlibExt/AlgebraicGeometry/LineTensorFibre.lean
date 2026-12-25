/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels
import MathlibExt.AlgebraicGeometry.MetrizedTensorStalks
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Completed fibres of tensor products of line bundles

For a scheme over a normed field, extend the stalk comparison to the completed
residue field of each valued point. The line bundle hypotheses specify the
domain of the construction. The comparison itself works for all module sheaves.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace WantedExt.AlgebraicGeometry.MetrizedLineOperations

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ValuedLineFibres
open MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels

variable (K : Type) [NormedField K] (X : Over (Spec (.of K)))
  (L M : X.left.Modules)

/-- Construct the actual tensor fibre isomorphism from its native local-section tensor map. -/
public def lineTensorFibre :
    (hL : IsLineBundle L) → (hM : IsLineBundle M) → TensorFibre K X L M :=
  Function.const (IsLineBundle L) <| Function.const (IsLineBundle M) <|
    { map p :=
        (TensorProduct.AlgebraTensorModule.distribBaseChange (X.left.presheaf.stalk p.schemePoint)
          (CompletedResidue K X p) (moduleStalk K X L p) (moduleStalk K X M p)).symm.trans
            (LinearEquiv.baseChange (X.left.presheaf.stalk p.schemePoint) (CompletedResidue K X p)
              _ _ (MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels.tensorStalkEquiv
                L M p.schemePoint))
      section_normalized U s t p hp := by
        unfold evaluateSection
        rw [LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul,
          one_mul, LinearEquiv.baseChange_tmul,
          MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels.tensorStalkEquiv_tmul] }

end WantedExt.AlgebraicGeometry.MetrizedLineOperations
