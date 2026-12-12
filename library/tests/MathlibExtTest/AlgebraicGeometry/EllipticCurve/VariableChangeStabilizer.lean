/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.VariableChangeStabilizer

open WeierstrassCurve

#check @WeierstrassCurve.stabilizerAddEquiv
#check @WeierstrassCurve.stabilizerAddEquiv_zero
#check @WeierstrassCurve.stabilizerAddEquiv_some
#check @WeierstrassCurve.negVariableChange
#check @WeierstrassCurve.negVariableChange_smul
#check @WeierstrassCurve.negVariableChange_mem_stabilizer
#check @WeierstrassCurve.stabilizerAddEquiv_negVariableChange

/-- On `y² + y = x³ - x` (Cremona `37a1`) over `ℚ`, `C₋ = (-1, 0, -a₁, -a₃) = (-1, 0, 0, -1)`. -/
example : negVariableChange (⟨0, 0, 1, -1, 0⟩ : WeierstrassCurve ℚ) = ⟨-1, 0, 0, -1⟩ := by
  simp [negVariableChange]

/-- `C₋` acts on every point as negation. -/
example {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F) (P : W.toAffine.Point) :
    stabilizerAddEquiv W ⟨negVariableChange W, negVariableChange_mem_stabilizer W⟩ P = -P := by
  rw [stabilizerAddEquiv_negVariableChange, AddEquiv.neg_apply]

/-- Over the commutative ring `ℤ`, `C₋` fixes `y² + y = x³ - x`. -/
example : negVariableChange (⟨0, 0, 1, -1, 0⟩ : WeierstrassCurve ℤ) • ⟨0, 0, 1, -1, 0⟩ =
    (⟨0, 0, 1, -1, 0⟩ : WeierstrassCurve ℤ) :=
  negVariableChange_smul _
