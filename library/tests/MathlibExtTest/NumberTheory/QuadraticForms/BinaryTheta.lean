/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.BinaryTheta

open MetaMathlibExt

#check @binaryTheta_one_div
#check @binaryTheta_sub_one_isBigO
#check @binaryThetaFEPair

-- For `z = i`, `Q_i(m, n) = m² + n²`.
example (p : ℤ × ℤ) : binaryQuadForm Complex.I p = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
  rw [binaryQuadForm_eq]
  simp

-- The functional equation away from `t = 1`: `Θ_z(1/2) = 2 Θ_z(2)`.
example (z : ℂ) (hz : 0 < z.im) : binaryTheta z (1 / 2) = 2 * binaryTheta z 2 := by
  have h := binaryTheta_one_div z (t := 2) two_pos hz
  push_cast at h
  exact h

-- The projections of the functional-equation pair.
example (z : ℂ) (hz : 0 < z.im) :
    (binaryThetaFEPair z hz).f = binaryTheta z ∧ (binaryThetaFEPair z hz).g = binaryTheta z ∧
      (binaryThetaFEPair z hz).k = 1 ∧ (binaryThetaFEPair z hz).ε = 1 ∧
      (binaryThetaFEPair z hz).f₀ = 1 ∧ (binaryThetaFEPair z hz).g₀ = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
