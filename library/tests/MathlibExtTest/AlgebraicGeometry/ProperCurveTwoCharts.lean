/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperCurveTwoCharts

/-! Tests for `MathlibExt.AlgebraicGeometry.ProperCurveTwoCharts`. -/

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

namespace ProperCurveTwoChartsTest

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k))

/-- Every proper curve, reducible and nonreduced ones included, is the union of two affine opens. -/
example [IsProperCurve f] [Nonempty Y] :
    ∃ U W : Y.Opens, IsAffineOpen U ∧ IsAffineOpen W ∧ U ⊔ W = ⊤ := by
  obtain ⟨U, W, hU, hW, hUW, -⟩ :=
    exists_two_affine_charts f (IsProperCurve.topologicalKrullDim_eq_one (f := f)).le
  exact ⟨U, W, hU, hW, hUW⟩

/-- Points are allowed: the dimension is only bounded above. -/
example : ∃ U W : (Spec (.of k)).Opens, IsAffineOpen U ∧ IsAffineOpen W ∧ U ⊔ W = ⊤ := by
  have h : topologicalKrullDim (Spec (.of k)) ≤ 1 := by
    have h1 : topologicalKrullDim (PrimeSpectrum k) = 0 := by
      rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
    exact h1.le.trans zero_le_one
  obtain ⟨U, W, hU, hW, hUW, -⟩ := exists_two_affine_charts (𝟙 (Spec (.of k))) h
  exact ⟨U, W, hU, hW, hUW⟩

end ProperCurveTwoChartsTest
