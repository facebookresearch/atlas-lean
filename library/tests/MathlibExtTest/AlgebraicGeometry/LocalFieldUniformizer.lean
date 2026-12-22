/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.LocalFieldUniformizer

/-! A fraction with a nontrivial power of the uniformizer in its denominator, and the
resulting scalar map on a rational chart. -/

open MathlibExt.AlgebraicGeometry.LocalWittCoefficientFields
open MathlibExt.AlgebraicGeometry.LocalCoefficientScalarFrames
open MathlibExt.AlgebraicGeometry.RelativeFarguesFontaineRings
open MathlibExt.AlgebraicGeometry.LocalFieldUniformizer

variable (p : ℕ) [Fact p.Prime] {E : MixedField p} (C : CoefficientData p E)

example (a : Integers p E) (n : ℕ) :
    (localFieldIntegers p C).localization
        (IsLocalization.mk' (Localization.Away C.uniformizer) a
          (⟨C.uniformizer ^ n, n, rfl⟩ : Submonoid.powers C.uniformizer)) =
      (a : E.field) / (C.uniformizer : E.field) ^ n := by
  apply (eq_div_iff (pow_ne_zero n C.nonzero)).2
  let d : Submonoid.powers C.uniformizer := ⟨C.uniformizer ^ n, n, rfl⟩
  have h := congrArg (localFieldIntegers p C).localization
    (IsLocalization.mk'_spec (Localization.Away C.uniformizer) a d)
  simpa [d, (localFieldIntegers p C).normalized] using h

example (S : Base p C) (P : RationalPresentation p C S) (a : Integers p E) :
    chartScalars p C (localFieldIntegers p C) S P (a : E.field) = chartIntegers p C S P a :=
  chartScalars_integral p C (localFieldIntegers p C) S P a
