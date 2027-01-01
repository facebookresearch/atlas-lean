/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Height.AsymptoticDobrowolskiLouboutinNineFourthsLeAsymptoticConstant

/-!
# Consequences of Louboutin's Mahler-measure bound
-/

namespace MathlibExtTest.NumberTheory.Height
namespace AsymptoticDobrowolskiLouboutinNineFourthsLeAsymptoticConstant

open MathlibExt.NumberTheory.AsymptoticDobrowolski

example : ((2 : ℝ) : EReal) < asymptoticDobrowolskiConstant := by
  have h : ((2 : ℝ) : EReal) < ((9 / 4 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by norm_num)
  exact h.trans_le louboutin_nine_fourths_le_asymptoticConstant

example : ∃ D : ℕ, 3 ≤ D ∧
    ∀ α : ℂ, IsAlgebraic ℚ α → α ≠ 0 → ¬IsOfFinOrder α →
      D ≤ (minpoly ℚ α).natDegree →
      1 + (17 / 8 : ℝ) * dobrowolskiScale (minpoly ℚ α).natDegree <
        NumberField.algebraicMahlerMeasure α := by
  have h := (isAsymptoticDobrowolskiCoefficient_iff_strict.mp
    (isAsymptoticDobrowolskiCoefficient_iff.mpr louboutin_nine_fourths_le_asymptoticConstant))
      (1 / 8) (by norm_num)
  norm_num at h
  exact h

end AsymptoticDobrowolskiLouboutinNineFourthsLeAsymptoticConstant
end MathlibExtTest.NumberTheory.Height
