/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Height.AsymptoticDobrowolskiDobrowolskiOneLeAsymptoticConstant

open MathlibExt.NumberTheory.AsymptoticDobrowolski

example :
    ∃ D : ℕ, 3 ≤ D ∧ ∀ α : ℂ, IsAlgebraic ℚ α → α ≠ 0 → ¬IsOfFinOrder α →
      D ≤ (minpoly ℚ α).natDegree →
        1 + (1 / 2) * dobrowolskiScale (minpoly ℚ α).natDegree <
          NumberField.algebraicMahlerMeasure α := by
  have hc : IsAsymptoticDobrowolskiCoefficient 1 :=
    isAsymptoticDobrowolskiCoefficient_iff.mpr dobrowolski_one_le_asymptoticConstant
  have hb := isAsymptoticDobrowolskiCoefficient_iff_strict.mp hc (1 / 2) (by norm_num)
  norm_num at hb
  exact hb

-- A proposed uniform upper bound below one would contradict the lower bound.
example (b : ℝ) (hb : b < 1) :
    ¬∀ c : ℝ, IsAsymptoticDobrowolskiCoefficient c → c ≤ b := by
  intro h
  exact hb.not_ge (h 1 (isAsymptoticDobrowolskiCoefficient_iff.mpr
    dobrowolski_one_le_asymptoticConstant))
