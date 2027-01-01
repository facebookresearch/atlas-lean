/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.BochnerRieszCriticalExponent3DUpperBoundFive

/-!
# Tests for the upper bound five for the 3D critical Bochner--Riesz exponent

The critical exponents at `p = 2, 6, 6/5, ∞` have the expected values. The bound `C77 ≤ 5` gives a
bounded extension of the Bochner--Riesz multiplier to `L⁶` and to `L^(6/5)` at order `3/4`, and to
`L^∞` at order `3/2`.
-/

open scoped ENNReal
open MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted

namespace MathlibExtTest.Analysis.BochnerRieszCriticalExponent3DUpperBoundFive

example : C77 ≤ 5 := historicalUpperBoundFive_holds

example : criticalExponent 2 = 0 := by norm_num [criticalExponent]

private theorem criticalExponent_six : criticalExponent 6 = 1 / 2 := by
  norm_num [criticalExponent, abs_of_neg]

private theorem criticalExponent_six_fifths : criticalExponent (6 / 5) = 1 / 2 := by
  norm_num [criticalExponent, ENNReal.toReal_div]

private theorem criticalExponent_top : criticalExponent ∞ = 1 := by
  norm_num [criticalExponent, abs_of_neg]

private theorem exists_admissibleGamma_lt_six : ∃ Γ, AdmissibleGamma Γ ∧ Γ < 6 :=
  sInf_lt_iff.1 (historicalUpperBoundFive_holds.trans_lt (by norm_num))

private theorem holderConjugate_six : ENNReal.HolderConjugate 6 (6 / 5) := by
  rw [ENNReal.holderConjugate_iff, ENNReal.inv_div (by simp) (by simp), ← one_div,
    ENNReal.div_add_div_same, ENNReal.div_eq_one_iff (by simp) (by simp)]
  norm_num

example : HasBoundedExtension 6 (by norm_num) (3 / 4) := by
  obtain ⟨Γ, hΓ, hlt⟩ := exists_admissibleGamma_lt_six
  refine hΓ.2 6 (6 / 5) (by norm_num) holderConjugate_six (hlt.le.trans (le_max_left _ _)) _ ?_
  rw [criticalExponent_six]
  norm_num

example : HasBoundedExtension (6 / 5) holderConjugate_six.symm.one_le (3 / 4) := by
  obtain ⟨Γ, hΓ, hlt⟩ := exists_admissibleGamma_lt_six
  refine hΓ.2 (6 / 5) 6 _ holderConjugate_six.symm (hlt.le.trans (le_max_right _ _)) _ ?_
  rw [criticalExponent_six_fifths]
  norm_num

example : HasBoundedExtension ∞ le_top (3 / 2) := by
  obtain ⟨Γ, hΓ, hlt⟩ := exists_admissibleGamma_lt_six
  refine hΓ.2 ∞ 1 le_top inferInstance (le_top.trans (le_max_left _ _)) _ ?_
  rw [criticalExponent_top]
  norm_num

end MathlibExtTest.Analysis.BochnerRieszCriticalExponent3DUpperBoundFive
