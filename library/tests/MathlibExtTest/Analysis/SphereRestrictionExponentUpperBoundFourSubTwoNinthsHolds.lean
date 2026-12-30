/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SphereRestrictionExponentUpperBoundFourSubTwoNinthsHolds

/-!
# Consequences of Tao--Vargas--Vega's row for the unit two-sphere

The bound places the restriction exponent strictly below the Stein--Tomas exponent four and at most
`4 - 2/9`. It gives a finite admissible exponent below every number larger than `4 - 2/9`, and a
finite extension norm, at an exponent `p < 4`, for every `L∞(surfaceMeasure)` source and for a
nonzero constant source. It also implies the earlier row `4 - 2/11`.
-/

open scoped ENNReal
open MeasureTheory
open MathlibExt.Analysis.SphereRestrictionExponentWanted

namespace MathlibExtTest.Analysis.SphereRestrictionExponentUpperBoundFourSubTwoNinthsHolds

example : restrictionExponent < 4 :=
  lt_of_le_of_lt upperBoundFourSubTwoNinths_holds
    (ENNReal.sub_lt_self (by norm_num) (by norm_num) (by norm_num))

example (q : ℝ≥0∞) (hq : 4 - 2 / 9 < q) : ∃ p < q, FiniteAdmissibleExponent p := by
  obtain ⟨p, hp, hpq⟩ := sInf_lt_iff.1 (lt_of_le_of_lt upperBoundFourSubTwoNinths_holds hq)
  exact ⟨p, hpq, hp⟩

example : ∃ p : ℝ≥0∞, p < 4 ∧ ∀ f : AmbientSpace → ℂ, MemLp f ⊤ surfaceMeasure →
    eLpNorm (extension f) p volume < ⊤ := by
  obtain ⟨p, hp, hp4⟩ := sInf_lt_iff.1 (lt_of_le_of_lt upperBoundFourSubTwoNinths_holds
    (ENNReal.sub_lt_self (by norm_num) (by norm_num) (by norm_num) : (4 : ℝ≥0∞) - 2 / 9 < 4))
  obtain ⟨C, hC, h⟩ := hp.2.2
  exact ⟨p, hp4, fun f hf ↦ (h f hf).2.trans_lt (ENNReal.mul_lt_top hC hf.eLpNorm_lt_top)⟩

example : ∃ p : ℝ≥0∞, p < 4 ∧
    eLpNorm (extension fun _ ↦ (1 : ℂ)) p volume < ⊤ := by
  obtain ⟨p, hp, hp4⟩ := sInf_lt_iff.1 (lt_of_le_of_lt upperBoundFourSubTwoNinths_holds
    (ENNReal.sub_lt_self (by norm_num) (by norm_num) (by norm_num) : (4 : ℝ≥0∞) - 2 / 9 < 4))
  obtain ⟨C, hC, h⟩ := hp.2.2
  have hf : MemLp (fun _ : AmbientSpace ↦ (1 : ℂ)) ⊤ surfaceMeasure := memLp_top_const 1
  exact ⟨p, hp4, (h _ hf).2.trans_lt (ENNReal.mul_lt_top hC hf.eLpNorm_lt_top)⟩

example : restrictionExponent ≤ (4 : ℝ≥0∞) - 2 / 11 := by
  refine upperBoundFourSubTwoNinths_holds.trans (tsub_le_tsub_left ?_ 4)
  exact ENNReal.div_le_div_left (by norm_num) 2

end MathlibExtTest.Analysis.SphereRestrictionExponentUpperBoundFourSubTwoNinthsHolds
