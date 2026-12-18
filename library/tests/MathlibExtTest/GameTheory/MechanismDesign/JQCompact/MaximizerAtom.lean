/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQCompact.MaximizerAtom
import Mathlib.Tactic.NormNum

/-! # Tests for `JQCompact.MaximizerSellers` and `JQCompact.MaximizerAtom`

Checks concrete application of `mul_sellQuantile_eq_of_affine` on `r(q) = min (1/2 + q) (2(1 - q))`
at `β = 2` (`Q = 1/2`), plus standard-axiom checks on all five headline theorems.
-/

open Set
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.JQCompact

namespace MathlibExtTest.GameTheory.MechanismDesign.JQCompact.MaximizerAtom

private noncomputable def kinkCurve (q : ℝ) : ℝ := min (1 / 2 + q) (2 * (1 - q))

private theorem kinkCurve_cont : ContinuousOn kinkCurve (Icc 0 1) := by
  unfold kinkCurve; fun_prop

private theorem kinkCurve_sq_two : sellQuantile kinkCurve 2 = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, zero_mem_sellSet (by norm_num [kinkCurve]) 2⟩ fun q hq => ?_
    have h2 : 2 * q ≤ 2 * (1 - q) := hq.2.trans (min_le_right _ _)
    linarith
  · exact le_csSup (bddAbove_sellSet 2) ⟨⟨by norm_num, by norm_num⟩, by norm_num [kinkCurve]⟩

private theorem kinkCurve_mul_sq :
    2 * sellQuantile kinkCurve 2 = kinkCurve 0 + 1 * sellQuantile kinkCurve 2 :=
  mul_sellQuantile_eq_of_affine kinkCurve_cont (by norm_num [kinkCurve]) (by norm_num [kinkCurve])
    (by norm_num) (by rw [kinkCurve_sq_two]; norm_num)
    (fun q hq => by
      rw [kinkCurve_sq_two] at hq
      unfold kinkCurve
      rw [min_eq_left (by linarith [hq.2])]
      norm_num)

#print axioms sellers_of_isLexMax
#print axioms exists_binding_price_of_isLexMax
#print axioms exists_one_lt_integral_anonymousReceipt_of_atom
#print axioms exists_interceptHull_feasible_of_atom
#print axioms pos_intercept_of_seller_of_isLexMax

end MathlibExtTest.GameTheory.MechanismDesign.JQCompact.MaximizerAtom
