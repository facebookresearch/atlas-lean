/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.GraphSISExtinctionTimeProbExtinctionTimeGtGe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Corollaries of the slow die-out estimate

The estimate gives a uniform positive survival probability and a simpler lower bound at
all earlier times when the explicit error term is at most one half.

Source: A. Ganesh, L. Massoulié and D. Towsley, "The effect of network topology on the spread of
epidemics", in *Proceedings of IEEE INFOCOM 2005*, vol. 2, pp. 1455–1466, Theorem 4.1,
doi:10.1109/INFCOM.2005.1498374.
-/

namespace DomainsTest.Biology.Epidemiology.GraphSISExtinctionTimeProbExtinctionTimeGtGe

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.Epidemiology.GraphSISExtinctionTimeWanted
open scoped ENNReal

example {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (m : ℕ) (hm : 2 ≤ m)
    (hmn : m ≤ Fintype.card V / 2) (β : ℝ) (hβ : 0 < β)
    (hη : 1 < β * isoperimetric G m) (hQ : IsRateMatrix (sisRateMatrix G β 1))
    (X₀ : Finset V) (hX₀ : X₀.Nonempty)
    (hK : dieOutConstant * (1 / (β * isoperimetric G m)) ^ m ≤ 1 / 2)
    (t : ℝ) (ht : t ≤ ⌊(β * isoperimetric G m) ^ (m - 1)⌋₊ / (2 * m)) :
    (1 - 1 / (β * isoperimetric G m)) / (2 * Real.exp 1) ≤
      (ctmcInputMeasure hQ).real {ω |
        ENNReal.ofReal t < ctmcHittingTime (sisRateMatrix G β 1) X₀ {∅} ω} := by
  have ha0 : 0 < β * isoperimetric G m := lt_trans zero_lt_one hη
  have hr1 : 1 / (β * isoperimetric G m) ≤ 1 := (div_le_one ha0).mpr hη.le
  have hA : 0 ≤ (1 - 1 / (β * isoperimetric G m)) / Real.exp 1 :=
    div_nonneg (sub_nonneg.mpr hr1) (Real.exp_pos 1).le
  have h := prob_extinctionTime_gt_ge G hG m hm hmn β hβ hη hQ X₀ hX₀
  have hsmall : (1 - 1 / (β * isoperimetric G m)) / (2 * Real.exp 1) ≤
      (1 - 1 / (β * isoperimetric G m)) / Real.exp 1 *
        (1 - dieOutConstant * (1 / (β * isoperimetric G m)) ^ m) := by
    have hh := mul_le_mul_of_nonneg_left (by linarith :
      (1 / 2 : ℝ) ≤ 1 - dieOutConstant * (1 / (β * isoperimetric G m)) ^ m) hA
    convert hh using 1; field_simp
  apply (hsmall.trans h).trans
  apply measureReal_mono _ (measure_ne_top (ctmcInputMeasure hQ) _)
  intro ω hω
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht) hω

example {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (m : ℕ) (hm : 2 ≤ m)
    (hmn : m ≤ Fintype.card V / 2) (β : ℝ) (hβ : 0 < β)
    (hη : 1 < β * isoperimetric G m) (hQ : IsRateMatrix (sisRateMatrix G β 1))
    (X₀ : Finset V) (hX₀ : X₀.Nonempty)
    (hK : dieOutConstant * (1 / (β * isoperimetric G m)) ^ m < 1) :
    0 < (ctmcInputMeasure hQ).real {ω |
      ENNReal.ofReal (⌊(β * isoperimetric G m) ^ (m - 1)⌋₊ / (2 * m)) <
        ctmcHittingTime (sisRateMatrix G β 1) X₀ {∅} ω} := by
  have ha0 : 0 < β * isoperimetric G m := lt_trans zero_lt_one hη
  have hr1 : 1 / (β * isoperimetric G m) < 1 := (div_lt_one ha0).mpr hη
  exact (mul_pos (div_pos (sub_pos.mpr hr1) (Real.exp_pos 1))
    (sub_pos.mpr hK)).trans_le
      (prob_extinctionTime_gt_ge G hG m hm hmn β hβ hη hQ X₀ hX₀)

end DomainsTest.Biology.Epidemiology.GraphSISExtinctionTimeProbExtinctionTimeGtGe
