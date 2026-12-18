/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasAverageSetOfPEqQAddOne
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for period and average sets when `P = Q + 1`

The pairs `(3, 2)` and `(5, 4)` have odd `P`, and `(4, 3)`, `(8, 7)` and `(-2, -3)` have even
`P`; `(4, 3)` is of the form `(2 + 2 ^ k, 1 + 2 ^ k)`. For `(5, 4)` and `(8, 7)` the modulus `3`
lies in the period set, so the theorem puts it in the average set; for `(4, 3)` the even modulus
`2` lies in the period set but not in the average set.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasAverageSetOfPEqQAddOne

open MetaMathlibExt

-- The roots of `x ^ 2 - (Q + 1) x + Q` are `Q` and `1`, so the pair is nondegenerate for
-- `|Q| ≥ 2`.
private theorem nondegenerate (q : ℤ) (hq : 2 ≤ |q|) : IsNondegenerateLucasPair (q + 1) q := by
  refine ⟨fun h => by simp [h] at hq, ?_⟩
  intro α β hs hm hf
  push_cast at hs hm
  have hfactor : (α - (q : ℂ)) * (α - 1) = 0 := by
    linear_combination α * hs - hm
  have hn := hf.norm_eq_one
  have hq' : (2 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast hq
  rcases mul_eq_zero.mp hfactor with ha | ha
  · have he : α = (q : ℂ) := sub_eq_zero.mp ha
    subst α
    have hb : β = 1 := by linear_combination hs
    subst β
    have heq : |(q : ℝ)| = 1 := by simpa [norm_div] using hn
    linarith
  · have he : α = 1 := sub_eq_zero.mp ha
    subst α
    have hb : β = (q : ℂ) := by linear_combination hs
    subst β
    have heq : |(q : ℝ)|⁻¹ = 1 := by simpa [norm_div] using hn
    rw [inv_eq_one] at heq
    linarith

private def p32 : LucasSequenceParams := ⟨3, 2, by decide⟩
private def p54 : LucasSequenceParams := ⟨5, 4, by decide⟩
private def p43 : LucasSequenceParams := ⟨4, 3, by decide⟩
private def p87 : LucasSequenceParams := ⟨8, 7, by decide⟩
private def pNeg : LucasSequenceParams := ⟨-2, -3, by decide⟩

private theorem p32_nondegenerate : IsNondegenerateLucasPair p32.p p32.q := by
  simpa [p32] using nondegenerate 2 (by norm_num)

private theorem p54_nondegenerate : IsNondegenerateLucasPair p54.p p54.q := by
  simpa [p54] using nondegenerate 4 (by norm_num)

private theorem p43_nondegenerate : IsNondegenerateLucasPair p43.p p43.q := by
  simpa [p43] using nondegenerate 3 (by norm_num)

private theorem p87_nondegenerate : IsNondegenerateLucasPair p87.p p87.q := by
  simpa [p87] using nondegenerate 7 (by norm_num)

private theorem pNeg_nondegenerate : IsNondegenerateLucasPair pNeg.p pNeg.q := by
  simpa [pNeg] using nondegenerate (-3) (by norm_num)

-- `U = 0, 1, 5, 21, 85, …`, so `3 ∣ U 3` and `3 ∣ U 4 - 1`.
private theorem three_mem_period_p54 : 3 ∈ lucasPeriodSet p54 :=
  ⟨by decide, ⟨-1, 1, by norm_num [p54]⟩, (lucasUPeriod_dvd_iff p54 3 3).mpr ⟨by decide, by decide⟩⟩

-- `U = 0, 1, 8, 57, 400, …`, so `3 ∣ U 3` and `3 ∣ U 4 - 1`.
private theorem three_mem_period_p87 : 3 ∈ lucasPeriodSet p87 :=
  ⟨by decide, ⟨-2, 1, by norm_num [p87]⟩, (lucasUPeriod_dvd_iff p87 3 3).mpr ⟨by decide, by decide⟩⟩

-- `U = 0, 1, 4, 13, …`, so `2 ∣ U 2` and `2 ∣ U 3 - 1`.
private theorem two_mem_period_p43 : 2 ∈ lucasPeriodSet p43 :=
  ⟨by decide, ⟨-1, 1, by norm_num [p43]⟩, (lucasUPeriod_dvd_iff p43 2 2).mpr ⟨by decide, by decide⟩⟩

private theorem one_mem_average_pNeg : 1 ∈ lucasAverageSet pNeg :=
  ⟨⟨by decide, ⟨1, 0, by norm_num⟩, (lucasUPeriod_dvd_iff pNeg 1 1).mpr ⟨by decide, by decide⟩⟩,
    by decide⟩

-- For `P = 3` the discriminant is `1` and the period set is `{1}`.
example : p32.p ^ 2 - 4 * p32.q = 1 ∧ ∀ n, n ∈ lucasPeriodSet p32 ↔ n = 1 :=
  (lucasAverageSet_of_p_eq_q_add_one p32 p32_nondegenerate (by decide)).2.2.2.1
    ⟨1, by decide⟩ |>.2.2.1 (by decide)

-- For odd `P`, the member `3` of the period set lies in the average set.
example : 3 ∈ lucasAverageSet p54 :=
  ((lucasAverageSet_of_p_eq_q_add_one p54 p54_nondegenerate (by decide)).2.2.2.1
    ⟨2, by decide⟩).1 3 |>.mpr three_mem_period_p54

example : lucasAllAveragesIntegral p54 3 :=
  ((lucasAverageSet_of_p_eq_q_add_one p54 p54_nondegenerate (by decide)).2.2.2.1
    ⟨2, by decide⟩).2.1 3 three_mem_period_p54

-- The divisor `4` of `Q` has integral averages, and so does `3 * 2`.
example : lucasAllAveragesIntegral p54 4 :=
  ((lucasAverageSet_of_p_eq_q_add_one p54 p54_nondegenerate (by decide)).2.2.2.1
    ⟨2, by decide⟩).2.2.2 4 (by decide) (by decide)

example : lucasAllAveragesIntegral p54 (3 * 2) :=
  (lucasAverageSet_of_p_eq_q_add_one p54 p54_nondegenerate (by decide)).2.1 3 2 (by decide)
    (by decide)
    (((lucasAverageSet_of_p_eq_q_add_one p54 p54_nondegenerate (by decide)).2.2.2.1
      ⟨2, by decide⟩).1 3 |>.mpr three_mem_period_p54)

-- For `P = 2 + 2 ^ 1`, no modulus above `1` lies in the average set, though `2` lies in the
-- period set.
example : ∀ n, 1 < n → n ∉ lucasAverageSet p43 :=
  ((lucasAverageSet_of_p_eq_q_add_one p43 p43_nondegenerate (by decide)).2.2.2.2
    ⟨2, by decide⟩).2.1 1 le_rfl (by decide)

example : 2 ∈ lucasPeriodSet p43 ∧ 2 ∉ lucasAverageSet p43 :=
  ⟨two_mem_period_p43, fun h => by
    have := (((lucasAverageSet_of_p_eq_q_add_one p43 p43_nondegenerate (by decide)).2.2.2.2
      ⟨2, by decide⟩).1 2).mp h
    exact absurd this.1 (by decide)⟩

-- For `P = 8`, not of the form `2 + 2 ^ k`, the odd member `3` of the period set lies in the
-- average set and has integral averages.
example : 3 ∈ lucasAverageSet p87 ∧ lucasAllAveragesIntegral p87 3 :=
  ⟨((lucasAverageSet_of_p_eq_q_add_one p87 p87_nondegenerate (by decide)).2.2.2.2
      ⟨4, by decide⟩).1 3 |>.mpr ⟨⟨1, by decide⟩, three_mem_period_p87⟩,
    ((lucasAverageSet_of_p_eq_q_add_one p87 p87_nondegenerate (by decide)).2.2.2.2
      ⟨4, by decide⟩).2.2 3 ⟨1, by decide⟩ three_mem_period_p87⟩

-- For `Q = -3`, the divisor `3` of `Q` gives integral averages at `1 * 3`, and the period and
-- restricted period agree modulo `2`.
example : lucasAllAveragesIntegral pNeg (1 * 3) :=
  (lucasAverageSet_of_p_eq_q_add_one pNeg pNeg_nondegenerate (by decide)).2.1 1 3 (by decide)
    ⟨-1, by decide⟩ one_mem_average_pNeg

example : lucasUPeriod pNeg 2 = lucasURestrictedPeriod pNeg 2 :=
  (lucasAverageSet_of_p_eq_q_add_one pNeg pNeg_nondegenerate (by decide)).1 2 (by decide)
    ⟨-1, -1, by norm_num [pNeg]⟩

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasAverageSetOfPEqQAddOne
