/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.DecisionCurveNetBenefit
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Baselines and the Vickers–Elkin example -/

open MeasureTheory WantedExt.Probability.Statistics.DecisionCurveNetBenefitWanted

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (D : Ω → Bool) (hD : Measurable D) (π t : ℝ) (hπ : π = prevalence P D)
  (hπ01 : π ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioo 0 1)

private lemma all_rule :
    (netBenefit P D (fun _ ↦ true) hD measurable_const π hπ hπ01).val t ht =
      netBenefitTreatAll π t := by
  rw [((netBenefit P D _ hD measurable_const π hπ hπ01).property t ht).1]
  have comp : {ω | D ω = false} = {ω | D ω = true}ᶜ := by ext ω; cases e : D ω <;> simp [e]
  have h : P.real {ω | D ω = false} = 1 - π := by
    have hm : MeasurableSet {ω | D ω = true} := hD (measurableSet_singleton true)
    rw [comp, measureReal_compl hm, hπ]; simp [prevalence, measureReal_def]
  simp only [true_and, netBenefitTreatAll]
  change P.real {ω | D ω = true} - P.real {ω | D ω = false} * _ = _
  change π = P.real {ω | D ω = true} at hπ
  rw [h, ← hπ]

private lemma none_rule :
    (netBenefit P D (fun _ ↦ false) hD measurable_const π hπ hπ01).val t ht =
      netBenefitTreatNone t := by
  rw [((netBenefit P D _ hD measurable_const π hπ hπ01).property t ht).1]
  simp [netBenefitTreatNone]

-- The all-positive rule beats the all-negative rule exactly below prevalence.
example : (netBenefit P D (fun _ ↦ false) hD measurable_const π hπ hπ01).val t ht <
    (netBenefit P D (fun _ ↦ true) hD measurable_const π hπ hπ01).val t ht ↔ t < π := by
  rw [none_rule, all_rule, netBenefitTreatAll, netBenefitTreatNone]
  rw [← mul_div_assoc, lt_sub_iff_add_lt, zero_add, div_lt_iff₀ (sub_pos.mpr ht.2)]
  constructor <;> intro h <;> linarith

-- Joint empirical distribution from Vickers–Elkin Table 1; coordinates are (disease, decision).
private def count : Bool × Bool → ℕ
  | (true, true) => 65
  | (true, false) => 22
  | (false, true) => 225
  | (false, false) => 590

private noncomputable def table : PMF (Bool × Bool) :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal ((count z : ℝ) / 902)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, count])

private lemma table_cell (d a : Bool) :
    table.toMeasure.real {z | z.2 = a ∧ z.1 = d} = (count (d, a) : ℝ) / 902 := by
  have e : {z : Bool × Bool | z.2 = a ∧ z.1 = d} = {(d, a)} := by
    ext ⟨i, j⟩; simp [and_comm]
  rw [e, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (by positivity)

private lemma table_prevalence : (87 / 902 : ℝ) = prevalence table.toMeasure Prod.fst := by
  let A := {z : Bool × Bool | z.2 = true ∧ z.1 = true}
  let B := {z : Bool × Bool | z.2 = false ∧ z.1 = true}
  have e : {z : Bool × Bool | z.1 = true} = A ∪ B := by
    ext ⟨i,j⟩; cases i <;> cases j <;> decide
  have hd : Disjoint A B := by rw [Set.disjoint_left]; rintro z ⟨h, _⟩ ⟨h', _⟩; simp_all
  change _ = table.toMeasure.real _
  rw [e, measureReal_union hd (.of_discrete : MeasurableSet B), table_cell, table_cell]
  norm_num [count]

-- At the 10% threshold the model's net benefit is 40/902; the all-positive rule is negative.
example : (netBenefit table.toMeasure Prod.fst Prod.snd measurable_fst measurable_snd
    (87 / 902) table_prevalence (by constructor <;> norm_num)).val (1 / 10)
      (by constructor <;> norm_num) = 40 / 902 ∧ netBenefitTreatAll (87 / 902) (1 / 10) < 0 := by
  constructor
  · rw [((netBenefit table.toMeasure Prod.fst Prod.snd _ _ _ _ _).property _ _).1]
    change table.toMeasure.real _ - table.toMeasure.real _ * _ = _
    rw [table_cell, table_cell]; norm_num [count]
  · norm_num [netBenefitTreatAll]
