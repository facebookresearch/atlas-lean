/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.SharpRestart
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.NormNum

/-! # A defective completion law with an atom exactly at the deadline -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

local notation "T₊" => Ioi (0 : ℝ≥0∞)
local notation "R₊" => Ioi (0 : ℝ≥0)

private abbrev finish : T₊ := ⟨1, by change (0 : ℝ≥0∞) < 1; norm_num⟩
private abbrev never : T₊ := ⟨⊤, by simp⟩
private abbrev deadline : R₊ := ⟨1, by change (0 : ℝ≥0) < 1; norm_num⟩
private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev base := bernoulliMeasure finish never half

-- Each attempt takes exactly one time unit, and half the attempts succeed on a tie.
-- The unreset time can be infinite, yet unit deadlines give mean two and no admissible
-- randomized clock improves on it.
example :
    let M := fun θ : ProbabilityMeasure R₊ ↦ base.prod θ.toMeasure
    let V := fun θ ↦ ∫⁻ ω, Restart.elapsed ω ∂Measure.infinitePi (fun _ : ℕ ↦ M θ)
    V ⟨Measure.dirac deadline, inferInstance⟩ = 2 ∧ ∀ θ,
      0 < M θ {z | z.1.val ≤ (z.2.val : ℝ≥0∞)} →
      (∫⁻ z : T₊ × R₊, min z.1.val (z.2.val : ℝ≥0∞) ∂M θ) < ⊤ → 2 ≤ V θ := by
  intro M V
  let ν : ProbabilityMeasure R₊ := ⟨Measure.dirac deadline, inferInstance⟩
  have hmass {A : Set T₊} (hA : MeasurableSet A) (hf : finish ∈ A) (hn : never ∉ A) :
      base A = (2 : ℝ≥0∞)⁻¹ := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem half hA hf hn]
    change ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 2⁻¹
    rw [one_div, ENNReal.coe_inv (by norm_num)]; norm_num
  have hp : base {u | u.val ≤ (1 : ℝ≥0∞)} = 2⁻¹ :=
    hmass (measurableSet_le measurable_subtype_coe measurable_const)
      (by simp [finish]) (by simp [never])
  have hfin : 0 < base {u | u.val < ⊤} := by
    rw [hmass (measurableSet_lt measurable_subtype_coe measurable_const) (by simp [finish])
      (by simp [never])]; norm_num
  have hmean : (∫⁻ u : T₊, min u.val (1 : ℝ≥0∞) ∂base) = 1 := by
    have hs : unitInterval.symm half = half := Subtype.ext (by norm_num [half, unitInterval.symm])
    unfold base
    rw [bernoulliMeasure_def, lintegral_add_measure, hs]
    simp only [lintegral_smul_measure, lintegral_dirac, finish, never, min_self,
      min_eq_right le_top, ← add_smul]
    change (1 / 2 + 1 / 2 : ℝ≥0) • (1 : ℝ≥0∞) = 1
    norm_num
  have hprob : (base.prod ν.toMeasure) {z : T₊ × R₊ | z.1.val ≤ (z.2.val : ℝ≥0∞)} = 2⁻¹ := by
    have hm : MeasurableSet {z : T₊ × R₊ | z.1.val ≤ (z.2.val : ℝ≥0∞)} :=
      measurableSet_le (measurable_subtype_coe.comp measurable_fst)
        (measurable_subtype_coe.comp measurable_snd).coe_nnreal_ennreal
    rw [Measure.prod_apply_symm hm]
    exact (lintegral_dirac deadline _).trans hp
  have hcost : (∫⁻ z : T₊ × R₊, min z.1.val (z.2.val : ℝ≥0∞) ∂base.prod ν.toMeasure) = 1 := by
    rw [lintegral_prod_symm' _ (by fun_prop)]; exact (lintegral_dirac deadline _).trans hmean
  have h := (Restart.sharp_restart_optimality base hfin).1 ν
    ⟨(by norm_num : (0 : ℝ≥0∞) < 2⁻¹).trans_eq hprob.symm, hcost.trans_lt ENNReal.one_lt_top⟩
  refine ⟨h.1.trans ((congrArg₂ (· / ·) hcost hprob).trans (by simp)), ?_⟩
  intro θ hpos hmin
  apply le_trans _ ((Restart.sharp_restart_optimality base hfin).1 θ ⟨hpos, hmin⟩).2.2.2
  refine le_iInf₂ fun t ht ↦ ?_
  have hA : MeasurableSet {u : T₊ | u.val ≤ (t.val : ℝ≥0∞)} :=
    measurableSet_le measurable_subtype_coe measurable_const
  have hn : never ∉ {u : T₊ | u.val ≤ (t.val : ℝ≥0∞)} := by simp [never]
  have hf : finish ∈ {u : T₊ | u.val ≤ (t.val : ℝ≥0∞)} := by
    by_contra hh
    have hzero := bernoulliMeasure_apply_of_notMem_of_notMem half hA hh hn
    exact ht.ne' hzero
  change 1 ≤ (t.val : ℝ≥0∞) at hf
  have hlower : 1 ≤ ∫⁻ u : T₊, min u.val (t.val : ℝ≥0∞) ∂base :=
    hmean.symm.trans_le (lintegral_mono fun _ ↦ min_le_min_left _ hf)
  change 2 ≤ (∫⁻ u : T₊, min u.val (t.val : ℝ≥0∞) ∂base) / base {u | u.val ≤ (t.val : ℝ≥0∞)}
  rw [hmass hA hf hn, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  exact hlower
