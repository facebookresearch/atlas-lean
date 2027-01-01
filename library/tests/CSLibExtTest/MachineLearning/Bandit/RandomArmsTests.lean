/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.RandomArms
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Tests for UCB on random arms

* For `n = 1000` and `β = 2` the strategy draws `⌈1000^{2/3}⌉ = 100` arms.
* The reservoir of the means `1 - √U`, `U` uniform on `[0, 1]`, has `ρ{θ : 1 - θ ≤ ε} = ε²` for `ε ∈
  (0, 1]`: the reservoir hypotheses hold with `μ* = 1`, `β = 2` and `a = b = 1`, and for `n ≥ 2` the
  theorem gives the bound `269 n^{2/3} log n`.
-/

namespace CSLibExtTest.MachineLearning.Bandit.RandomArms

open MeasureTheory Cslib.MachineLearning.Bandit Cslib.MachineLearning.UCB

/-- For `n = 1000` and `β = 2` the strategy draws `100` arms. -/
example : ⌈((1000 : ℕ) : ℝ) ^ ((2 : ℝ) / (1 + 2))⌉₊ = 100 := by
  have h : ((1000 : ℕ) : ℝ) ^ ((2 : ℝ) / (1 + 2)) = 100 := by
    rw [show ((1000 : ℕ) : ℝ) = (10 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h]
  norm_num

-- The reservoir of the means `1 - √U`, `U` uniform on `[0, 1]`.
private noncomputable def sqrtReservoir : Measure ℝ :=
  (volume : Measure unitInterval).map fun u : unitInterval ↦ 1 - √(u : ℝ)

private theorem measurable_sqrtMap : Measurable fun u : unitInterval ↦ 1 - √(u : ℝ) :=
  measurable_const.sub (Real.continuous_sqrt.measurable.comp measurable_subtype_coe)

private instance : IsProbabilityMeasure sqrtReservoir :=
  (Measure.isProbabilityMeasure_map_iff measurable_sqrtMap.aemeasurable).2 inferInstance

-- The reservoir is carried by `[0, 1]`.
private theorem sqrtReservoir_support : sqrtReservoir (Set.Icc 0 1)ᶜ = 0 := by
  rw [sqrtReservoir, Measure.map_apply measurable_sqrtMap measurableSet_Icc.compl]
  convert measure_empty (μ := (volume : Measure unitInterval))
  ext u
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le,
    Set.mem_empty_iff_false, iff_false, not_or, not_lt]
  have h0 := u.2.1
  have h1 := u.2.2
  refine ⟨by have := Real.sqrt_le_one.mpr h1; linarith, by
    have := Real.sqrt_nonneg (u : ℝ); linarith⟩

-- `ρ{θ : 1 - θ ≤ ε} = ε²` for `ε ∈ (0, 1]`.
private theorem sqrtReservoir_real (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    sqrtReservoir.real {θ | 1 - θ ≤ ε} = ε ^ (2 : ℝ) := by
  have hm : MeasurableSet {θ : ℝ | 1 - θ ≤ ε} :=
    measurableSet_le (measurable_const.sub measurable_id) measurable_const
  have hset : (fun u : unitInterval ↦ 1 - √(u : ℝ)) ⁻¹' {θ | 1 - θ ≤ ε} =
      Set.Iic (⟨ε ^ 2, by positivity, by nlinarith⟩ : unitInterval) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, sub_sub_cancel, Set.mem_Iic,
      ← Subtype.coe_le_coe]
    exact Real.sqrt_le_left hε0.le
  rw [measureReal_def, sqrtReservoir, Measure.map_apply measurable_sqrtMap hm, hset,
    unitInterval.volume_Iic, ENNReal.toReal_ofReal (by positivity)]
  norm_cast

/-- The reservoir `1 - √U` satisfies the reservoir hypotheses with `μ* = 1`, `β = 2` and `a = b =
1`, and for `n ≥ 2` the theorem bounds the expected regret by `269 n^{2/3} log n`. -/
example {n K : ℕ} [NeZero K] (hn : 2 ≤ n) (hK : K = ⌈(n : ℝ) ^ ((2 : ℝ) / (1 + 2))⌉₊) :
    ∫ θ, (∫ h, ∑ t, (1 - θ (h t).1)
        ∂canonicalLaw (bernoulliEnvironment θ) (ucb (1 / (n : ℝ) ^ 2)) n)
      ∂Measure.pi (fun _ : Fin K ↦ sqrtReservoir) ≤
      269 * (n : ℝ) ^ ((2 : ℝ) / (1 + 2)) * Real.log n := by
  obtain ⟨_, -, h⟩ := randomArms_ucb_regret_le sqrtReservoir_support (μs := 1) (β := 2) (a := 1)
    (b := 1) (by norm_num) one_pos
    (fun ε h0 h1 ↦ by rw [sqrtReservoir_real ε h0 h1, one_mul])
    (fun ε h0 h1 ↦ by rw [sqrtReservoir_real ε h0 h1, one_mul]) hn hK
  refine h.trans (le_of_eq ?_)
  norm_num
