/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.TwoStateUnfoldingModel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum

/-!
# Tests of two-state unimolecular unfolding

Zero unfolding enthalpy and entropy give equal populations and zero excess heat capacity.
Positive constant enthalpy with zero entropy has no positive midpoint, and the general
constant-heat-capacity-change specialization allows a negative change.

With both constants zero, every temperature is a midpoint, so there is no unique one. With both
negative there is a unique midpoint, and the unfolded fraction decreases there.
-/

namespace DomainsTest.Biology.Biochemistry.TwoStateUnfoldingModel

open Domains.Biology.Biochemistry

private noncomputable def constantModel (H S : ℝ) : TwoStateUnfoldingModel where
  gasConstant := 1
  gasConstant_pos := zero_lt_one
  enthalpy := fun _ => H
  entropy := fun _ => S
  contDiffOn_enthalpy := contDiff_const.contDiffOn
  contDiffOn_entropy := contDiff_const.contDiffOn

private theorem constantModel_zero_change (H S : ℝ) :
    (constantModel H S).HasConstantHeatCapacityChange 0 := by
  intro T _
  constructor
  · exact hasDerivAt_const T H
  · rw [zero_div]
    exact hasDerivAt_const T S

example : (constantModel 0 0).unfoldedFraction 300 = 1 / 2 := by
  norm_num [TwoStateUnfoldingModel.unfoldedFraction, TwoStateUnfoldingModel.equilibriumConstant,
    TwoStateUnfoldingModel.freeEnergy, constantModel]

example (T : ℝ) : (constantModel 0 0).excessHeatCapacity T = 0 := by
  unfold TwoStateUnfoldingModel.excessHeatCapacity TwoStateUnfoldingModel.excessEnthalpy
  simp [constantModel]

example (T : ℝ) (hT : 0 < T) : (constantModel 1 0).equilibriumConstant T < 1 := by
  simp only [TwoStateUnfoldingModel.equilibriumConstant, TwoStateUnfoldingModel.freeEnergy,
    constantModel, mul_zero, sub_zero, one_mul, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by norm_num) hT

example : ¬∃! T : ℝ, 0 < T ∧ (constantModel 0 0).unfoldedFraction T = 1 / 2 := by
  obtain ⟨H, S, hHS, -, -, hex, -⟩ :=
    (constantModel 0 0).vantHoff_midpoint_of_zero (constantModel_zero_change 0 0)
  exact fun h => (hex.1 h).1 (hHS 1 one_pos).2.symm

example (T : ℝ) (hT : 0 < T) : (constantModel 1 0).unfoldedFraction T ≠ 1 / 2 := by
  obtain ⟨H, S, hHS, -, -, -, -, hnone, -⟩ :=
    (constantModel 1 0).vantHoff_midpoint_of_zero (constantModel_zero_change 1 0)
  obtain rfl : 1 = H := (hHS 1 one_pos).1
  exact hnone (Or.inl ⟨(hHS 1 one_pos).2.symm, one_ne_zero⟩) T hT

example : HasDerivAt (constantModel (-2) (-1)).unfoldedFraction (-1 / 8) 2 := by
  obtain ⟨H, S, hHS, -, -, hex, -, -, hslope⟩ :=
    (constantModel (-2) (-1)).vantHoff_midpoint_of_zero (constantModel_zero_change (-2) (-1))
  obtain rfl : -2 = H := (hHS 1 one_pos).1
  obtain rfl : -1 = S := (hHS 1 one_pos).2
  obtain ⟨Tm, ⟨hTm, hhalf⟩, huniq⟩ := hex.2 ⟨by norm_num, by norm_num⟩
  obtain ⟨rfl, -, hderiv⟩ := hslope Tm hTm fun T hT =>
    ⟨fun h => huniq T ⟨hT, h⟩, fun h => h ▸ hhalf⟩
  convert hderiv using 1 <;> norm_num [constantModel]

private noncomputable def negativeChange : TwoStateUnfoldingModel where
  gasConstant := 1
  gasConstant_pos := zero_lt_one
  enthalpy := fun t => -t
  entropy := fun t => -Real.log t
  contDiffOn_enthalpy := contDiff_id.neg.contDiffOn
  contDiffOn_entropy t ht :=
    ((Real.contDiffAt_log.mpr (ne_of_gt (show 0 < t from ht))).neg).contDiffWithinAt

example : negativeChange.HasConstantHeatCapacityChange (-1) := by
  intro T hT
  refine ⟨(hasDerivAt_id T).neg, ?_⟩
  rw [neg_div, one_div]
  exact (Real.hasDerivAt_log hT.ne').neg

end DomainsTest.Biology.Biochemistry.TwoStateUnfoldingModel
