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

example (H S : ℝ) : (constantModel H S).HasConstantHeatCapacityChange 0 := by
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
