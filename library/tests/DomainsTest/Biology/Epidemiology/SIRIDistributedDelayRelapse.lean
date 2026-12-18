/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SIRIDistributedDelayRelapse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for the distributed-delay SIRI model -/

open Set Domains.Biology.Epidemiology.SIRIDistributedDelayRelapse

namespace DomainsTest.Biology.Epidemiology.SIRIDistributedDelayRelapse

private def rates (b : ℝ) (hb : 0 < b) : Rates :=
  ⟨1, 1, b, 1, 1, 1, by norm_num, by norm_num, hb, by norm_num, by norm_num, by norm_num⟩

private def massAction (z : ℝ × ℝ) := z.1 * z.2

private theorem massAction_incidence : IsIncidence massAction where
  continuousOn := (continuous_fst.mul continuous_snd).continuousOn
  smooth := (contDiff_fst.mul contDiff_snd).contDiffOn
  nonneg _ hs _ hi := mul_nonneg hs hi
  zero_left _ _ := zero_mul _
  zero_right _ _ := mul_zero _
  susceptible _ hi _ _ _ _ hab := mul_lt_mul_of_pos_right hab hi
  infective _ hs _ _ _ _ hab := mul_le_mul_of_nonneg_left hab hs
  ratio_anti _ _ _ ha _ hb _ := by simp [massAction, ne_of_gt ha, ne_of_gt hb]
  ratio_bdd s _ := ⟨s, by rintro _ ⟨i, hi, rfl⟩; simp [massAction, ne_of_gt hi]⟩

-- The derivative in the threshold formula is the right derivative of the actual incidence.
private theorem reproductionNumber_massAction (b : ℝ) (hb : 0 < b) :
    reproductionNumber (rates b hb) massAction = b / (5 / 2) := by
  have hd := (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  norm_num [reproductionNumber, diseaseFree, removal, rates, massAction, hd]

example : reproductionNumber (rates (5/2) (by norm_num)) massAction = 1 := by
  rw [reproductionNumber_massAction]; norm_num

example : reproductionNumber (rates 1 (by norm_num)) massAction < 1 := by
  rw [reproductionNumber_massAction]; norm_num

example : ∃! e, IsEndemic (rates 5 (by norm_num)) massAction e := by
  apply existsUnique_endemic _ massAction_incidence
  rw [reproductionNumber_massAction]; norm_num

example : IsEndemic (rates 5 (by norm_num)) massAction (1/2, 1/5, 1/10) := by
  norm_num [IsEndemic, IsEquilibrium, field, massAction, rates, Prod.ext_iff]

example (K : Kernel) : IsSolution (rates 5 (by norm_num)) K massAction (fun _ => (1, 0, 0)) := by
  apply (isSolution_const_iff ..).2
  norm_num [IsEquilibrium, field, rates, massAction, Prod.ext_iff]

private noncomputable def uniformKernel : Kernel where
  h := 1
  density := fun _ => 1
  horizon_pos := by norm_num
  continuousOn := continuousOn_const
  nonneg _ _ := by norm_num
  normalized := by simp

-- Histories may vanish before the present, but a zero infected component now is excluded.
example : AdmissibleHistory uniformKernel (fun t => (1, max 0 (t + 1), 1)) := by
  refine ⟨fun _ _ => ⟨zero_le_one, le_max_left _ _, zero_le_one⟩, ?_, ?_, ?_⟩ <;> norm_num

example : ¬ AdmissibleHistory uniformKernel (fun _ => (1, 0, 0)) := by
  intro h
  exact lt_irrefl (0 : ℝ) h.2.2.1

-- With s = 1 and i(t) = t, the uniform window at t = 1 gives 5/2, not the instantaneous 5.
example : flow (rates 5 (by norm_num)) uniformKernel massAction (fun t => (1, t, 0)) 1 = 5/2 := by
  simp only [flow, rates, uniformKernel, massAction, one_mul]
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun τ : ℝ => τ)
    (continuous_const.intervalIntegrable ..) (continuous_id.intervalIntegrable ..), integral_id]
  norm_num

end DomainsTest.Biology.Epidemiology.SIRIDistributedDelayRelapse
