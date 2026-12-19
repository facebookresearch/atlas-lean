/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ConditionalXorSmallEntropy

open InformationTheory InformationTheory.ConditionalXorSmallEntropy Real
private noncomputable def coin (p : ℝ) (hp : p ∈ Set.Icc 0 1) :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool]; simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2)]; simp)


-- On the rare true flag the bit is fair. Otherwise it is deterministically TRUE (not false).
private noncomputable def row : Bool → PMF Bool
  | false => PMF.pure true
  | true => coin (1 / 2) (by constructor <;> norm_num)

-- For any flag law, including zero-mass flags, the parent entropy is its true mass d.
-- Only two deterministic rows produce a deterministic XOR, so the exact child entropy is
-- 2d−d². Its growth factor for small positive d is 2−d, without every row having low entropy.
private theorem mixture (μ : PMF Bool) : let d := (μ true).toReal
    finiteConditionalEntropy (channelJoint row μ) = d ∧
      finiteConditionalEntropy (observedXor μ row) = 2 * d - d^2 := by
  intro d
  have hs := μ.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at hs
  have hr := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_add (μ.apply_ne_top _) (μ.apply_ne_top _), ENNReal.toReal_one] at hr
  have hf : (μ false).toReal = 1 - d := by dsimp [d]; linarith
  have ht : (row true true).toReal = 1 / 2 := by norm_num [row, coin, PMF.ofFintype_apply]
  have ho : (row false true).toReal = 1 := by simp [row, PMF.pure_apply]
  obtain ⟨h₁, h₂⟩ := posterior_values μ row
  rw [h₁, h₂]; simp only [Fintype.sum_bool, ht, ho, hf, binEntropy_one]
  change _ = d ∧ _ = 2 * d - d^2
  have hl : binEntropy (1 / 2) = log 2 := by rw [one_div, binEntropy_two_inv]
  constructor <;> norm_num [hl, d]; field_simp [(log_pos one_lt_two).ne']; ring

-- Concrete rare-fair example: parent 1/8 bit, child 15/64 bits (not 1/4 or 1/64).
example : let μ := coin (1 / 8) (by constructor <;> norm_num)
    finiteConditionalEntropy (channelJoint row μ) = 1 / 8 ∧
    finiteConditionalEntropy (observedXor μ row) = 15 / 64 := by
  intro μ; obtain ⟨ha, hb⟩ := mixture μ; rw [ha, hb]; norm_num [μ, coin, PMF.ofFintype_apply]
