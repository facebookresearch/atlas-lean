/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.HeritabilityBias

open ProbabilityTheory WantedExt.Biology.HeritabilityBiasWanted

-- At a zero mean, conditioning doubles the bias of replacing negatives by zero.
example : truncationBias 0 1 = 1 / Real.sqrt (2 * Real.pi) ∧
    discardingBias 0 1 = 2 / Real.sqrt (2 * Real.pi) := by
  obtain ⟨_, _, ht, _, _, _, hd, _⟩ :=
    heritability_bias_truncation_discarding 0 1 le_rfl zero_lt_one
  exact ⟨ht rfl, by simpa using (hd rfl).1⟩

-- A nonunit scale tests both the cubic prefactor and the exponent in the positive-mean bound.
example : 0 < truncationBias 1 2 ∧
    truncationBias 1 2 ≤ 8 / Real.sqrt (2 * Real.pi) * Real.exp (-1 / 8) ∧
    truncationBias 1 2 / cdf (gaussianReal 0 1) (1 / 2) < discardingBias 1 2 := by
  obtain ⟨_, hb, _, _, _, _, _, hlt⟩ := heritability_bias_truncation_discarding 1 2
    zero_le_one (by norm_num)
  obtain ⟨hpos, hupper⟩ := hb zero_lt_one
  exact ⟨hpos, by norm_num at hupper ⊢; exact hupper, hlt zero_lt_one⟩

-- With a constant negative estimate the selection event is empty; no positive-mass
-- conditioning formula applies, but the two bias definitions still have a value.
example : truncationBias (-1) 0 = 1 ∧ discardingBias (-1) 0 = 1 := by
  norm_num [truncationBias, discardingBias, ProbabilityTheory.cond]
