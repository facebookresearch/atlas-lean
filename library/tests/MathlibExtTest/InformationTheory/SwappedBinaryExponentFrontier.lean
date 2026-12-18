/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SwappedBinaryExponentFrontier

open InformationTheory Real Set MathlibExt.InformationTheory

-- Where the two exponent coordinates agree, the threshold type is exactly one half;
-- the diagonal intersection is unique, not a whole segment.
example (e : ℝ) : (∃ x ∈ Icc (1/3:ℝ) (2/3),
    bernoulliKL x (1/3) = e ∧ bernoulliKL x (2/3) = e) ↔
    e = log 3 - (3/2)*log 2 := by
  rw [swapped_binary_exponent_frontier.2.2 e e]
  have hh : binEntropy (1/2:ℝ) = log 2 := by simp [one_div]
  simp only [sub_self,zero_div,add_zero,abs_zero,hh]
  have hp := log_pos (by norm_num : (1:ℝ)<2)
  constructor
  · rintro ⟨_,z⟩;linarith only [z]
  · intro z;exact ⟨by linarith,by linarith only [z]⟩
