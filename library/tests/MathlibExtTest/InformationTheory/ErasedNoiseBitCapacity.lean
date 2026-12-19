/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ErasedNoiseBitCapacity

open InformationTheory

-- For fair crossover noise the received bit by itself carries no information.
-- If the receiver also learns that noise bit half the time, capacity is half a bit.
example : ∃ J : PMF Bool → PMF (Bool × (Option Bool × Bool)),
    IsGreatest (Set.range (fun u => finiteMutualInformation (J u))) (1/2) ∧
    finiteMutualInformation (J (PMF.uniformFintype Bool)) = 1/2 := by
  let h : Set.Icc (0:ℝ) 1 := ⟨(2:ℝ)⁻¹, by norm_num, by norm_num⟩
  obtain ⟨J,_,_,cap,fair⟩ := erased_noise_bit_capacity h h
  have ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have v : 1 - h.val * Real.binEntropy h.val / Real.log 2 = 1/2 := by
    change 1-(2:ℝ)⁻¹*Real.binEntropy (2:ℝ)⁻¹/Real.log 2 = _
    rw [Real.binEntropy_two_inv, mul_div_cancel_right₀ _ ne];norm_num
  exact ⟨J,v ▸ cap,fair.trans v⟩
