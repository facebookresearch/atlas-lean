/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LargeAlphabetZyablov

open InformationTheory.LargeAlphabetZyablov Real Filter Set Topology

private theorem root_quarter : √(1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]

-- At quarter distance the optimizer is one half and the limiting product is one quarter.
example : (1 / 2 : ℝ) ∈ Icc (1 / 4) 1 ∧ singletonProduct (1 / 4) (1 / 2) = 1 / 4 ∧
    sSup (singletonProduct (1 / 4) '' Icc (1 / 4) 1) = 1 / 4 ∧
    Tendsto (fun q ↦ optimum q (1 / 4)) atTop (𝓝 (1 / 4)) := by
  have hd : (1 / 4 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  obtain ⟨hm, hw, hs⟩ := singleton_optimum hd
  have ht := optimum_tendsto hd
  rw [root_quarter] at hm hw hs ht
  norm_num at hw hs ht
  exact ⟨hm, hw, hs, ht⟩

-- The witness is feasible already for q=256. Use the logarithm base explicitly: ln2/ln256=1/8.
example : 1 / 8 ≤ rateAt 256 (1 / 4) (1 / 2) ∧
    rateAt 256 (1 / 4) (1 / 2) ≤ optimum 256 (1 / 4) := by
  have hd : (1 / 4 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have h := sqrt_witness (q := 256) (by decide) hd (by rw [root_quarter]; norm_num)
  rw [root_quarter] at h
  have he : log 256 = 8 * log 2 := by rw [show (256 : ℝ) = 2 ^ 8 by norm_num, log_pow]; norm_num
  have hg : log 2 / log 256 = 1 / 8 := by rw [he]; field_simp
  refine ⟨?_, h.2.1⟩
  calc (1 / 8 : ℝ) = (1 - 1 / 2)^2 - log 2 / log 256 := by rw [hg]; norm_num
       _ ≤ _ := h.1

-- The binary increasing branch stops at one half. A target of three quarters is infeasible.
example : optimum 2 (3 / 4) = 0 := optimum_empty (by decide) (by norm_num)

-- Endpoints use totalized division, not cancellation at zero.
example : singletonProduct 0 0 = 1 ∧ singletonProduct 1 1 = 0 := by norm_num [singletonProduct]
