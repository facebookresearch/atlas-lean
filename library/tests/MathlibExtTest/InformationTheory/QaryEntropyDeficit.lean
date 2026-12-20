/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.QaryEntropyDeficit

open Real InformationTheory

namespace MathlibExtTest.InformationTheory.QaryEntropyDeficit

-- The binary deficit in nats is at least twice the squared displacement from one half.
example {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2) :
    binEntropy (1 / 2 - ε) ≤ log 2 - 2 * ε ^ 2 := by
  have h := normalized_qaryEntropy_le_one_sub_quadratic (q := 2) le_rfl
    (show 1 / 2 - ε ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
  simp only [qaryEntropy_two, Nat.cast_ofNat, div_le_iff₀ (log_pos one_lt_two)] at h
  convert h using 1
  field_simp; ring

-- The ternary upper endpoint p=1 lies to the right of the maximizer. Its nonzero deficit
-- tests both the global extension to the boundary and the base-three normalization.
example : log 2 / log 3 ≤ 1 - 2 / (9 * log 3) := by
  have h := normalized_qaryEntropy_le_one_sub_quadratic (q := 3) (by decide)
    (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  norm_num [qaryEntropy_one] at h
  convert h using 1
  ring

end MathlibExtTest.InformationTheory.QaryEntropyDeficit
