/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.Combinatorics.Additive.SidonIdealExistsIsSidonCardGtCbrtMulLog

/-! # Tests for the uniform Sidon lower bound -/

namespace MathlibExtTest.Combinatorics.Additive.SidonIdealExistsIsSidonCardGtCbrtMulLog

open Filter MetaMathlibExt

/-- Strictness at `1` forces membership, and the same set has unbounded initial counts. -/
example : ∃ A : Set ℕ, A.IsSidon ∧ 1 ∈ A ∧ A.Infinite := by
  obtain ⟨A, hA, c, hc, h⟩ := exists_isSidon_card_gt_cbrt_mul_log
  refine ⟨A, hA, ?_, ?_⟩
  · have hpos : 0 < (A ∩ Set.Icc 1 1).ncard := by
      simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 3 ≠ 0)] using h 1 le_rfl
    simpa using Set.nonempty_of_ncard_ne_zero hpos.ne'
  · intro hfin
    have hlim : Tendsto (fun n : ℕ => c * ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hc <| (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop 1).and
      (hlim.eventually (eventually_ge_atTop (A.ncard : ℝ)))).exists
    have hle : (A ∩ Set.Icc 1 n).ncard ≤ A.ncard := Set.ncard_le_ncard Set.inter_subset_left hfin
    exact (hn'.trans_lt (h n hn)).not_ge (by exact_mod_cast hle)

end MathlibExtTest.Combinatorics.Additive.SidonIdealExistsIsSidonCardGtCbrtMulLog
