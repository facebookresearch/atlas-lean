/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.MaximumTermRatioLimitErdosProblem227
import Mathlib.Order.Filter.AtTopBot.Archimedean

namespace MathlibExtTest.Analysis.MaximumTermRatioLimitErdosProblem227

open Filter Topology
open MathlibExt.Analysis.MaximumTermRatioLimitErdosProblem227Wanted

example :
    ∃ a : ℕ → ℂ, (∀ z : ℂ, Summable (fun n => a n * z ^ n)) ∧
      (∀ N : ℕ, ∃ n > N, a n ≠ 0) ∧
      ∃ L : ℝ, L ≠ 0 ∧
        Tendsto (fun n : ℕ => maxTerm a n / maxModulus a n) atTop (𝓝 L) := by
  have h := maximumTermRatioLimitIsZero_refuted
  simp only [maximumTermRatioLimitIsZero, not_forall] at h
  obtain ⟨a, ha, hs, L, hL, hne⟩ := h
  refine ⟨a, ha, ?_, L, hne, hL.comp tendsto_natCast_atTop_atTop⟩
  intro N
  obtain ⟨n, hn, hN⟩ := hs.exists_gt N
  exact ⟨n, hN, hn⟩

end MathlibExtTest.Analysis.MaximumTermRatioLimitErdosProblem227
