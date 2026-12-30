/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.LargeReduction

/-! # Keeping the contribution from one prime -/

namespace MetaMathlibExt.Robin

example {n : ℕ} (hn : 0 < n) (hx : 450 ≤ Real.log n) (hu : Real.log n ≤ 480) :
    logSigma n + 0.48 * (31 : ℝ)⁻¹ ^ 2 ≤
      primeError (Real.log n) + Real.log (Real.log (Real.log n)) +
        Real.eulerMascheroniConstant := by
  have hs : ∀ p ∈ ({31} : Finset ℕ), p.Prime ∧ Real.sqrt (2 * Real.log n) < p ∧
      (p : ℝ) ≤ Real.log n / 2 := by
    intro p hp
    rw [Finset.mem_singleton.mp hp]
    refine ⟨by decide, ?_, ?_⟩
    · rw [Real.sqrt_lt (by linarith) (by norm_num)]
      push_cast
      linarith
    · push_cast
      linarith
  simpa using logSigma_add_saving hn rfl hx {31} hs

end MetaMathlibExt.Robin
