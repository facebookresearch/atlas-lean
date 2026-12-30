/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds
import MathlibExt.Probability.AntiferromagneticIsingGlauberMixingAIMProbabilityProblem32

namespace MathlibExtTest.Probability.AntiferromagneticIsingGlauberMixingAIMProbabilityProblem32

open MathlibExt.Probability.AntiferromagneticIsingGlauberMixingAIMProbabilityProblem32Wanted
open MathlibExt.Probability.MarkovMixing

example (β : ℝ) (hb : 0 < β) (ht : Real.tanh β < 1/2) :
    ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 →
        IsMixedAt (glauberMatrix G β) (isingGibbs G β) ⌈C * n * Real.log n⌉₊ := by
  apply antiferromagneticIsingFastMixing_holds 3 le_rfl β hb
  norm_num
  linarith

-- Here tanh β = 3/7, so the tree threshold holds even though 3 tanh β exceeds one.
example :
    let β := Real.log (5 / 2) / 2
    let G : SimpleGraph (Fin 4) := ⊤
    ∃ C : ℝ, IsMixedAt (glauberMatrix G β) (isingGibbs G β) ⌈C * 4 * Real.log 4⌉₊ := by
  intro β G
  have hb : 0 < β := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have ht : ((3 : ℕ) - 1 : ℝ) * Real.tanh β < 1 := by
    unfold β
    rw [Real.tanh_eq_one_sub_two_div, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      Real.exp_log (by norm_num)]
    norm_num
  obtain ⟨C, hC⟩ := antiferromagneticIsingFastMixing_holds 3 le_rfl β hb ht
  have hd : G.IsRegularOfDegree 3 := by
    intro i
    simp [G]
  exact ⟨C, by simpa using hC 4 G hd⟩

end MathlibExtTest.Probability.AntiferromagneticIsingGlauberMixingAIMProbabilityProblem32
