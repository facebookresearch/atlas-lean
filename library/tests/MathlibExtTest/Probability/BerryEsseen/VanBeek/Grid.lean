/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.Grid
import MathlibExt.Probability.BerryEsseenConstant

/-!
The grid estimate at ratio one half suffices for four symmetric
Bernoulli terms. The order-one inequality bounds the slack below.
-/

namespace BerryEsseen.VanBeek

open BerryEsseenModel BerryEsseenConstant

example (hg : GridBound (1 / 2)) :
    kolmogorovError symmetricBernoulliLaw 4 ≤ 7975 / 10000 * (1 / 2) := by
  refine error_of_grid symmetricBernoulli_isStandardized ?_ (by norm_num) hg
  rw [symmetricBernoulli_thirdMoment]
  have hs : Real.sqrt 4 = 2 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  norm_num [hs]

example {δ : ℝ} (hg : GridBound δ) :
    ∃ C : ℝ, -(9 / 10) ≤ C ∧ envelope δ (1 / 2) ≤ 2 * (9 / 10) + C := by
  obtain ⟨C, h⟩ := hg
  refine ⟨C, ?_, ?_⟩
  · have h₁ := h 1 (by decide)
    simp at h₁
    linarith
  simpa [show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide] using h 2 (by decide)

end BerryEsseen.VanBeek
