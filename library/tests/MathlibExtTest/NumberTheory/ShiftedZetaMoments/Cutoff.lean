/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.Cutoff

/-! # Vanishing below the first prime and at an excluded square -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example {m : ℕ} (β α : Fin m → ℝ) : cutCoeff β α 0 2 = 0 := by
  simp [cutCoeff]

example {m : ℕ} (β α : Fin m → ℝ) (t : ℝ) :
    block (cutCoeff β α (Real.log 2)) {2} t = coeff β α (Real.log 2) 2 * wave 2 t := by
  norm_num [block, cutCoeff, Real.exp_log]

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
