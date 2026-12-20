/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SquarefreeTiltPanelCompletion
import Mathlib.Tactic

/-! # Independent completion of tilted score panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Theorem 2.21, p. 22. Vadhan uses independent repetitions. The squarefree score test separating pairwise information from realizable full independence is local. -/

namespace SquarefreeTiltPanelCompletionTest
open MathlibExt.Probability.SquarefreeTiltPanelCompletion Polynomial

example : let N : Fin 3 → ℚ[X] := fun _ ↦ C (1/2)
    let D : Fin 3 → ℚ[X] := fun i ↦ 1+C ((i.val:ℚ)+1)*X
    let H : ℚ[X] := 1-C (1/10)*X+X^2
    (H*pick N D (fun _ ↦ true)).coeff 1 < 0 := by
  dsimp only
  have pr : pick (fun _ : Fin 3 ↦ C (1/2:ℚ)) (fun i ↦ 1+C ((i.val:ℚ)+1)*X)
      (fun _ ↦ true) = C (1/8:ℚ) := by
    simp [pick,← C_pow]; norm_num
  rw [pr,coeff_mul_C,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul,coeff_one]; norm_num


end SquarefreeTiltPanelCompletionTest
