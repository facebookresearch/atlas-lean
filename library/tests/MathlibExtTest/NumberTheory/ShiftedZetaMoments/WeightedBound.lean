/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.WeightedBound

/-! # Empty and unshifted zeta products -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments Complex

example (β α : Fin 0 → ℝ) (t : ℝ) : weight β α t = 1 := by
  simp [weight]

example (t : ℝ) : weight (m := 1) (fun _ => 1) (fun _ => 0) t =
    ‖riemannZeta (1 / 2 + t * I)‖ ^ 2 := by
  simp [weight]

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
