/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ClosedLemniscate

/-! # Tests for closed lemniscates of complex polynomials -/

namespace MathlibExtTest.Analysis.ClosedLemniscate

open MathlibExt.Analysis.LemniscateLargeComponentsErdosProblem511Wanted

/-- Membership in the closed lemniscate is the bound `|f(z)| ≤ 1`. -/
example (f : Polynomial ℂ) (z : ℂ) : z ∈ closedLemniscate f ↔ ‖f.eval z‖ ≤ 1 := Iff.rfl

/-- The origin lies in the closed lemniscate of `z`. -/
example : (0 : ℂ) ∈ closedLemniscate Polynomial.X := by
  simp [closedLemniscate]

/-- The point `2` does not lie in the closed lemniscate of `z`. -/
example : (2 : ℂ) ∉ closedLemniscate Polynomial.X := by
  simp only [closedLemniscate, Set.mem_ofPred_eq, Polynomial.eval_X, not_le]
  norm_num

end MathlibExtTest.Analysis.ClosedLemniscate
