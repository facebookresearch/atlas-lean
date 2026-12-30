/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.Converse

/-! # Consequences of Robin's strict inequalities for all natural numbers above 5040 -/

namespace MetaMathlibExt.Robin

variable (h : ∀ n : ℕ, 5040 < n → (ArithmeticFunction.sigma 1 n : ℝ) <
  Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n))

include h in
example : MeasureTheory.IntegrableOn (fun x => cutError x * x ^ (-(3 / 4 : ℝ))) (Set.Ioi 1) := by
  obtain ⟨C, _, hC⟩ := majorant_of_robin h
  exact integrable_of_majorant hC (by norm_num)

include h in
example {z : ℂ} (hz : z.re = 3 / 4) : riemannZeta z ≠ 0 := by
  intro he
  have hn : ¬∃ n : ℕ, z = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    norm_num [Complex.mul_re] at hz
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have := rh_of_robin h z he hn (by rintro rfl; norm_num at hz)
  linarith

end MetaMathlibExt.Robin
