/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.ODE.LinearFirstOrder

open Set

-- On the half-open interval `[0, 1)`, with initial point at the closed end, the solution of
-- `y' + y = 1`, `y(0) = 3` is unique; the derivative at `0` is one-sided.
example : ∃ f : ℝ → ℝ, f 0 = 3 ∧
    (∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt f (1 - 1 * f x) (Ico 0 1) x) ∧
    ∀ g : ℝ → ℝ, g 0 = 3 → (∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt g (1 - 1 * g x) (Ico 0 1) x) →
      EqOn g f (Ico 0 1) :=
  Real.existsUnique_linear_ode ordConnected_Ico ⟨le_rfl, zero_lt_one⟩ 3
    continuousOn_const continuousOn_const

-- The integrating factor formula with an interior initial point of an open interval and a
-- coefficient `1 / x` that is unbounded near the left end.
example : ∀ x ∈ Ioo (0 : ℝ) 2, HasDerivWithinAt (fun x ↦ Real.exp (-∫ s in (1 : ℝ)..x, 1 / s) *
    ((∫ t in (1 : ℝ)..x, Real.exp (∫ s in (1 : ℝ)..t, 1 / s) * t) + 5))
    (x - 1 / x * (Real.exp (-∫ s in (1 : ℝ)..x, 1 / s) *
      ((∫ t in (1 : ℝ)..x, Real.exp (∫ s in (1 : ℝ)..t, 1 / s) * t) + 5))) (Ioo 0 2) x :=
  (Real.hasDerivWithinAt_integrating_factor_solution ordConnected_Ioo
    ⟨zero_lt_one, one_lt_two⟩ 5 (p := fun s ↦ 1 / s) (q := id)
    (fun _s hs ↦ (continuousAt_const.div continuousAt_id hs.1.ne').continuousWithinAt)
    continuousOn_id).2
