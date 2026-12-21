/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Real.IrrationalOfIntLinearForms

open Filter Topology

-- A finite prefix of zero errors can be discarded before applying the criterion.
example (x : ℝ) (p q : ℕ → ℤ)
    (h : Tendsto (fun n => |(q n : ℝ) * x - (p n : ℝ)|) atTop (𝓝 0))
    (hne : ∀ᶠ n in atTop, (q n : ℝ) * x - (p n : ℝ) ≠ 0) : Irrational x := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hne
  apply irrational_of_tendsto_int_linear_forms (p := fun n => p (n + N)) (q := fun n => q (n + N))
  · exact h.comp (tendsto_add_atTop_nat N)
  · intro n
    exact hN (n + N) (Nat.le_add_left N n)
