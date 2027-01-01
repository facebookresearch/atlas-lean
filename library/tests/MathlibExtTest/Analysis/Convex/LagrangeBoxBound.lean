/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.LagrangeBoxBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the Lagrangian bound for box-constrained weighted sums -/

namespace MathlibExtTest.Analysis.Convex.LagrangeBoxBound

open Finset

-- With `λ = 2`, values `3` and `1`, capacities `1` and total at most `1`: `∑ x f ≤ 2 + 1`.
example (x : Fin 2 → ℝ) (hx : ∀ v ∈ (univ : Finset (Fin 2)), 0 ≤ x v ∧ x v ≤ 1)
    (hQ : ∑ v, x v ≤ 1) : ∑ v, x v * (if v = 0 then 3 else 1) ≤ 3 := by
  have := sum_mul_le_lagrangian univ x (fun _ => 1) (fun v => if v = 0 then 3 else 1) 1 2
    (by norm_num) hx hQ
  norm_num [Fin.sum_univ_two] at this ⊢
  linarith

-- With `λ = 0` the bound is the sum of the capacities times the positive parts of the values.
example (x U f : Fin 3 → ℤ) (hx : ∀ v ∈ (univ : Finset (Fin 3)), 0 ≤ x v ∧ x v ≤ U v) :
    ∑ v, x v * f v ≤ 0 * ∑ v, x v + ∑ v, U v * max 0 (f v - 0) :=
  sum_mul_le_lagrangian univ x U f (∑ v, x v) 0 le_rfl hx le_rfl

end MathlibExtTest.Analysis.Convex.LagrangeBoxBound
