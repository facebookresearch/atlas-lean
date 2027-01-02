/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.EarthScience.LagrangeLaplaceModes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the Lagrange–Laplace normal modes -/

open WantedExt.EarthScience.SecularResonantOrbitalStabilityWanted
open Matrix

-- The empty system requires no nonempty index type or distinct eigenvalues.
example : ∃ (P Q : Matrix (Fin 0) (Fin 0) ℝ) (d : Fin 0 → ℝ),
    P * Q = 1 ∧ Q * P = 1 ∧ Q * secularA 1 0 0 0 * P = diagonal d := by
  have h := lagrange_laplace_normal_modes (N := 0) 1 1 0 0 0 zero_lt_one zero_lt_one
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun {i} => Fin.elim0 i)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  exact h.1 _ (Set.mem_insert _ _)

-- One planet: the weight is one, so the bound has no scale factor.
example (x y : ℝ → Fin 1 → ℝ)
    (hx : ∀ t, HasDerivAt x (secularA 1 1 1 1 *ᵥ y t) t)
    (hy : ∀ t, HasDerivAt y (-(secularA 1 1 1 1 *ᵥ x t)) t) (t : ℝ) :
    x t 0 ^ 2 + y t 0 ^ 2 ≤ x 0 0 ^ 2 + y 0 0 ^ 2 := by
  have h := lagrange_laplace_secular_stability (N := 1) (1 / 2) 1 1 1 1 (by norm_num)
    zero_lt_one (fun _ => zero_lt_one) (fun _ => zero_lt_one) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => zero_lt_one) (by intro j; norm_num)
  have he := h.2.2.2.2 x y 0 0 hx hy (by simp) (by simp) t
  simpa [secularLambda] using (he.2.2 0).1

-- Unequal axes: the two off-diagonal entries have different row weights.
example :
    let A := secularA 1 ![15, 7] ![1, 2] ![4, 1]
    60 * A 0 1 = 28 * A 1 0 := by
  have h := lagrange_laplace_normal_modes 1 1 ![15, 7] ![1, 2] ![4, 1]
    zero_lt_one zero_lt_one (by intro j; fin_cases j <;> norm_num)
    (by intro j; fin_cases j <;> norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by intro j; fin_cases j <;> norm_num) (by intro j; fin_cases j <;> norm_num)
  have he := h.2.2.1.apply 1 0
  rw [diagonal_mul, diagonal_mul] at he
  norm_num [secularLambda] at he
  exact he
