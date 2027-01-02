/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BoltzmannOperator

/-!
# Boltzmann softmax operator tests

At inverse temperature `0` the operator is the mean of the entries, a constant vector is fixed,
and on an empty index type the operator is the empty sum `0`. The closed form on a vector with
one possibly nonzero entry is checked with two coordinates, the expansion is instantiated at
`β = 1`, `a = 2`, `b = 3`, and the failure of the `1`-Lipschitz property is instantiated for a
negative inverse temperature. With one coordinate the operator is the identity, so the
hypothesis `2 ≤ n` cannot be dropped.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.BoltzmannOperatorTests

open Cslib.Algorithms.Lean.MarkovDecision Real

-- At `β = 0` the operator is the mean of the entries.
example (x : Fin 3 → ℝ) : boltzmannOperator 0 x = (x 0 + x 1 + x 2) / 3 := by
  simp only [boltzmannOperator, softmax, zero_smul, Pi.zero_apply, exp_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Fin.sum_univ_three]
  ring

-- On an empty index type the operator is the empty sum `0`.
example (β : ℝ) (x : Fin 0 → ℝ) : boltzmannOperator β x = 0 := by
  simp [boltzmannOperator]

-- A constant vector is fixed.
example (β c : ℝ) : boltzmannOperator β (fun _ : Fin 2 => c) = c := by
  have h : (0 : ℝ) < exp (β * c) := exp_pos _
  simp only [boltzmannOperator, softmax, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  field_simp

-- The closed form with two coordinates: `a e^{βa} / (e^{βa} + 1)`.
example (β a : ℝ) :
    boltzmannOperator β (Pi.single (0 : Fin 2) a) = a * exp (β * a) / (exp (β * a) + 1) := by
  rw [boltzmannOperator_single]
  norm_num

-- The expansion at `β = 1` with two coordinates, `a = 2` and `b = 3`: the condition
-- `n - 1 ≤ e^{βa} (βa - 1)` reads `1 ≤ e^2`.
example :
    dist (Pi.single 0 2 : Fin 2 → ℝ) (Pi.single 0 3) <
      dist (boltzmannOperator 1 (Pi.single 0 2 : Fin 2 → ℝ))
        (boltzmannOperator 1 (Pi.single 0 3 : Fin 2 → ℝ)) := by
  refine dist_lt_dist_boltzmannOperator_single one_pos (by simp) 0 (by norm_num) ?_
  norm_num

-- A negative inverse temperature (a softmin weighting) with three coordinates.
example : ¬ LipschitzWith 1 (boltzmannOperator (ι := Fin 3) (-1)) :=
  not_lipschitzWith_one_boltzmannOperator (by norm_num) (by simp)

-- With one coordinate the operator is the identity, hence `1`-Lipschitz.
example (β : ℝ) (x : Fin 1 → ℝ) : boltzmannOperator β x = x 0 := by
  have h : (0 : ℝ) < exp (β * x 0) := exp_pos _
  simp only [boltzmannOperator, softmax, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_one]
  field_simp

example (β : ℝ) : LipschitzWith 1 (boltzmannOperator (ι := Fin 1) β) := by
  have h : boltzmannOperator (ι := Fin 1) β = fun x => x 0 := by
    funext x
    have : (0 : ℝ) < exp (β * x 0) := exp_pos _
    simp only [boltzmannOperator, softmax, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_one]
    field_simp
  rw [h]
  exact LipschitzWith.eval 0

end Cslib.Algorithms.Lean.MarkovDecision.BoltzmannOperatorTests
