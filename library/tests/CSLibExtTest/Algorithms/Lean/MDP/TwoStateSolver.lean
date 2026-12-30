/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public meta import Mathlib.Algebra.Order.Field.Rat
public meta import Mathlib.Data.Fin.VecNotation

/-!
# A two-state linear solver for executed MDP tests

`solveTwoState γ K b` solves the system `x = b + γ K x` on two states over `ℚ`, that is
`(I - γ K) x = b`, by Cramer's rule. The executed MDP tests on two states share it: they solve for
values with `K` the transition matrix of a policy, and for discounted occupancies with `K`
transposed. The run below checks on a fixture that the result solves the system, and throws
otherwise.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.TwoStateSolver

/-- The solution of `x = b + γ K x` on two states over `ℚ`, by Cramer's rule. -/
public meta def solveTwoState (γ : ℚ) (K : Fin 2 → Fin 2 → ℚ) (b : Fin 2 → ℚ) : Fin 2 → ℚ :=
  let a00 := 1 - γ * K 0 0
  let a01 := -(γ * K 0 1)
  let a10 := -(γ * K 1 0)
  let a11 := 1 - γ * K 1 1
  let det := a00 * a11 - a01 * a10
  ![(b 0 * a11 - a01 * b 1) / det, (a00 * b 1 - b 0 * a10) / det]

#eval do
  let γ : ℚ := 4 / 5
  let K : Fin 2 → Fin 2 → ℚ := ![![3/4, 1/4], ![1/3, 2/3]]
  let b : Fin 2 → ℚ := ![2, -1]
  let x := solveTwoState γ K b
  for i in [(0 : Fin 2), 1] do
    unless x i == b i + γ * (K i 0 * x 0 + K i 1 * x 1) do
      throw (IO.userError "the two-state solver does not solve its system")
  IO.println "two-state solver: the result solves its system"

end Cslib.Algorithms.Lean.MarkovDecision.TwoStateSolver
