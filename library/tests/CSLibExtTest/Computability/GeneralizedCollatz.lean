/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.GeneralizedCollatz

/-! # Tests of the generalized Collatz evaluator and orbit problem -/

open GeneralizedCollatz

private def oneRow (a b : ℚ) : Table := ⟨1, by decide, fun _ ↦ a, fun _ ↦ b⟩

-- Testing just the first two outputs would accept `2 - n`.
example : (oneRow (-1) 2).value 0 = 2 ∧ (oneRow (-1) 2).value 1 = 1 ∧
    (oneRow (-1) 2).value 3 = -1 ∧ ¬ (oneRow (-1) 2).Admissible := by decide +kernel

-- The initial value and the increment must separately be integral.
example : ¬ (oneRow 1 (1 / 2)).Admissible ∧ ¬ (oneRow (1 / 2) 0).Admissible := by decide +kernel

-- It is not enough that all outputs are integral: the input zero counts as well.
example : (oneRow 1 (-1)).value 0 = -1 ∧ ¬ (oneRow 1 (-1)).Admissible := by decide +kernel

-- A negative fractional intercept is legal on the odd row: there the rule is (n - 1)/2.
private def halve : Input :=
  ⟨⟨2, by decide, fun _ ↦ 1 / 2, fun i ↦ if i.val = 0 then 0 else -(1 / 2)⟩, by decide +kernel⟩

example : problem.step halve 0 = 0 ∧ problem.step halve 1 = 0 ∧
    problem.step halve 6 = 3 ∧ problem.step halve 7 = 3 := by decide +kernel

private theorem step_halve (n : ℕ) : problem.step halve n = n / 2 := by
  change (halve.val.initial (halve.val.residue n)).num.toNat +
    (halve.val.increment (halve.val.residue n)).num.toNat * (n / 2) = _
  have rows : ∀ i : Fin 2, (halve.val.initial i).num.toNat = 0 ∧
      (halve.val.increment i).num.toNat = 1 := by decide +kernel
  obtain ⟨h₀, h₁⟩ := rows (halve.val.residue n)
  rw [h₀, h₁, one_mul, zero_add]

-- Every positive starting value reaches one, but zero never does. In particular the
-- orbit property must neither include the zero start nor require positive outputs.
example : halve ∈ problem.yes ∧ ∀ k : ℕ, (problem.step halve)^[k] 0 ≠ 1 := by
  constructor
  · apply (problem.mem_yes halve).mpr
    intro x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      intro hx
      by_cases h : x = 1
      · exact ⟨0, h⟩
      obtain ⟨k, hk⟩ := ih (x / 2) (by omega) (by omega)
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, step_halve]; exact hk⟩
  · intro k
    rw [Function.iterate_fixed (show problem.step halve 0 = 0 by decide +kernel)]
    decide

-- The ordinary client gets a natural function on raw data from its all-input law,
-- without choosing natural witnesses in the evaluator or resolving a decision instance.
example (T : Table) (f : ℕ → ℕ) (h : ∀ n, (f n : ℚ) = T.value n) :
    ∃ c : T.Admissible, problem.step ⟨T, c⟩ = f := by
  have spec := problem.represents_iff T f
  exact spec.mp h

example (C : Input) (n : ℕ) :
    (problem.step C n : ℚ) =
      C.val.slope (C.val.residue n) * n + C.val.intercept (C.val.residue n) :=
  problem.step_spec C n

example (T : Table) : decide T.Admissible = true ↔ ∀ n, ∃ y : ℕ, (y : ℚ) = T.value n := by
  have criterion := problem.admissible_iff T
  simpa using criterion

private def identityInput : Input := ⟨oneRow 1 0, by decide +kernel⟩

-- This is a genuine no-instance: every iterate fixes the positive start 2.
example : identityInput ∉ problem.yes := by
  intro h
  obtain ⟨k, hk⟩ := (problem.mem_yes identityInput).mp h 2 (by decide)
  have hfix : problem.step identityInput 2 = 2 := by decide +kernel
  rw [Function.iterate_fixed hfix] at hk
  contradiction

example (k n : ℕ) : (problem.step classicalInput)^[k] n = Nat.collatzIterate k n := by
  have iterates := problem.classical_iterate k
  exact congrFun iterates n

example : problem.step classicalInput 0 = 0 ∧ problem.step classicalInput 3 = 10 ∧
    problem.step classicalInput 10 = 5 ∧ (problem.step classicalInput)^[7] 3 = 1 := by
  decide +kernel
