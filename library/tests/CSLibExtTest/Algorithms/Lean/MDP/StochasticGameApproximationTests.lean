/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.StochasticGameApproximation
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-!
# Approximate dynamic programming for zero-sum stochastic games: tests

1. Matching pennies with a stopping chance: one state, the row player receives 1 when the two
   coins match, and play continues with probability 1/2. The value is 1. The pure row move 0 is
   1/2-optimal in the stage game of the value, so it guarantees at least
   1 - (1/2)/(1 - 1/2) = 0 in the limit; a column player who never matches holds it to exactly 0,
   so the bound is attained.
2. A two-state game with value (10/3, 14/3), estimates (3, 5) within 1/3, and the uniform lottery,
   which solves both stage games of the estimates exactly; the bound in the limit is
   10/3 - (2 · 1/2 · 1/3)/(1 - 1/2) = 8/3 at the first state.
-/

namespace Cslib.Algorithms.Lean.MarkovDecision.StochasticGameApproximationTests

open Cslib.Algorithms.Lean.MarkovDecision
open MathlibExt.GameTheory.StochasticValue MathlibExt.GameTheory.ZeroSumLP Convexity Matrix

-- The uniform lottery on two moves.
private noncomputable def half : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights (fun _ => 1/2) (by intro; norm_num) (by norm_num [Fin.sum_univ_two])

/-! ### Matching pennies with a stopping chance -/

-- The row player receives 1 when the coins match.
private def pennies (_ : Unit) (i j : Fin 2) : ℝ := if i = j then 1 else 0

-- Play continues with probability 1/2.
private noncomputable def stay (_ : Unit) (_ _ : Fin 2) (_ : Unit) : ℝ := 1/2

private theorem update_pennies_one : update pennies stay (fun _ => 1) = fun _ => 1 := by
  funext s
  apply (matrixGameValue_eq_of_certificate half half ?_ ?_).1
  · intro j; fin_cases j <;> norm_num [vecMul, dotProduct, pennies, stay, half, Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num [mulVec, dotProduct, pennies, stay, half, Fin.sum_univ_two]

-- The pure move 0 guarantees at least 0 in the limit against every history-dependent opponent.
example : ∀ Y h s, ∃ r, Filter.Tendsto
    (fun k => truncated pennies stay (fun _ _ => StdSimplex.single 0) Y k h s)
    Filter.atTop (nhds r) ∧ 0 ≤ r := by
  have h := ((truncated_ge_of_approxStage (q := 1/2) (fun _ => by decide) (fun _ => by decide)
    pennies stay (by norm_num) (fun _ _ _ _ => by norm_num [stay])
    (fun _ _ _ => by norm_num [stay]) update_pennies_one).1 (fun _ => 1)
    (fun _ => StdSimplex.single 0) 0 (1/2) (fun _ => by norm_num)
    (fun s j => by
      rw [update_pennies_one]
      fin_cases j <;> norm_num [pennies, stay, Fin.sum_univ_two, StdSimplex.weights_single,
        Finsupp.single_apply])).2
  intro Y hist s
  obtain ⟨r, hr, hle⟩ := h Y hist s
  exact ⟨r, hr, by norm_num at hle; linarith⟩

-- Against the column player who never matches, the pure move 0 receives exactly 0.
example (k : ℕ) (h : History (fun _ : Unit => 2) (fun _ => 2)) :
    truncated pennies stay (fun _ _ => StdSimplex.single 0) (fun _ _ => StdSimplex.single 1)
      k h () = 0 := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    simp only [truncated, ih, mul_zero, Finset.sum_const_zero, add_zero]
    norm_num [pennies, Fin.sum_univ_two, StdSimplex.weights_single, Finsupp.single_apply]

/-! ### A two-state game -/

-- At `false` the row player receives 2 when the coins match, at `true` always 3.
private def gain (s : Bool) (i j : Fin 2) : ℝ := if s then 3 else if i = j then 2 else 0

-- Play moves to the other state with probability 1/2 and otherwise stops.
private noncomputable def go (s : Bool) (_ _ : Fin 2) (t : Bool) : ℝ := if t = !s then 1/2 else 0

private noncomputable def value : Bool → ℝ := fun s => if s then 14/3 else 10/3

private noncomputable def estimate : Bool → ℝ := fun s => if s then 5 else 3

private theorem update_value : update gain go value = value := by
  funext s
  cases s
  · apply (matrixGameValue_eq_of_certificate half half ?_ ?_).1
    · intro j; fin_cases j <;> norm_num [vecMul, dotProduct, gain, go, half, value,
        Fin.sum_univ_two, Fintype.sum_bool]
    · intro i; fin_cases i <;> norm_num [mulVec, dotProduct, gain, go, half, value,
        Fin.sum_univ_two, Fintype.sum_bool]
  · apply (matrixGameValue_eq_of_certificate half half ?_ ?_).1
    · intro j; fin_cases j <;> norm_num [vecMul, dotProduct, gain, go, half, value,
        Fin.sum_univ_two, Fintype.sum_bool]
    · intro i; fin_cases i <;> norm_num [mulVec, dotProduct, gain, go, half, value,
        Fin.sum_univ_two, Fintype.sum_bool]

private theorem update_estimate : update gain go estimate = fun s => if s then 9/2 else 7/2 := by
  funext s
  cases s
  · apply (matrixGameValue_eq_of_certificate half half ?_ ?_).1
    · intro j; fin_cases j <;> norm_num [vecMul, dotProduct, gain, go, half, estimate,
        Fin.sum_univ_two, Fintype.sum_bool]
    · intro i; fin_cases i <;> norm_num [mulVec, dotProduct, gain, go, half, estimate,
        Fin.sum_univ_two, Fintype.sum_bool]
  · apply (matrixGameValue_eq_of_certificate half half ?_ ?_).1
    · intro j; fin_cases j <;> norm_num [vecMul, dotProduct, gain, go, half, estimate,
        Fin.sum_univ_two, Fintype.sum_bool]
    · intro i; fin_cases i <;> norm_num [mulVec, dotProduct, gain, go, half, estimate,
        Fin.sum_univ_two, Fintype.sum_bool]

-- The uniform lottery, which solves the stage games of the estimates, guarantees at least 8/3
-- from the first state in the limit.
example : ∀ Y h, ∃ r, Filter.Tendsto
    (fun k => truncated gain go (fun _ _ => half) Y k h false) Filter.atTop (nhds r) ∧
      8/3 ≤ r := by
  have h := ((truncated_ge_of_approxStage (q := 1/2) (fun _ => by decide) (fun _ => by decide)
    gain go (by norm_num) (fun s i j t => by unfold go; split <;> norm_num)
    (fun s i j => by cases s <;> norm_num [go, Fintype.sum_bool]) update_value).1 estimate
    (fun _ => half) (1/3) 0 (fun t => by cases t <;> norm_num [estimate, value, abs_le])
    (fun s j => by
      rw [update_estimate]
      cases s <;> fin_cases j <;> norm_num [gain, go, half, estimate, Fin.sum_univ_two,
        Fintype.sum_bool])).2
  intro Y hist
  obtain ⟨r, hr, hle⟩ := h Y hist false
  exact ⟨r, hr, by norm_num [value] at hle; linarith⟩

end Cslib.Algorithms.Lean.MarkovDecision.StochasticGameApproximationTests
