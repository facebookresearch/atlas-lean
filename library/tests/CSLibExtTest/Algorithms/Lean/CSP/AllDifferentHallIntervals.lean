/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.CSP.AllDifferentHallIntervals
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for Hall and overloaded intervals

With the domains $\{0\}$, $\{0, 1\}$ and $\{1\}$ of three variables, the interval $[0, 1]$ contains
all three domains and is overloaded, so no injective choice from the hulls exists; the interval
$[0, 0]$ contains one domain and is a Hall interval, whose value $0$ goes to the first variable in
the injective choice $0, 1$ for the two variables with domains $\{0\}$ and $\{0, 1\}$.
-/

public section

namespace CSLibExtTest.Algorithms.Lean.CSP.AllDifferentHallIntervals

open Cslib.Algorithms.Lean.AllDifferent

example : IsOverloadedInterval (p := 3) (v := 2) ![[0], [0, 1], [1]] 0 1 := by
  rw [isOverloadedInterval_iff]
  decide

example : ¬ ∃ f : Fin 3 → Fin 2,
    (∀ i, ∃ y ∈ (![[0], [0, 1], [1]] : Fin 3 → List (Fin 2)) i,
      ∃ z ∈ (![[0], [0, 1], [1]] : Fin 3 → List (Fin 2)) i, y ≤ f i ∧ f i ≤ z) ∧
      Function.Injective f :=
  not_exists_of_isOverloadedInterval (a := 0) (b := 1) (by
    rw [isOverloadedInterval_iff]
    decide)

example : IsHallInterval (p := 2) (v := 2) ![[0], [0, 1]] 0 0 := by
  rw [isHallInterval_iff]
  decide

example : (Finset.univ.filter fun i : Fin 2 =>
    ∀ x ∈ (![[0], [0, 1]] : Fin 2 → List (Fin 2)) i, 0 ≤ x ∧ x ≤ 0).image (fun i => i) =
      Finset.Icc 0 0 :=
  image_eq_Icc_of_isHallInterval (by rw [isHallInterval_iff]; decide)
    (fun i => ⟨i, by fin_cases i <;> simp, i, by fin_cases i <;> simp, le_rfl, le_rfl⟩)
    Function.injective_id

end CSLibExtTest.Algorithms.Lean.CSP.AllDifferentHallIntervals
