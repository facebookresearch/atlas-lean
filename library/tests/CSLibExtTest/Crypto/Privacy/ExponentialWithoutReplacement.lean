/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Crypto.Privacy.ExponentialWithoutReplacement

/-!
# Tests for the exponential mechanism without replacement

* With the weights `1, 2, 3` on `Fin 3`, the ordered draw `[2, 0]` has value `1 / 6`, and the list
  `[1, 1]` has value `0`.
* For `ε ≥ 0`, two draws without replacement of the exponential mechanism with the score "is this
  my value" on `Fin 3` are `2 ε`-differentially private for any pair of databases.
* These two draws form a probability measure.
-/

open MeasureTheory Cslib.Crypto.Privacy

/-- With the weights `1, 2, 3` on `Fin 3`, the ordered draw `[2, 0]` has value `1 / 6`. -/
example : orderedDrawProb (fun r : Fin 3 ↦ ((r : ℕ) + 1 : ℝ)) Finset.univ [2, 0] = 1 / 6 := by
  simp only [orderedDrawProb_cons, orderedDrawProb_nil, Finset.mem_univ, Finset.mem_erase,
    ne_eq, Fin.reduceEq, not_false_eq_true, and_self, ↓reduceIte,
    Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
  norm_num

/-- With the weights `1, 2, 3` on `Fin 3`, the list `[1, 1]` has value `0`. -/
example : orderedDrawProb (fun r : Fin 3 ↦ ((r : ℕ) + 1 : ℝ)) Finset.univ [1, 1] = 0 := by
  simp [orderedDrawProb_cons]

/-- For `ε ≥ 0`, two draws without replacement of the exponential mechanism with the score "is this
my value" on `Fin 3` are `2 ε`-differentially private for any pair of databases. -/
example {ε : ℝ} (hε : 0 ≤ ε) :
    DifferentiallyPrivate (fun _ _ : Fin 3 ↦ True)
      (expMechWithoutReplacement ε 1 2 fun x r : Fin 3 ↦ if r = x then (1 : ℝ) else 0)
      (2 * ε) 0 := by
  have h := expMechWithoutReplacement_differentiallyPrivate (Adj := fun _ _ : Fin 3 ↦ True)
    (u := fun x r : Fin 3 ↦ if r = x then (1 : ℝ) else 0) hε one_pos
    (fun x y _ r ↦ by split_ifs <;> norm_num) 2
  simpa using h

/-- The two draws form a probability measure on the ordered pairs of `Fin 3`. -/
example (ε : ℝ) (x : Fin 3) : IsProbabilityMeasure
    (expMechWithoutReplacement ε 1 2 (fun x r : Fin 3 ↦ if r = x then (1 : ℝ) else 0) x) :=
  isProbabilityMeasure_expMechWithoutReplacement ε 1 (by simp) _ x
