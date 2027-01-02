/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.TwoItemBins
import Mathlib.Tactic

/-! # Tests for packing bins of at most two items

The weights $1, 2, 3, 5, 8$ and the capacity $8$: greedy puts $8$ alone, then pairs $5$ with $1$ and
$3$ with $2$, three bins in all, and every packing uses at least three bins.

The first example has no hypothesis; the others hold for every packing of these weights. -/

namespace CSLibExtTest.Algorithms.Lean.TwoItemBins

open Cslib.Algorithms.Lean.TwoItemBins

-- the weights `1, 2, 3, 5, 8`, then `8`
private noncomputable def w : ℕ → ℝ := fun i => if i = 0 then 1 else if i = 1 then 2 else
  if i = 2 then 3 else if i = 3 then 5 else 8

private lemma w_mono : MonotoneOn w (Set.Iio 5) := by
  intro i hi j hj hij
  simp only [Set.mem_Iio] at hi hj
  interval_cases i <;> interval_cases j <;> norm_num [w] at hij ⊢

private lemma w_le : ∀ i < 5, w i ≤ 8 := by
  intro i hi
  interval_cases i <;> norm_num [w]

/-- Greedy pairs $1$ with $5$ and $2$ with $3$. -/
example : greedy w 8 5 = {(0, 3), (1, 2)} := by
  simp only [greedy]
  rw [greedyFrom.eq_def]
  norm_num [w]
  rw [greedyFrom.eq_def]
  norm_num [w]
  rw [greedyFrom.eq_def]
  norm_num [w]
  rw [greedyFrom.eq_def]
  norm_num

/-- Greedy is a packing, and every packing uses at least as many bins. -/
example {P : Finset (ℕ × ℕ)} (hP : IsPacking w 8 5 P) :
    IsPacking w 8 5 (greedy w 8 5) ∧ numBins 5 (greedy w 8 5) ≤ numBins 5 P :=
  ⟨isPacking_greedy w_le, numBins_greedy_le w_mono hP⟩

/-- A packing has at most two bins with two items here. -/
example {P : Finset (ℕ × ℕ)} (hP : IsPacking w 8 5 P) : P.card ≤ 2 := by
  have := two_mul_card_le hP
  omega

end CSLibExtTest.Algorithms.Lean.TwoItemBins
