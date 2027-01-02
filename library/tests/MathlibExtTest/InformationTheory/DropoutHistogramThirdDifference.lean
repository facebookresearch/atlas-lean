/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DropoutHistogramThirdDifference
import Mathlib.Tactic

open InformationTheory

-- Two schedules with row and column loads 2,2,1,1: a switch moves one occupied high/high cell.
-- The excess for any charge, not just a threshold or a moment, can be read without simulating loss.
private def first : Fin 4 → Fin 4 → Bool := fun i j => decide ((i<2 ∧ j<2) ∨ (2 ≤ i ∧ i=j))
private def second : Fin 4 → Fin 4 → Bool := fun i j =>
  if (i=0 ∧ j=0) ∨ (i=2 ∧ j=2) then false else if (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) then true else first i j

example (f : ℤ → ℝ) :
    let e := fun b : Bool => if b then (1:ℤ) else 0
    let bill := fun (G : Fin 4 → Fin 4 → Bool) => ∑ i, ∑ j,
      f ((∑ k,e (G i k))+(∑ k,e (G k j))-e (G i j))
    bill first-bill second=f 1-3*f 2+3*f 3-f 4 := by
  let high := fun i : Fin 4 => decide (i<2)
  have h := dropout_histogram_third_difference first second high high 1 1
    (by decide) (by decide)
  have r := h.1 f
  let count := fun (G : Fin 4 → Fin 4 → Bool) =>
    ∑ i,∑ j,if high i && high j && G i j then (1:ℝ) else 0
  have a : count first=4 := by dsimp [count]; simp only [Fin.sum_univ_succ]; norm_num [high,first]
  have b : count second=3 := by
    dsimp [count]; simp only [Fin.sum_univ_succ]; norm_num [high,first,second]
  dsimp only at r ⊢
  change _=(count first-count second)*_ at r
  rw [a,b] at r
  convert r using 1; norm_num
