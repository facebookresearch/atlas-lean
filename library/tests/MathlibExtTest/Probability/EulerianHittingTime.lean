/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EulerianHittingTime
import Mathlib.Tactic

/-! # A one-way triangle with two extra holding darts at zero

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.5, Problem 2.10(3), pp. 44–45. This example is chosen here
to test nonreversible, nonregular edge balance. Starting at two and aiming at one, the visit
probability crosses one half between the second and third steps, without requiring the walk
to finish at one. -/

open Finset MathlibExt.Probability.EulerianHitting

private def darts (i j : Fin 3) : ℕ :=
  if i = 0 ∧ j = 0 then 2 else if j = i + 1 then 1 else 0

private theorem pos (i : Fin 3) : 0 < ∑ j, darts i j := by revert i; decide +kernel
private theorem balance (i : Fin 3) : ∑ j, darts j i = ∑ j, darts i j := by revert i; decide +kernel
private theorem conn : (weakSupport darts).Connected := by
  have eq : weakSupport darts = ⊤ := by
    ext i j; change (i ≠ j ∧ (0 < darts i j ∨ 0 < darts j i)) ↔ i ≠ j
    revert i j; decide +kernel
  rw [eq]; exact SimpleGraph.connected_top

-- Positive forward incidence without its reverse; outdegrees three and one coexist.
example : darts 0 1 = 1 ∧ darts 1 0 = 0 ∧ (∑ j, darts 0 j) = 3 ∧ (∑ j, darts 1 j) = 1 := by
  decide +kernel

example : hitMass darts 1 2 2 = 1 / 3 ∧ hitMass darts 1 2 3 = 5 / 9 := by
  have step := fun (i : Fin 3) (k : ℕ) ↦ (visit_rec darts 1 pos i k).2
  have init := fun (i : Fin 3) ↦ (visit_rec darts 1 pos i 0).1
  norm_num [show 3 = 2 + 1 by decide, show 2 = 1 + 1 by decide, step, init, darts,
    Fin.sum_univ_three, Fin.reduceFinMk]

example (z i : Fin 3) : 1 / 2 ≤ hitMass darts z i 20 := by
  apply median_bound darts z pos balance conn i; decide +kernel

-- With one vertex the target is already visited at horizon zero, despite positive loop degree.
example : 1 / 2 ≤ hitMass (fun _ _ : Unit ↦ 7) () () 0 := by
  rw [(visit_rec _ _ (fun _ ↦ by simp) _ 0).1]; norm_num
