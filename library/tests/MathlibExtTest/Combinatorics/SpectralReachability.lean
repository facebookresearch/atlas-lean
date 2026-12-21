/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SpectralReachability
import Mathlib.Tactic.FinCases

/-! # Equality at one step and exact communication at two steps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.5, Problem 4.2(3), p. 122, asks for a diameter bound.
These examples separate distance from exact time and test the strict threshold on the triangle. -/

open MathlibExt.Combinatorics MathlibExt.Combinatorics.SpectralReachability
open Finset Matrix

private def tri : RotationMap (Fin 3) Bool where
  rot p := if p.2 then (finRotate 3 p.1, false) else ((finRotate 3).symm p.1, true)
  rot_rot := by rintro ⟨i, b⟩; cases b <;> simp

private lemma tri_spec : tri.IsNDLambdaGraph (1 / 2) := by
  have e : tri.adjMatrix = (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ := by
    ext i j
    have cnt : (univ.filter fun k : Bool ↦ (tri.rot (i, k)).1 = j).card =
        if i = j then 0 else 1 := by
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [SimpleGraph.adjMatrix_top]
    change ((univ.filter fun k : Bool ↦ (tri.rot (i, k)).1 = j).card : ℝ) = if i = j then 0 else 1
    rw [cnt]; split <;> norm_num
  have b := SpectralExpander.isSpectralExpander_top (V := Fin 3) (by decide)
  refine ⟨by norm_num, ?_⟩
  rw [e]; convert b.2.2 using 1; norm_num

-- N=3, λ=1/2, t=1: the threshold product is exactly one, yet the diagonal is zero.
example : ¬HasRoute tri 1 0 0 := by
  change ¬∃ k : Bool, (tri.rot (0, k)).1 = 0
  decide +kernel

example : (1 : ℝ) * 1 = (1 / 2) ^ (2 * 1) * (3 - 1) * (3 - 1) := by norm_num

example : (∀ u v, HasRoute tri 2 u v) ∧ (support tri).ediam ≤ 2 :=
  all_pairs tri tri_spec 2 (by norm_num)

-- A single undirected edge can be crossed in one step, but not in two.
private def flipEdge : RotationMap Bool Unit where
  rot p := (!p.1, p.2)
  rot_rot := by rintro ⟨b, k⟩; simp

example : HasRoute flipEdge 1 false true ∧ ¬HasRoute flipEdge 2 false true := by
  change (∃ _ : Unit, true = true) ∧ ¬∃ _ _ : Unit, false = true
  decide +kernel

-- The equality-case sets miss at t=1, then the length-two frontier fills the triangle.
example : frontier tri 1 {0} = {1, 2} ∧ frontier tri 2 {0} = univ := by decide +kernel

-- The strict set-pair criterion can already force a hit when the all-pairs test fails.
example : ((frontier tri 1 {0}) ∩ {1, 2}).Nonempty := by
  apply frontier_hits tri tri_spec
  norm_num
