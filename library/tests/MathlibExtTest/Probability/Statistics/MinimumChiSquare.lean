/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.MinimumChiSquare
import Mathlib.Tactic.NormNum

open ProbabilityTheory.MinimumChiSquare

-- Free row total 2, last row total 8; free column total 3, last column total 7.
private def counts : Option (Fin 1) → Option (Fin 1) → ℕ
  | some _, _ => 1
  | none, some _ => 2
  | none, none => 6

private theorem valid (x : ℝ) (hx : x ≠ 0) (hx' : x ≠ 1) :
    ∀ i, margin (fun _ : Fin 1 => x) i ≠ 0 := by
  rintro (_ | i)
  · simpa [margin, sub_ne_zero] using Ne.symm hx'
  · exact hx

-- The two score blocks differ off the solution, even at identical trial margins.
example : marginScore counts (fun _ => 1 / 2) (fun _ => 1 / 2) 0 = -12 := by
  have h := valid (1 / 2) (by norm_num) (by norm_num)
  rw [marginScore_eq _ _ _ h h]
  norm_num [Fintype.sum_option, margin, counts]

example : marginScore (Function.swap counts) (fun _ => 1 / 2) (fun _ => 1 / 2) 0 = -8 := by
  have h := valid (1 / 2) (by norm_num) (by norm_num)
  rw [marginScore_eq _ _ _ h h]
  norm_num [Fintype.sum_option, margin, Function.swap, counts]

-- A signed trial point is in the domain; the other margin cancels from the score.
example : marginScore counts (fun _ => -1) (fun _ => 3) 0 = -6 := by
  rw [marginScore_eq _ _ _ (valid _ (by norm_num) (by norm_num))
    (valid _ (by norm_num) (by norm_num))]
  norm_num [Fintype.sum_option, margin, counts]

example : Solves counts (fun _ => 1 / 5) (fun _ => 3 / 10) := by
  have hr : ∀ i, 0 < ∑ j, (counts i j : ℝ) := by
    rintro (_ | i) <;> norm_num [Fintype.sum_option, counts]
  have hc : ∀ j, 0 < ∑ i, (counts i j : ℝ) := by
    rintro (_ | j) <;> norm_num [Fintype.sum_option, counts]
  rw [solves_iff counts hr hc]
  constructor <;> funext k <;> norm_num [frequencies, Fintype.sum_option, counts, Function.swap]

-- A zero residual margin is excluded, regardless of how division by zero evaluates.
example (q : Fin 1 → ℝ) : ¬ Solves counts (fun _ => 1) q := by
  intro h
  exact h.1 none (by simp [margin])

-- No free coordinates in either block for a one-cell table.
example (m : ℕ) : Solves (fun _ _ => m) (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → ℝ) := by
  refine ⟨?_, ?_, fun k => Fin.elim0 k, fun l => Fin.elim0 l⟩ <;>
    rintro (_ | i) <;> simp [margin] <;> exact Fin.elim0 i
