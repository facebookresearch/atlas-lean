/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.CohenKappaLowerBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the lower bound of Cohen's kappa

The `2 × 2` table with `1/2` on each of the two cells off the diagonal has `κ = -1`: the raters
never agree and each gives each category half of the time. The `3 × 3` table with `1/3` on the
cells `(0, 1)`, `(1, 2)` and `(2, 0)`, three categories used uniformly with cyclic disagreement,
has `κ = -1/2`. The `2 × 2` table with `1/4` in every cell has agreement `1/2`, uniform margins and
`κ = 0`. No example assumes a hypothesis.
-/

@[expose] public section

open WantedExt.Biology.StatisticalGenetics.CohenKappaWanted

namespace DomainsTest.Biology.StatisticalGenetics.CohenKappaLowerBound

/-- Two raters who never agree, each splitting their verdicts half and half. -/
noncomputable def swap : Fin 2 → Fin 2 → ℝ := fun c j => if c = j then 0 else 1 / 2

/-- The table `swap` is a joint probability table with chance agreement `1/2`. -/
private lemma swap_spec : IsTable swap ∧ chance swap = 1 / 2 := by
  refine ⟨⟨fun c j => ?_, ?_⟩, ?_⟩
  · unfold swap; split_ifs <;> norm_num
  · simp [swap, Fin.sum_univ_two]; norm_num
  · simp [chance, rowMargin, colMargin, swap, Fin.sum_univ_two]; norm_num

/-- Two raters who never agree and split half and half have `κ = -1`. -/
example : kappa swap = -1 := by
  refine (kappa_eq_neg_one_iff swap_spec.1 (by rw [swap_spec.2]; norm_num)).2 ⟨?_, 0, 1, ?_⟩
  · simp [observed, swap]
  · simp [rowMargin, colMargin, swap, Fin.sum_univ_two]

/-- Three categories used uniformly with cyclic disagreement. -/
noncomputable def cycle : Fin 3 → Fin 3 → ℝ := fun c j => if j = c + 1 then 1 / 3 else 0

/-- Three categories used uniformly with cyclic disagreement give `κ = -1/2`. -/
example : kappa cycle = -1 / 2 := by
  simp [kappa, observed, chance, rowMargin, colMargin, cycle, Fin.sum_univ_three]
  norm_num

/-- Agreement `1/2` with uniform margins gives `κ = 0`. -/
example : kappa (fun _ _ : Fin 2 => (1 / 4 : ℝ)) = 0 := by
  simp [kappa, observed, chance, rowMargin, colMargin]
  norm_num

end DomainsTest.Biology.StatisticalGenetics.CohenKappaLowerBound
