/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BalancedAdversaryRegret

/-!
**When a fair hidden bit stops being hidden.** Exactly one of two actions loses, chosen by a
fair bit. In a single round every policy has expected regret $1/2$. If the same loss row is
repeated for a second round, the unconditional losses remain equal but the past reveals the bit.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.2, pp. 324–325, for conditional balance and (18.16);
the hidden-bit checks are proved here. -/

namespace MathlibExtTest.GameTheory.BalancedAdversaryRegret

open MathlibExt.GameTheory.Regret MathlibExt.GameTheory.Regret.BalancedAdversary
open MathlibExt.GameTheory.InteractiveEpistemology Finset

private def rows {T : ℕ} (b : Bool) : Fin T → Fin 2 → Bool :=
  fun _ i => if i = 0 then b else !b

private noncomputable def fairRows (T : ℕ) : PMF (Fin T → Fin 2 → Bool) :=
  (PMF.uniformFintype Bool).map rows

private theorem fair_expect {T : ℕ} (f : (Fin T → Fin 2 → Bool) → ℝ) :
    (fairRows T).expect f = (f (rows true) + f (rows false)) / 2 := by
  rw [fairRows, PMF.expect_map, PMF.expect_uniformOfFintype, Fintype.sum_bool]
  simp [div_eq_inv_mul]

-- Both coordinates have the same unconditional mean in every round, for any horizon.
private theorem marginal {T : ℕ} (t : Fin T) (i : Fin 2) :
    (fairRows T).expect (fun x => loss x t i) = 1 / 2 := by
  rw [fair_expect]
  fin_cases i <;> norm_num [rows, loss]

private theorem one_balanced : IsBalanced (fairRows 1) := by
  intro t x _ i j
  have hcell : cellFinset
      (Setoid.ker (Fin.take (α := fun _ => Fin 2 → Bool) t.val t.isLt.le)) x = univ := by
    fin_cases t
    ext y
    exact iff_of_true (mem_cellFinset.mpr (Setoid.ker_def.mpr (Subsingleton.elim _ _))) (mem_univ _)
  simp only [condExpCell, hcell, ← PMF.expect_eq_sum, marginal]

example (π : Policy (Fin 2) 1) : (fairRows 1).expect (policyRegret π) = 1 / 2 := by
  rw [expected_regret_two one_balanced, fair_expect]
  norm_num [cumulativeLoss, Fin.sum_univ_one, loss, rows]

-- A nonempty second-round history distinguishes the two atoms of the law. On the cell
-- containing the true atom, action zero loses with certainty and action one never loses.
example : ¬ IsBalanced (fairRows 2) := by
  intro hb
  let t : Fin 2 := 1
  let hist := Fin.take (α := fun _ => Fin 2 → Bool) t.val t.isLt.le
  let C := cellFinset (Setoid.ker hist) (rows true)
  have hn : hist (rows false) ≠ hist (rows true) := by
    intro he
    have := congrFun (congrFun he (0 : Fin 1)) (0 : Fin 2)
    unfold hist Fin.take at this
    simp [rows] at this
  have eval (i : Fin 2) : (∑ y ∈ C, ((fairRows 2) y).toReal * loss y t i) =
      loss (rows true) t i / 2 := by
    let g := fun y => if hist y = hist (rows true) then loss y t i else 0
    calc _ = (fairRows 2).expect g := by
          rw [PMF.expect_eq_sum]
          classical
          simp only [C, cellFinset, sum_filter, Setoid.ker_def, g, mul_ite, mul_zero]
      _ = _ := by simp [fair_expect, g, hn]
  have he := hb.sum_cell_loss t (rows true) 0 1
  change (∑ y ∈ C, _) = ∑ y ∈ C, _ at he
  rw [eval, eval] at he
  norm_num [loss, rows] at he

end MathlibExtTest.GameTheory.BalancedAdversaryRegret
