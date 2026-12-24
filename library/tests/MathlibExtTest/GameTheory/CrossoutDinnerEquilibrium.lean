/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CrossoutDinnerEquilibrium
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.CrossoutDinner Finset

namespace MathlibExtTest.GameTheory.CrossoutDinnerEquilibrium

-- Bob moves first at size three. The utilities are public and the two rankings disagree.
private def u : Bool → Fin 3 → ℝ
  | false => ![2, 3, 1]
  | true => ![1, 2, 3]

private lemma strict (D : Finset (Fin 3)) (p : Bool) : Set.InjOn (u p) (D : Set (Fin 3)) := by
  intro x _ y _ he; cases p <;> fin_cases x <;> fin_cases y <;> norm_num [u] at *

private abbrev D : Finset (Fin 3) := univ

private lemma a : label u D 0 = 2 := by
  apply label_of_minimum <;> simp only [range_zero, image_empty, sdiff_empty]
  · decide
  · intro y _ hy; fin_cases y <;> norm_num [u] at *

private lemma b : label u D 1 = 0 := by
  apply label_of_minimum <;> simp [Finset.range_one, a, D]
  intro y hy hn; fin_cases y <;> norm_num [u] at *

private lemma c : label u D 2 = 1 := by
  apply label_of_minimum <;> simp [show (2 : ℕ) = 1 + 1 by rfl, range_add_one, a, b, D]
  intro y hy₁ hy₂ hn; fin_cases y <;> norm_num at *

-- Bob forgoes the individually best item (2) on the opening. Reverse label order is 1,0,2.
example (h : List (Fin 3)) : payoff u (fun _ => crossout u) true h D = 5 ∧
    payoff u (fun _ => crossout u) false h D = 2 := by
  constructor <;> rw [payoff_crossout _ _ _ _ (strict D)] <;>
    norm_num [D, Fin.sum_univ_three, sum_range_succ, a, b, c, u]

-- If Bob instead eats item 2 at once, the remaining two-item crossout meal gives Bob only
-- one more point. The resulting 4 is strictly less than the equilibrium payoff of 5.
private abbrev S : Finset (Fin 3) := {0, 1}

example : u true 2 + payoff u (fun _ => crossout u) true [2] S = 4 := by
  have ha : label u S 0 = 0 := by
    apply label_of_minimum <;> norm_num [S, u]
  have hb : label u S 1 = 1 := by
    apply label_of_minimum <;> simp [range_one, ha, S]
  rw [payoff_crossout _ _ _ _ (strict S)]
  norm_num [S, sum_range_succ, ha, hb, u]

end MathlibExtTest.GameTheory.CrossoutDinnerEquilibrium
