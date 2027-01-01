/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.HittingFormula
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for hitting formulas

The examples check that the $4$ clauses on the variables $0$ and $1$ with all signs form an
unsatisfiable hitting formula; that the hitting formula $x \wedge (\neg x \vee y) \wedge
(\neg x \vee \neg y \vee z)$ on $3$ variables has $7$ falsifying assignments and $1$ model; and
that the hitting formula $x \wedge (\neg x \vee y)$ on $2$ variables, with
$\sum_C 2^{-|C|} = 3/4$, is satisfiable. No example assumes a hypothesis.
-/

namespace Cslib.Algorithms.SAT.HittingFormula

open Cslib.Logic.LegacyPL
open CSLibExt.Combinatorics.RandomThreeSat (extendAssign)

-- The 4 clauses on the variables 0 and 1 with all signs.
private def full2 : CNF :=
  [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)],
    [(0, false), (1, false)]]

-- A hitting formula on 3 variables.
private def chain3 : CNF :=
  [[(0, true)], [(0, false), (1, true)], [(0, false), (1, false), (2, true)]]

private theorem full2_hitting : IsHitting 2 full2 := by decide

private theorem chain3_hitting : IsHitting 3 chain3 := by decide

/-- The $4$ clauses on $2$ variables with all signs form a hitting formula that is not
satisfiable. -/
example : ¬ CNFSat full2 := by
  rw [cnfSat_iff full2_hitting]
  have hc : ∀ j : Fin full2.length, (full2.get j).vars.card = 2 := by decide
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num [full2]

/-- The hitting formula $x \wedge (\neg x \vee y) \wedge (\neg x \vee \neg y \vee z)$ has
$7$ falsifying assignments and $1$ model on $3$ variables. -/
example : Nat.card {v : Fin 3 → Bool // ¬ CNF.Satisfies (extendAssign v) chain3} = 7 ∧
    Nat.card {v : Fin 3 → Bool // CNF.Satisfies (extendAssign v) chain3} = 1 := by
  have h1 := card_falsifying chain3_hitting
  have h2 := card_models chain3_hitting
  have hs : ∑ j : Fin chain3.length, 2 ^ (3 - (chain3.get j).vars.card) = 7 := by
    decide
  rw [hs] at h1 h2
  exact ⟨h1, by omega⟩

-- A hitting formula on 2 variables.
private def chain2 : CNF := [[(0, true)], [(0, false), (1, true)]]

/-- The hitting formula $x \wedge (\neg x \vee y)$ on $2$ variables is satisfiable. -/
example : CNFSat chain2 := by
  rw [cnfSat_iff (n := 2) (by decide)]
  have hc : ∀ j : Fin chain2.length, (chain2.get j).vars.card = (j : ℕ) + 1 := by
    decide
  simp only [hc]
  rw [Fin.sum_univ_eq_sum_range (fun t => (1 / 2 : ℝ) ^ (t + 1)) chain2.length,
    show chain2.length = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  norm_num

end Cslib.Algorithms.SAT.HittingFormula
