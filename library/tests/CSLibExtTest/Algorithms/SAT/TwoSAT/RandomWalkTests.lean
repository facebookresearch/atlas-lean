/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.TwoSAT.RandomWalk

/-!
# Tests for the 2-SAT random walk

The examples write out the formula for $2$ variables, check that the formula for $3$ variables is a
2-CNF on its variables with the single satisfying assignment all true, give the mean number of
flips $9$ from all false and $1 \cdot (6 - 1) = 5$ from a start with one false variable, both for
$3$ variables, and apply the bound to the formula $x_0 \lor x_1$ on $2$ variables: for $m = 3$
flips, $4 P_3 \le 4$, and the mean is at most $4$. The examples have no hypothesis.
-/

namespace Cslib.Algorithms.SAT.TwoSAT.RandomWalk

open Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.CNF.Schoening
open scoped ENNReal

/-- For $2$ variables, the formula is $(x_0 \lor \lnot x_1) (x_1 \lor \lnot x_0) x_0$. -/
example : allPairsFormula 2 = [[(0, true), (1, false)], [(1, true), (0, false)], [(0, true)]] := by
  decide

/-- For $3$ variables, the formula is a 2-CNF on the variables below $3$, satisfied only by all
true. -/
example : IsTwoCNF (allPairsFormula 3) ∧ (∀ c ∈ allPairsFormula 3, ∀ l ∈ c, l.1 < 3) ∧
    ∀ a : Fin 3 → Bool, (allPairsFormula 3).Satisfies (extendAssignment a) ↔ a = fun _ => true :=
  allPairsFormula_spec 3 (by decide)

/-- For $3$ variables, the mean number of flips from all false is $9$. -/
example : ∑' m, walk (allPairsFormula 3) (allPairsFormula_spec 3 (by decide)).2.1 m
    (fun _ => false) none = 9 := by
  rw [(allPairsFormula_walk_mean 3 _).2]
  norm_num

/-- For $3$ variables, the mean number of flips from the start with only variable $0$ false is
$5$. -/
example : ∑' m, walk (allPairsFormula 3) (allPairsFormula_spec 3 (by decide)).2.1 m
    (fun j => decide (j ≠ 0)) none = 5 := by
  rw [(allPairsFormula_walk_mean 3 _).1]
  have : hammingDist (fun j : Fin 3 => decide (j ≠ 0)) (fun _ => true) = 1 := by decide
  rw [this]
  norm_num

/-- For the formula $x_0 \lor x_1$ on $2$ variables, from all false: with at most $3$ flips,
$4 P_3 \le 4$, and the mean number of flips is at most $4$. -/
example : ((3 : ℝ≥0∞) + 1) * walk (n := 2) [[(0, true), (1, true)]] (by decide) 3 (fun _ => false)
      none ≤ 4 ∧
    ∑' m, walk (n := 2) [[(0, true), (1, true)]] (by decide) m (fun _ => false) none ≤ 4 := by
  have h := walk_fail_le (n := 2) (φ := [[(0, true), (1, true)]]) (by decide) (by decide)
    ⟨fun _ => true, by simp⟩ (fun _ => false)
  norm_num at h
  exact ⟨by exact_mod_cast h.1 3, h.2⟩

end Cslib.Algorithms.SAT.TwoSAT.RandomWalk
