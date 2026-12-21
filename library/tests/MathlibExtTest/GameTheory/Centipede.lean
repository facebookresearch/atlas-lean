/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.Centipede
import Mathlib.Tactic

/-! A short game with advantage five, an even starting pot, and an odd final pot. -/

open MathlibExt.GameTheory Centipede PerfectInfoGame

namespace MathlibExtTest.GameTheory.Centipede

-- After one pass the other player moves. After two passes the starting player moves again.
example : (waitThenTake 5 3 10 true 1).outcome false = 8 ∧
    (waitThenTake 5 3 10 true 2).outcome false = 4 := by
  norm_num [outcome_waitThenTake, takePayoff, Function.iterate_succ_apply]

-- A plan to wait longer than the game lasts still gets exactly half of the final pot.
example : (waitThenTake 5 3 10 true 9).outcome = fun _ => 13 / 2 := by
  rw [outcome_waitThenTake]
  norm_num

private noncomputable def delayedOffPath : (game 5 3 10 true).Profile :=
  .node true _ 0 (Fin.cases (.leaf _) (fun _ => waitThenTake 5 2 11 false 1))

-- Immediate stopping conceals the second player's plan to pass. Compare full profiles, not
-- just the realized payoff vector at the root.
example : delayedOffPath.outcome = (waitThenTake 5 3 10 true 0).outcome ∧
    ¬ delayedOffPath.IsSubgamePerfect := by
  refine ⟨rfl, fun hs => ?_⟩
  cases hs with
  | node _ hsub =>
    have h := (isSubgamePerfect_iff 5 2 11 false (by decide) (by decide) _).1 (hsub 1)
    change waitThenTake 5 2 11 false 1 = waitThenTake 5 2 11 false 0 at h
    let action : (s : (game 5 2 11 false).Profile) → Fin 2
      | .node _ _ a _ => a
    exact (by decide : (1 : Fin 2) ≠ 0) (congrArg action h)

-- At the boundary b = 3 the final take can still be strictly better than passing.
example : ∃! s : (game 3 1 9 true).Profile, s.IsSubgamePerfect := by
  simp only [isSubgamePerfect_iff 3 1 9 true (by decide) (by decide)]
  exact existsUnique_eq

#print axioms MathlibExt.GameTheory.Centipede.isSubgamePerfect_iff
#print axioms MathlibExt.GameTheory.Centipede.growingDollar_equilibrium

end MathlibExtTest.GameTheory.Centipede
