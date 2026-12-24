/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletionHardness

/-!
# Tests for the reduction from SAT to PRECEDENCE CONSTRAINED SCHEDULING with total completion time
-/

namespace CSLibExtTest.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletionHardness

open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletion
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingInstance Task taskLength Prec running WellFormed)

-- One task with deadline one: two chain tasks follow it, and the bound is `1 + 2 + 3`.
example : toTotal ([1], 1, [], 1) = ([1, 1, 1], 1, [(2, 0), (2, 1), (0, 1)], 6) := by decide

-- A large deadline is capped at the number of tasks.
example : cap ([1, 1], 2, [], 100) = 2 ∧ chain ([1, 1], 2, [], 100) = 5 := by decide

-- A zero deadline gives the bound `0`, so the image is malformed like the instance.
example : ¬ WellFormed (toTotal ([1], 1, [], 0)) := by
  rw [wellFormed_toTotal_iff]
  exact fun h => lt_irrefl 0 h.2.2.2.2

-- Two unit tasks on one processor, the first before the second, with deadline `D`.
private abbrev twoInSeries (D : ℕ) : PrecedenceConstrainedSchedulingInstance :=
  ([1, 1], 1, [(0, 1)], D)

private theorem twoInSeries_wellFormed (D : ℕ) (hD : 0 < D) : WellFormed (twoInSeries D) := by
  have ho : IsStrictOrder (Task (twoInSeries D)) (Prec (twoInSeries D)) := by
    refine { irrefl := ?_, trans := ?_ }
    · intro a ha
      simp only [twoInSeries, Prec, List.mem_singleton, Prod.mk.injEq] at ha
      omega
    · intro a b c hab hbc
      simp only [twoInSeries, Prec, List.mem_singleton, Prod.mk.injEq] at hab hbc
      omega
  refine ⟨?_, Nat.one_pos, ?_, ho, hD⟩ <;> simp

-- With deadline `2` the tasks run one after the other, and the image meets its bound.
example : PrecedenceConstrainedSchedulingTotalCompletionFeasible (toTotal (twoInSeries 2)) := by
  have hunit (t : Task (twoInSeries 2)) : taskLength (twoInSeries 2) t = 1 := by
    fin_cases t <;> rfl
  refine feasible_toTotal (twoInSeries_wellFormed 2 two_pos)
    ⟨fun t => t.val, fun u => ?_, fun t => ?_, fun t t' h => ?_⟩
  · refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [running, hunit, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (by omega)
  · fin_cases t <;> decide
  · simp only [twoInSeries, Prec, List.mem_singleton, Prod.mk.injEq] at h
    rw [hunit]
    dsimp only
    omega

-- With deadline `1` they cannot both finish, and the image cannot meet its bound.
example : ¬ PrecedenceConstrainedSchedulingTotalCompletionFeasible (toTotal (twoInSeries 1)) := by
  intro h
  obtain ⟨σ, -, hdl, hprec⟩ := feasible_of_toTotal (twoInSeries_wellFormed 1 one_pos) h
  have h1 := hprec ⟨0, by decide⟩ ⟨1, by decide⟩ (List.mem_singleton_self _)
  have h2 := hdl ⟨1, by decide⟩
  have hl0 : taskLength (twoInSeries 1) ⟨0, by decide⟩ = 1 := rfl
  have hl1 : taskLength (twoInSeries 1) ⟨1, by decide⟩ = 1 := rfl
  rw [hl0] at h1
  rw [hl1] at h2
  change _ ≤ 1 at h2
  omega

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec precedenceConstrainedSchedulingTotalCompletionDec :=
  satDec_polyManyOneRed_precedenceConstrainedSchedulingTotalCompletion

end CSLibExtTest.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletionHardness
