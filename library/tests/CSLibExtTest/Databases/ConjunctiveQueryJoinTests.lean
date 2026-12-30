/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.ConjunctiveQueryJoin

/-! # Projection after a join with constants and repeated variables -/

namespace Cslib.Databases.ConjunctiveQueryJoinTests

open ConjunctiveQueries (DB)
open ConjunctiveQueries.WithConstants

-- The second fact fails the repeated-variable test, the third has the wrong constant,
-- and the fourth has no match on the join column.
private def data : DB
  | 0 => {[2, 4, 2, 9], [8, 4, 7, 9], [5, 4, 5, 6], [6, 5, 6, 9]}
  | 1 => {[4, 3]}
  | _ => ∅

private def query : Query where
  head := [.var 2, .const 7, .var 0, .var 2]
  body := [(0, [.var 0, .var 1, .var 0, .const 9]), (1, [.var 1, .var 2])]

example : atomRows data (1, [.const 4, .const 3]) = {fun _ => none} := by
  rw [atomRows_of_no_vars _ _ _ (by decide), ite_eq_left (by decide)]

example : atomRows data (1, [.const 3, .const 4]) = ∅ := by
  rw [atomRows_of_no_vars _ _ _ (by decide), ite_eq_right (by decide)]

private def row : Tuple ℕ ℕ
  | 0 => some 2
  | 1 => some 4
  | 2 => some 3
  | _ => none

private theorem joined : row ∈ atomJoin data query := by
  rw [mem_atomJoin]
  refine ⟨?_, by decide⟩
  intro v
  match v with
  | 0 | 1 | 2 => decide
  | n + 3 => simp [row, query, Query.bodyVars, Term.vars]

-- Projection drops the join column before restoring the head order.
example : row.restrict query.headVars.toFinset 1 = none := by decide

example : query.reconstruct
    (query.headOrder.map (tupleAssign (row.restrict query.headVars.toFinset))) = [3, 7, 2, 3] := by
  decide

example : answers data query = {[3, 7, 2, 3]} := by
  rw [answers_eq_projected_join _ _ (by decide) (by decide)]
  ext x
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have sat := (mem_atomJoin.mp ht).2
    have left := sat (0, [.var 0, .var 1, .var 0, .const 9]) (by decide)
    have right := sat (1, [.var 1, .var 2]) (by decide)
    simp only [data, List.map_cons, List.map_nil, Term.eval, Finset.mem_singleton,
      List.cons.injEq, and_true] at right
    have hx : tupleAssign t 0 = 2 := by
      simp [Term.eval, data, right.1] at left
      omega
    simpa [Query.reconstruct_map, query, tupleAssign, Query.headVars, Term.vars, Term.eval]
      using And.intro right.2 (And.intro hx right.2)
  · rintro rfl
    exact ⟨_, ⟨row, joined, rfl⟩, by decide⟩

end Cslib.Databases.ConjunctiveQueryJoinTests
