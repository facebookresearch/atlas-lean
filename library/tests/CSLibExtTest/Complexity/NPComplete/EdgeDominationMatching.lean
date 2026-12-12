/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EdgeDominationMatching

/-! Endpoints recorded in mixed orientations, and the zero bound accepted by feasibility
but excluded by the matching decision language's separate promise. -/

namespace MetaMathlibExt.Complexity.NPComplete.EdgeDominationTests

open EdgeDominatingSet MinimumMaximalMatching

private def path : EdgeDominatingSetInstance := (4, [(1,0), (1,2), (3,2)], 1)
private theorem wf : EdgeDominatingSet.WellFormed path := by
  refine ⟨by decide, ?_⟩
  intro e he; simp [path] at he; rcases he with rfl | rfl | rfl <;> decide

-- The middle edge dominates this path. A maximal matching of size one suffices
-- although the two outer edges also form a matching, of size two.
example : EdgeDominatingSetFeasible path ∧ MinimumMaximalMatchingFeasible path := by
  have small : EdgeDominatingSetFeasible path := by
    refine ⟨[(1,2)], by decide, by decide, ?_⟩
    intro e he
    refine ⟨(1,2), by simp, ?_⟩
    simp [path] at he; rcases he with rfl | rfl | rfl <;> decide
  exact ⟨small, (feasible_iff_minimumMaximalMatching wf).mp small⟩

private def emptyInput : EdgeDominatingSetInstance := (0, [], 0)
example : EdgeDominatingSetFeasible emptyInput ∧ MinimumMaximalMatchingFeasible emptyInput ∧
    ¬ MinimumMaximalMatching.WellFormed emptyInput := by
  have h : EdgeDominatingSetFeasible emptyInput := ⟨[], .refl _, le_rfl, by simp [emptyInput]⟩
  have he : EdgeDominatingSet.WellFormed emptyInput := by simp [EdgeDominatingSet.WellFormed,
    emptyInput]
  exact ⟨h, (feasible_iff_minimumMaximalMatching he).mp h, fun hw => (Nat.lt_irrefl 0) hw.2.1⟩

-- Well-formedness matters: the list predicate sees this loop, but the simple-graph
-- interpretation discards it. With bound zero only the latter predicate is feasible.
private def loopInput : EdgeDominatingSetInstance := (1, [(0,0)], 0)
example : ¬ EdgeDominatingSetFeasible loopInput ∧ MinimumMaximalMatchingFeasible loopInput := by
  constructor
  · rintro ⟨D, _, len, dom⟩
    have emp : D = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    subst D; obtain ⟨_, h, _⟩ := dom (0,0) (by decide); simp at h
  · refine ⟨⊥, ?_, ?_, ?_⟩
    · intro v hv; simp at hv
    · have empty : (⊥ : (Graph loopInput).Subgraph).edgeSet = ∅ := by ext ⟨a,b⟩; rfl
      rw [empty]; simp
    · intro u v uv; have eq : u = v := @Subsingleton.elim (Fin 1) _ u v
      exact ((Graph loopInput).ne_of_adj uv eq).elim

end MetaMathlibExt.Complexity.NPComplete.EdgeDominationTests
