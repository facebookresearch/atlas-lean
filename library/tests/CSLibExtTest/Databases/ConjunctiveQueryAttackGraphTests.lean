/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.ConjunctiveQueryAttackGraph

/-! # Tests for attack graphs of Boolean conjunctive queries -/

namespace Cslib.Databases.ConjunctiveQueries.WithConstants.AttackGraphTests

private def schema : Schema := ⟨{0, 1, 2}, fun _ => 3⟩

-- R(x,y,c), S(y,x,z), T(w,z,c), each keyed on its first position.
private def q : AttackQuery schema where
  query := ⟨[], [(0, [.var 0, .var 1, .const 2]), (1, [.var 1, .var 0, .var 2]),
    (2, [.var 3, .var 2, .const 2])]⟩
  keyLength := fun _ => 1
  key_bounds := by decide
  boolean := rfl
  typed := by decide
  selfJoinFree := by
    intro a ha b hb h
    simp [Query.atoms] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all

private def r : q.query.atoms := ⟨(0, [.var 0, .var 1, .const 2]), by decide⟩
private def s : q.query.atoms := ⟨(1, [.var 1, .var 0, .var 2]), by decide⟩
private def t : q.query.atoms := ⟨(2, [.var 3, .var 2, .const 2]), by decide⟩

-- Each of R and S determines the other's key only with its own dependency present.
example : q.attackGraph.WeakCycle [r, s] := by
  refine ⟨by decide, by decide, ?_⟩
  rw [Cycle.chain_coe_cons, List.cons_append, List.nil_append, List.isChain_cons_cons,
    List.isChain_pair]
  exact ⟨⟨⟨by decide, .single ⟨⟨1, by decide⟩, by decide⟩⟩, by decide⟩,
    ⟨⟨by decide, .single ⟨⟨0, by decide⟩, by decide⟩⟩, by decide⟩⟩

-- R and T share only a constant. The witness passes through S, first via y, then via z.
example : q.attackGraph.StrongEdge r t := by
  refine ⟨⟨by decide, .tail (b := s) (.single ⟨⟨1, by decide⟩, by decide⟩)
    ⟨⟨2, by decide⟩, by decide⟩⟩, by decide⟩

example : ¬ q.attackGraph.Edge r r := fun h => h.1 rfl

-- A closed walk repeating vertices is not a cycle, even when all its edges are weak.
example : ¬ q.attackGraph.IsCycle [r, s, r, s] := by
  intro h
  have hd := h.1
  revert hd
  decide

-- Neither S nor T determines the other's key.
example : q.attackGraph.StrongCycle [s, t] := by
  refine ⟨⟨by decide, by decide, ?_⟩, ?_⟩ <;>
    rw [Cycle.chain_coe_cons, List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.isChain_pair]
  · exact ⟨⟨by decide, .single ⟨⟨2, by decide⟩, by decide⟩⟩,
      ⟨by decide, .single ⟨⟨2, by decide⟩, by decide⟩⟩⟩
  · intro h
    have hkey := h.1.2
    revert hkey
    decide

-- Distinct atoms with identical dependencies: removing R must not remove S's rule.
private def same : AttackQuery schema where
  query := ⟨[], [(0, [.var 0, .var 1, .const 0]), (1, [.var 0, .var 1, .const 0])]⟩
  keyLength := fun _ => 1
  key_bounds := by decide
  boolean := rfl
  typed := by decide
  selfJoinFree := by
    intro a ha b hb h
    simp [Query.atoms] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

example : ¬ same.attackGraph.Edge ⟨(0, [.var 0, .var 1, .const 0]), by decide⟩
    ⟨(1, [.var 0, .var 1, .const 0]), by decide⟩ := by
  intro h
  obtain ⟨_, ⟨x, -, -, hx⟩, -⟩ := Relation.TransGen.head'_iff.mp h.2
  apply hx
  clear hx
  revert x
  decide

end Cslib.Databases.ConjunctiveQueries.WithConstants.AttackGraphTests
