/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.SAT.UnitPropagation.States

/-!
# Tests for unit resolution and assignment trails
-/

open Cslib.Logic.LegacyPL MathlibExt.Logic.UnitResolutionSATStatesWanted

-- With an empty clause, the empty trail is already terminal and the prefix is refuted.
private def emptyClause : SATState where
  input := [[]]
  learned := []
  decisions := []
  entails := fun v _ => CNF.satisfies_nil v

example : AssignmentTrail emptyClause 0 [] ∧ OneInconsistent emptyClause.formula := by
  have hc : Conflict (emptyClause.input ++ emptyClause.learned) [] :=
    ⟨[], by decide, by simp⟩
  have ha : AssignmentTrail emptyClause 0 [] := ⟨.start, .inl hc⟩
  have hn : emptyClause.normal := fun j => Fin.elim0 j
  exact ⟨ha, ((unitResolutionSATStates.1 _ hn).2.1 _ _ ha).conflictExactly.mp hc⟩

-- Multiplicity must not prevent propagation or leave residual copies of a resolved pivot.
example : Propagates [[(4, false), (4, false)]] [] (4, false) :=
  ⟨by simp [Trail.unassigned], _, List.mem_cons_self, by decide, by simp⟩

example : Derives [[(4, false), (4, false)], [(4, true), (5, true), (4, true), (5, true)]]
    (5, true) := by
  refine Derives.of_clause (C := [(4, true), (5, true), (4, true), (5, true)])
    (by decide) (by decide) ?_
  intro q hq hn
  have hq' : q = (4, true) := by simpa [hn] using hq
  subst q
  exact UnitDerivable.initial [(4, false), (4, false)] (by decide)

-- Raw trails need not be reachable. Lookup uses the first match, regardless of polarity.
example : Trail.literalLevel [⟨(3, false), 1⟩, ⟨(3, true), 2⟩] (3, true) = some 1 := rfl

example : Trail.variableLevel [⟨(3, false), 1⟩, ⟨(3, true), 2⟩] 7 = none := rfl

-- A decision variable can be absent from both clause databases.
private def loneDecision : SATState where
  input := []
  learned := []
  decisions := [(7, false)]
  entails := fun v _ => CNF.satisfies_nil v

example : ∃ τ : Trail, AssignmentTrail loneDecision 1 τ ∧ τ.variableLevel 7 = some 1 := by
  have h : Reaches loneDecision 0 [] := .start
  have hc : ¬ Conflict (loneDecision.input ++ loneDecision.learned) [] := by
    simp [Conflict, loneDecision]
  have hs : Saturated (loneDecision.input ++ loneDecision.learned) [] := by
    simp [Saturated, Propagates, loneDecision]
  have hn : loneDecision.normal := by
    intro j
    have hj : j = ⟨0, by decide⟩ := Subsingleton.elim (α := Fin 1) j 0
    subst j
    refine ⟨h.oneConsistent hc hs, fun hd => ?_, fun hd => ?_⟩ <;>
      obtain ⟨e, he, _⟩ := h.trueOn_of_derives hc hs hd <;> simp at he
  obtain ⟨i, τ, ha⟩ := hn.exists_assignmentTrail
  have hp := ha.properties hn
  have hi : i = 1 := hp.completedLevels
  subst i
  exact ⟨τ, ha, hp.assignedLevel _ (hp.decisionsTrue ⟨0, by decide⟩)⟩
