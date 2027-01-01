/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.SAT.UnitPropagation.StatesDefs
public import CSLibExt.Logics.Propositional.CNF.ResolutionWidth

/-!
# Conflict clauses and asserting clauses

Conflict clauses are defined for normal, 1-inconsistent SAT states with a concrete assignment
trail. Their literals must be false on that trail, not merely unit-derivable at the final
inconsistent level. Asserting clauses have exactly one literal at the current decision level.

This module also defines learning schemes and linear, weakening-free trivial resolution
derivations.

## References

* K. Pipatsrisawat and A. Darwiche, *On the power of clause-learning SAT solvers with restarts*,
  revised version of the CP 2009 paper, LNCS 5732, Springer, 2009, pp. 654–668, Sections 3.1,
  3.2, and 5, <http://reasoning.cs.ucla.edu/fetch.php?id=101&type=pdf>.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.Logic.UnitResolutionSATStatesWanted

open Cslib.Logic.LegacyPL

/-- The conjunction of the negations of the literals of a clause, represented as unit clauses. -/
def negatedUnits (C : CNFClause) : CNF := C.map fun l => [complement l]

/-- A clause `C` is a conflict clause for a normal, 1-inconsistent SAT state `S` and one of its
assignment trails `τ` when `S.input ++ S.learned ++ negatedUnits C` is 1-inconsistent and every
literal of `C` is false on `τ`.

The source's second condition is unit derivability of each complementary literal. Here, as on the
page, falsity is instead read from one trail. This distinction matters at the final inconsistent
level, where unit resolution may derive both polarities while a trail stopped at its first conflict
assigns only one of them.

Source: Pipatsrisawat and Darwiche (2009), Section 3.1, Definition 3. -/
structure SATState.IsConflictClause (S : SATState) (τ : Trail) (C : CNFClause) : Prop where
  /-- The state is normal. -/
  normal : S.normal
  /-- The state is 1-inconsistent. -/
  inconsistent : OneInconsistent S.formula
  /-- `τ` is an assignment trail through all decision levels of `S`. -/
  assignmentTrail : AssignmentTrail S S.decisions.length τ
  /-- Adding the negation of `C` to the knowledge base is 1-inconsistent. -/
  derivable : OneInconsistent (S.input ++ S.learned ++ negatedUnits C)
  /-- Every literal of `C` is false on the concrete trail. -/
  falseOn : ∀ l ∈ C, τ.falseOn l

/-- The type of conflict clauses of `S` relative to the assignment trail `τ`. -/
def SATState.ConflictClause (S : SATState) (τ : Trail) :=
  {C : CNFClause // S.IsConflictClause τ C}

/-- A conflict clause is asserting when the state has a decision and exactly one distinct literal
of the clause is false at the current decision level. That unique literal is the asserted literal.
The source uses implication levels and states the definition for every 1-inconsistent state; here,
as on the page, levels come from one trail and asserting clauses require `|D| > 0`.

Source: Pipatsrisawat and Darwiche (2009), Section 3.1, Definition 4. -/
structure SATState.IsAssertingClause (S : SATState) (τ : Trail) (C : CNFClause) : Prop
    extends S.IsConflictClause τ C where
  /-- Asserting clauses are learned only at a positive decision level. -/
  hasDecision : 0 < S.decisions.length
  /-- Exactly one literal of the clause has the current decision level. -/
  asserted : ∃! l, l ∈ C ∧ τ.literalLevel l = some S.decisions.length

/-- The assertion level of a clause is the greatest recorded level strictly below `currentLevel`,
or zero if there is no such literal. For an asserting clause at the current decision level this is
the largest level of its other literals; in particular, a unit clause has assertion level zero.
The source uses implication levels; here, as on the page, levels are read from one trail.

Source: Pipatsrisawat and Darwiche (2009), Section 3.1, Definition 4. -/
def assertionLevel (C : CNFClause) (τ : Trail) (currentLevel : Nat) : Nat :=
  (C.eraseDups.filterMap fun l =>
    match τ.literalLevel l with
    | some k => if k < currentLevel then some k else none
    | none => none).foldl max 0

/-- The input at which a learning scheme is asked to learn a clause: a normal, 1-inconsistent
state at positive decision level together with an assignment trail. -/
structure LearningInput where
  /-- The SAT state at which a clause is learned. -/
  state : SATState
  /-- The assignment trail stopped at the state's first conflict. -/
  trail : Trail
  normal : state.normal
  inconsistent : OneInconsistent state.formula
  hasDecision : 0 < state.decisions.length
  assignmentTrail : AssignmentTrail state state.decisions.length trail

/-- A learning scheme chooses a conflict clause at every normal, 1-inconsistent state with a
nonempty decision sequence and assignment trail.

Source: Pipatsrisawat and Darwiche (2009), Section 3.2. -/
def LearningScheme := (I : LearningInput) → I.state.ConflictClause I.trail

/-- A learning scheme is asserting if it always chooses an asserting clause. -/
def LearningScheme.IsAsserting (L : LearningScheme) : Prop :=
  ∀ I : LearningInput, I.state.IsAssertingClause I.trail (L I).1

/-- A weakening-free linear resolution derivation from `F`. It starts with a knowledge-base clause;
each resolution step combines the last resolvent with another clause of `F`; and no pivot variable
is reused. Thus the pivots are pairwise distinct.

Source: Pipatsrisawat and Darwiche (2009), Section 3.1, following Definition 3. -/
inductive TrivialResolutionDerivation (F : CNF) : List Nat → CNFClause → Type
  /-- A knowledge-base clause starts the derivation. -/
  | ax {C : CNFClause} : C ∈ F → TrivialResolutionDerivation F [] C
  /-- Resolve a last resolvent containing the positive pivot with a knowledge-base clause containing
  the negative pivot. -/
  | resolvePos {pivots : List Nat} {R : CNFClause}
      (d : TrivialResolutionDerivation F pivots R) (x : Nat) (C : CNFClause)
      (hfresh : x ∉ pivots) (hC : C ∈ F) (hR : (x, true) ∈ R) (hxC : (x, false) ∈ C) :
      TrivialResolutionDerivation F (x :: pivots) (CNFClause.resolvent x R C)
  /-- Resolve a last resolvent containing the negative pivot with a knowledge-base clause containing
  the positive pivot. -/
  | resolveNeg {pivots : List Nat} {R : CNFClause}
      (d : TrivialResolutionDerivation F pivots R) (x : Nat) (C : CNFClause)
      (hfresh : x ∉ pivots) (hC : C ∈ F) (hR : (x, false) ∈ R) (hxC : (x, true) ∈ C) :
      TrivialResolutionDerivation F (x :: pivots) (CNFClause.resolvent x C R)

/-- A trivial resolution derivation is, in particular, a weakening-free resolution derivation of
its final clause from the knowledge base. -/
theorem TrivialResolutionDerivation.toResolutionDerivable {F : CNF} {pivots : List Nat}
    {C : CNFClause} (d : TrivialResolutionDerivation F pivots C) : F.ResolutionDerivable C := by
  induction d with
  | ax hC => exact .ax hC
  | resolvePos _ x _ _ hC hR hxC ih => exact .resolve x ih (.ax hC) hR hxC
  | resolveNeg _ x _ _ hC hR hxC ih => exact .resolve x (.ax hC) ih hxC hR

/-- The pivot variables recorded by a trivial resolution derivation are pairwise distinct. -/
theorem TrivialResolutionDerivation.pivots_nodup {F : CNF} {pivots : List Nat}
    {C : CNFClause} (d : TrivialResolutionDerivation F pivots C) : pivots.Nodup := by
  induction d with
  | ax => exact .nil
  | resolvePos _ _ _ hfresh _ _ _ ih => exact ih.cons hfresh
  | resolveNeg _ _ _ hfresh _ _ _ ih => exact ih.cons hfresh

/-- The clause `p ∨ ¬a` from the page's example. -/
def absorbedClause : CNFClause := [(0, true), (1, false)]

/-- In the page's example, `p ∨ ¬a` is not a conflict clause on the positive trail: `p` is true
on that trail. This distinguishes trail falsity from derivability at an inconsistent final level. -/
theorem absorbedClause_not_conflict :
    ¬ conflictState.IsConflictClause positiveTrail absorbedClause := by
  intro h
  have hp := h.falseOn (0, true) (by simp [absorbedClause])
  simp [Trail.falseOn, Trail.trueOn, complement, positiveTrail] at hp

/-- A state with no decisions admits no asserting clause, because asserting requires exactly one
literal at a positive current decision level. -/
theorem not_isAssertingClause_of_decisions_eq_nil (S : SATState) (τ : Trail) (C : CNFClause)
    (hdecisions : S.decisions = []) : ¬ S.IsAssertingClause τ C := by
  intro h
  simpa [hdecisions] using h.hasDecision

/-- The level-zero state from the page's example: input clauses `p`, `q`, and `¬p ∨ ¬q`, with no
learned clauses and no decisions. -/
def levelZeroState : SATState where
  input := [[(0, true)], [(1, true)], [(0, false), (1, false)]]
  learned := []
  decisions := []
  entails := fun v _ => CNF.satisfies_nil v

/-- The level-zero trail from the page's example that assigns `p`, then `q`, and stops at the
conflict. -/
def levelZeroTrail : Trail := [⟨(0, true), 0⟩, ⟨(1, true), 0⟩]

/-- In the page's level-zero example, the unit clause `¬p` is a conflict clause but is not
asserting. Hence clause learning reports unsatisfiability at level zero rather than learning and
backjumping. The source's Algorithm 1, lines 5–6, gives the general level-zero behavior. -/
public theorem levelZeroConflictExample :
    levelZeroState.IsConflictClause levelZeroTrail [(0, false)] ∧
      ¬ levelZeroState.IsAssertingClause levelZeroTrail [(0, false)] := by
  have inconsistent_of_mem (F : CNF) (hp : [(0, true)] ∈ F) (hq : [(1, true)] ∈ F)
      (hc : [(0, false), (1, false)] ∈ F) : OneInconsistent F := by
    have hp' : UnitDerivable F [(0, true)] := by
      simpa only [show [(0, true)].eraseDups = [(0, true)] by decide] using
        UnitDerivable.initial [(0, true)] hp
    have hq' : UnitDerivable F [(1, true)] := by
      simpa only [show [(1, true)].eraseDups = [(1, true)] by decide] using
        UnitDerivable.initial [(1, true)] hq
    have hc' : UnitDerivable F [(0, false), (1, false)] := by
      simpa only [show [(0, false), (1, false)].eraseDups = [(0, false), (1, false)] by decide]
        using UnitDerivable.initial [(0, false), (1, false)] hc
    have hnq : UnitDerivable F [(1, false)] := by
      simpa only [show (CNFClause.resolvent 0 [(0, true)]
          [(0, false), (1, false)]).eraseDups = [(1, false)] by decide] using
        UnitDerivable.resolve 0 [(0, true)] [(0, false), (1, false)] hp' hc'
          (by simp) (by simp) (by simp)
    simpa only [OneInconsistent, show (CNFClause.resolvent 1 [(1, true)]
      [(1, false)]).eraseDups = [] by decide] using
      UnitDerivable.resolve 1 [(1, true)] [(1, false)] hq' hnq (by simp) (by simp) (by simp)
  have hinconsistent : OneInconsistent levelZeroState.formula := by
    apply inconsistent_of_mem
    all_goals simp [SATState.formula, levelZeroState]
  have hderivable : OneInconsistent
      (levelZeroState.input ++ levelZeroState.learned ++ negatedUnits [(0, false)]) := by
    apply inconsistent_of_mem
    all_goals simp [levelZeroState, negatedUnits, complement]
  have hreachP : Reaches levelZeroState 0 [⟨(0, true), 0⟩] := by
    apply Reaches.propagate 0 [] (0, true) (.start)
    · rintro ⟨C, hC, hfalse⟩
      change C ∈ [[(0, true)], [(1, true)], [(0, false), (1, false)]] at hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl
      · simpa [Trail.falseOn, Trail.trueOn] using hfalse (0, true) (by simp)
      · simpa [Trail.falseOn, Trail.trueOn] using hfalse (1, true) (by simp)
      · simpa [Trail.falseOn, Trail.trueOn] using hfalse (0, false) (by simp)
    · simp [Propagates, levelZeroState, Trail.unassigned, Trail.falseOn, Trail.trueOn, complement]
  have hreachQ : Reaches levelZeroState 0 levelZeroTrail := by
    rw [show levelZeroTrail = [⟨(0, true), 0⟩] ++ [⟨(1, true), 0⟩] by rfl]
    apply Reaches.propagate 0 [⟨(0, true), 0⟩] (1, true) hreachP
    · simp [Conflict, levelZeroState, Trail.falseOn, Trail.trueOn, complement]
    · simp [Propagates, levelZeroState, Trail.unassigned, Trail.falseOn, Trail.trueOn, complement]
  have htrail : AssignmentTrail levelZeroState 0 levelZeroTrail := by
    refine ⟨hreachQ, Or.inl ?_⟩
    refine ⟨[(0, false), (1, false)], by simp [levelZeroState], ?_⟩
    simp [levelZeroTrail, Trail.falseOn, Trail.trueOn, complement]
  have hconflict : levelZeroState.IsConflictClause levelZeroTrail [(0, false)] := by
    refine ⟨?_, hinconsistent, ?_, hderivable, ?_⟩
    · intro i
      exact Fin.elim0 i
    · simpa [levelZeroState] using htrail
    · simp [levelZeroTrail, Trail.falseOn, Trail.trueOn, complement]
  exact ⟨hconflict,
    not_isAssertingClause_of_decisions_eq_nil levelZeroState levelZeroTrail [(0, false)] rfl⟩

/-- There exists an asserting learning scheme. The first-UIP scheme is the standard witness used by
the source; this statement records only the asserting property needed here, independently of an
implication-graph representation.

Source: Pipatsrisawat and Darwiche (2009), Section 3.1, after Definition 4 (p. 5), and
Section 3.2. -/
public theorem_wanted exists_assertingLearningScheme :
    ∃ L : LearningScheme, L.IsAsserting

end MathlibExt.Logic.UnitResolutionSATStatesWanted
