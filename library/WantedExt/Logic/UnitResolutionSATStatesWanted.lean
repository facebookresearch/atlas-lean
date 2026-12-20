/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.Bounds.Defs
public import CSLibExt.Logics.Propositional.CNF.Resolution

@[expose] public section

namespace MathlibExt.Logic.UnitResolutionSATStatesWanted

open Cslib.Logic.LegacyPL

abbrev Literal := Nat × Bool

def complement (l : Literal) : Literal := (l.1, !l.2)

/-- A clause is unit-derivable from Δ if it is an input clause or follows by repeatedly resolving
two previously derived clauses on opposite pivot literals, with one parent a unit clause on the
pivot. Duplicate literals are removed from input clauses and resolvents. -/
inductive UnitDerivable (Δ : CNF) : CNFClause → Prop
  | initial (C : CNFClause) : C ∈ Δ → UnitDerivable Δ C.eraseDups
  | resolve (x : Nat) (C E : CNFClause) :
      UnitDerivable Δ C → UnitDerivable Δ E →
      (x, true) ∈ C → (x, false) ∈ E →
      (C = [(x, true)] ∨ E = [(x, false)]) →
      UnitDerivable Δ (CNFClause.resolvent x C E).eraseDups

def Derives (Δ : CNF) (l : Literal) : Prop := UnitDerivable Δ [l]

def OneInconsistent (Δ : CNF) : Prop := UnitDerivable Δ []

def OneConsistent (Δ : CNF) : Prop := ¬ OneInconsistent Δ

/-- A SAT state consists of an input CNF, a learned CNF entailed by the input, and an ordered list
of decision literals. Normality is a separate property. -/
structure SATState where
  input : CNF
  learned : CNF
  decisions : List Literal
  entails : ∀ v : Nat → Bool, input.Satisfies v → learned.Satisfies v

def SATState.prefix (S : SATState) (m : Nat) : SATState :=
  { S with decisions := S.decisions.take m }

def SATState.formula (S : SATState) : CNF :=
  S.input ++ S.learned ++ S.decisions.map (fun l => [l])

def SATState.impliedAt (S : SATState) (i : Nat) (l : Literal) : Prop :=
  IsLeast {m : Nat | m ≤ S.decisions.length ∧ Derives (S.prefix m).formula l} i

def SATState.normal (S : SATState) : Prop :=
  ∀ i : Fin S.decisions.length,
    OneConsistent (S.prefix i.val).formula ∧
    ¬ Derives (S.prefix i.val).formula (S.decisions[i.val]'i.isLt) ∧
    ¬ Derives (S.prefix i.val).formula (complement (S.decisions[i.val]'i.isLt))

structure Entry where
  literal : Literal
  level : Nat
  deriving DecidableEq

abbrev Trail := List Entry

def Trail.trueOn (τ : Trail) (l : Literal) : Prop :=
  ∃ e ∈ τ, e.literal = l

def Trail.falseOn (τ : Trail) (l : Literal) : Prop := τ.trueOn (complement l)

def Trail.unassigned (τ : Trail) (x : Nat) : Prop :=
  ∀ e ∈ τ, e.literal.1 ≠ x

/-- The level of a variable is the recorded level of its first entry on the trail, or `none` if
the variable has no entry. The lookup ignores polarity. -/
def Trail.variableLevel (τ : Trail) (x : Nat) : Option Nat :=
  (τ.find? (fun e => e.literal.1 == x)).map Entry.level

def Trail.literalLevel (τ : Trail) (l : Literal) : Option Nat :=
  τ.variableLevel l.1

def Conflict (F : CNF) (τ : Trail) : Prop :=
  ∃ C ∈ F, ∀ l ∈ C, τ.falseOn l

/-- A formula propagates `l` on a trail if the variable of `l` is unassigned and some clause of
the formula contains `l` with every literal different from `l` false on the trail. -/
def Propagates (F : CNF) (τ : Trail) (l : Literal) : Prop :=
  τ.unassigned l.1 ∧ ∃ C ∈ F, l ∈ C ∧ ∀ q ∈ C, q ≠ l → τ.falseOn q

def Saturated (F : CNF) (τ : Trail) : Prop := ∀ l, ¬ Propagates F τ l

/-- Propagation at level zero, then decisions separated by exhaustive propagation. -/
inductive Reaches (S : SATState) : Nat → Trail → Prop
  | start : Reaches S 0 []
  | propagate (i : Nat) (τ : Trail) (l : Literal) :
      Reaches S i τ → ¬ Conflict (S.input ++ S.learned) τ →
      Propagates (S.input ++ S.learned) τ l →
      Reaches S i (τ ++ [⟨l, i⟩])
  | decide (i : Fin S.decisions.length) (τ : Trail) :
      Reaches S i.val τ → ¬ Conflict (S.input ++ S.learned) τ →
      Saturated (S.input ++ S.learned) τ → τ.unassigned S.decisions[i].1 →
      Reaches S (i.val + 1) (τ ++ [⟨S.decisions[i], i.val + 1⟩])

def Terminal (S : SATState) (i : Nat) (τ : Trail) : Prop :=
  Conflict (S.input ++ S.learned) τ ∨
    (i = S.decisions.length ∧ Saturated (S.input ++ S.learned) τ)

def AssignmentTrail (S : SATState) (i : Nat) (τ : Trail) : Prop :=
  Reaches S i τ ∧ Terminal S i τ

/-- All decision levels are complete. Trail variables are distinct; their recorded levels are
nondecreasing, bounded by the final level, and returned by variable lookup for either polarity.
Each literal is true, false, or unassigned, never both true and false, and each decision is true
at its own level. Trail conflict is equivalent to unit inconsistency of the state. Earlier prefixes
are 1-consistent; at every 1-consistent prefix the recorded literals up to that level are exactly
the unit-derived literals. An entry whose level prefix is 1-consistent has its least derivation
level. -/
structure TrailProperties (S : SATState) (i : Nat) (τ : Trail) : Prop where
  completedLevels : i = S.decisions.length
  uniqueVariables : τ.Pairwise (fun e f => e.literal.1 ≠ f.literal.1)
  orderedLevels : τ.Pairwise (fun e f => e.level ≤ f.level)
  boundedLevels : ∀ e ∈ τ, e.level ≤ i
  assignedLevel : ∀ e ∈ τ, τ.variableLevel e.literal.1 = some e.level
  sharedLevel : ∀ l, τ.literalLevel l = τ.literalLevel (complement l)
  literalStatus : ∀ l,
    (τ.trueOn l ∨ τ.falseOn l ∨ τ.unassigned l.1) ∧
    ¬ (τ.trueOn l ∧ τ.falseOn l)
  decisionsTrue : ∀ j : Fin S.decisions.length, ⟨S.decisions[j.val]'j.isLt, j.val + 1⟩ ∈ τ
  conflictExactly : Conflict (S.input ++ S.learned) τ ↔ OneInconsistent S.formula
  earlierConsistent : ∀ m < i, OneConsistent (S.prefix m).formula
  prefixCorrespondence : ∀ m ≤ i, OneConsistent (S.prefix m).formula → ∀ l,
    (∃ e ∈ τ, e.literal = l ∧ e.level ≤ m) ↔ Derives (S.prefix m).formula l
  leastLevel : ∀ e ∈ τ, OneConsistent (S.prefix e.level).formula →
    S.impliedAt e.level e.literal

def nonNormalState : SATState where
  input := [[(0, true)]]
  learned := []
  decisions := [(0, false)]
  entails := fun v _ => CNF.satisfies_nil v

/-- With `p`, `a`, and `u` denoting variables 0, 1, and 2, the input clauses are `p`, `¬a ∨ u`,
and `¬a ∨ ¬u ∨ ¬p`; there are no learned clauses and the sole decision is `a`. -/
def conflictState : SATState where
  input := [[(0, true)], [(1, false), (2, true)],
    [(1, false), (2, false), (0, false)]]
  learned := []
  decisions := [(1, true)]
  entails := fun v _ => CNF.satisfies_nil v

def positiveTrail : Trail := [⟨(0, true), 0⟩, ⟨(1, true), 1⟩, ⟨(2, true), 1⟩]

def negativeTrail : Trail := [⟨(0, true), 0⟩, ⟨(1, true), 1⟩, ⟨(2, false), 1⟩]

/--
Every normal SAT state admits a trail obtained by exhaustive unit propagation at each decision level
and stopped at the first falsified clause. Every such trail assigns each variable at most once,
gives both polarities of each assigned variable its recorded level, and makes each decision true at
its level. At every consistent prefix, its assignments are exactly the unit-derived literals and
have their least derivation levels. Normality permits each next decision after propagation.

At the final inconsistent level this correspondence need not hold: the displayed state
derives `p` at level zero and its complement at level one, while either displayed propagation
order retains `p` at level zero and stops in conflict. The two orders assign opposite values
to `u`. The separate non-normal state illustrates that SAT states need not be normal.

Source: K. Pipatsrisawat and A. Darwiche, "On the power of clause-learning SAT solvers with
restarts", revised version of the CP 2009 paper, LNCS 5732, Springer, 2009, pp. 654–668,
Section 3.1. Assignment levels here belong to one trail stopped at its first conflict;
literal derivation levels are kept separate. List clauses are read as sets of literals.
-/
public theorem_wanted unitResolutionSATStates :
    (∀ S : SATState, S.normal →
      (∃ i τ, AssignmentTrail S i τ) ∧
      (∀ i τ, AssignmentTrail S i τ → TrailProperties S i τ) ∧
      (∀ (j : Fin S.decisions.length) (τ : Trail),
        Reaches S j.val τ → Saturated (S.input ++ S.learned) τ →
        ¬ Conflict (S.input ++ S.learned) τ ∧ τ.unassigned S.decisions[j].1)) ∧
    (¬ nonNormalState.normal ∧ nonNormalState.impliedAt 0 (0, true)) ∧
    (conflictState.normal ∧
      conflictState.impliedAt 0 (0, true) ∧
      conflictState.impliedAt 1 (0, false) ∧
      AssignmentTrail conflictState 1 positiveTrail ∧
      AssignmentTrail conflictState 1 negativeTrail ∧
      Conflict conflictState.input positiveTrail ∧
      Conflict conflictState.input negativeTrail ∧
      positiveTrail.trueOn (0, true) ∧ negativeTrail.trueOn (0, true) ∧
      positiveTrail.variableLevel 0 = some 0 ∧ negativeTrail.variableLevel 0 = some 0 ∧
      positiveTrail.trueOn (2, true) ∧ negativeTrail.falseOn (2, true))

end MathlibExt.Logic.UnitResolutionSATStatesWanted
