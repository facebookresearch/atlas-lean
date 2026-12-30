/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Order.Bounds.Defs
public import CSLibExt.Logics.Propositional.CNF.Resolution

/-!
# Unit resolution and assignment trails

A state specifies the clauses and decisions. `Reaches` records the choices of propagation
order, and `TrailProperties` compares the resulting assignment levels with unit derivability
from decision prefixes.
-/

public section

namespace MathlibExt.Logic.UnitResolutionSATStatesWanted

open Cslib.Logic.LegacyPL

/-- A propositional variable, numbered by a natural number, with a Boolean polarity. -/
abbrev Literal := Nat × Bool

/-- Negate a literal by reversing its polarity and keeping its variable. -/
@[expose]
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

/-- Unit resolution derives the singleton clause containing the given literal. -/
@[expose]
def Derives (Δ : CNF) (l : Literal) : Prop := UnitDerivable Δ [l]

/-- Unit resolution derives the empty clause. -/
@[expose]
def OneInconsistent (Δ : CNF) : Prop := UnitDerivable Δ []

/-- Unit resolution does not derive the empty clause. -/
@[expose]
def OneConsistent (Δ : CNF) : Prop := ¬ OneInconsistent Δ

/-- A SAT state consists of an input CNF, a learned CNF entailed by the input, and an ordered list
of decision literals. Normality is a separate property. -/
structure SATState where
  /-- The original clauses. -/
  input : CNF
  /-- Additional clauses entailed by the input. -/
  learned : CNF
  /-- The decision literals in chronological order. -/
  decisions : List Literal
  entails : ∀ v : Nat → Bool, input.Satisfies v → learned.Satisfies v

/-- Keep the clauses and take at most the first `m` decisions. -/
@[expose]
def SATState.prefix (S : SATState) (m : Nat) : SATState :=
  { S with decisions := S.decisions.take m }

/-- The input and learned clauses followed by each decision as a unit clause. -/
@[expose]
def SATState.formula (S : SATState) : CNF :=
  S.input ++ S.learned ++ S.decisions.map (fun l => [l])

/-- The least decision prefix length at which unit resolution derives `l` is `i`. -/
@[expose]
def SATState.impliedAt (S : SATState) (i : Nat) (l : Literal) : Prop :=
  IsLeast {m : Nat | m ≤ S.decisions.length ∧ Derives (S.prefix m).formula l} i

/-- Before each decision, the prefix formula is 1-consistent and derives neither
polarity of the decision variable by unit resolution. -/
@[expose]
def SATState.normal (S : SATState) : Prop :=
  ∀ i : Fin S.decisions.length,
    OneConsistent (S.prefix i.val).formula ∧
    ¬ Derives (S.prefix i.val).formula (S.decisions[i.val]'i.isLt) ∧
    ¬ Derives (S.prefix i.val).formula (complement (S.decisions[i.val]'i.isLt))

/-- A literal assigned true and the decision level of its assignment. -/
structure Entry where
  /-- The literal set true. -/
  literal : Literal
  /-- The number of decisions taken when the literal was assigned. -/
  level : Nat
  deriving DecidableEq

/-- An ordered list of assignments annotated with their decision levels. -/
abbrev Trail := List Entry

/-- The literal occurs in some trail entry. -/
@[expose]
def Trail.trueOn (τ : Trail) (l : Literal) : Prop :=
  ∃ e ∈ τ, e.literal = l

/-- The literal's complement occurs in some trail entry. -/
@[expose]
def Trail.falseOn (τ : Trail) (l : Literal) : Prop := τ.trueOn (complement l)

/-- No entry assigns the variable `x` in either polarity. -/
@[expose]
def Trail.unassigned (τ : Trail) (x : Nat) : Prop :=
  ∀ e ∈ τ, e.literal.1 ≠ x

/-- The level of a variable is the recorded level of its first entry on the trail, or `none` if
the variable has no entry. The lookup ignores polarity. -/
@[expose]
def Trail.variableLevel (τ : Trail) (x : Nat) : Option Nat :=
  (τ.find? (fun e => e.literal.1 == x)).map Entry.level

/-- Look up the first level of the literal’s variable, ignoring polarity. -/
@[expose]
def Trail.literalLevel (τ : Trail) (l : Literal) : Option Nat :=
  τ.variableLevel l.1

/-- Some clause of the formula has every literal false on the trail. -/
@[expose]
def Conflict (F : CNF) (τ : Trail) : Prop :=
  ∃ C ∈ F, ∀ l ∈ C, τ.falseOn l

/-- A formula propagates `l` on a trail if the variable of `l` is unassigned and some clause of
the formula contains `l` with every literal different from `l` false on the trail. -/
@[expose]
def Propagates (F : CNF) (τ : Trail) (l : Literal) : Prop :=
  τ.unassigned l.1 ∧ ∃ C ∈ F, l ∈ C ∧ ∀ q ∈ C, q ≠ l → τ.falseOn q

/-- No literal can be propagated from the formula on the given trail. -/
@[expose]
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

/-- The trail has a conflict, or is saturated after all decisions have been made. -/
@[expose]
def Terminal (S : SATState) (i : Nat) (τ : Trail) : Prop :=
  Conflict (S.input ++ S.learned) τ ∨
    (i = S.decisions.length ∧ Saturated (S.input ++ S.learned) τ)

/-- A reachable trail at a terminal level and configuration. -/
@[expose]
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

/-- The input forces variable zero true, but the only decision sets it false. -/
@[expose]
def nonNormalState : SATState where
  input := [[(0, true)]]
  learned := []
  decisions := [(0, false)]
  entails := fun v _ => CNF.satisfies_nil v

/-- With `p`, `a`, and `u` denoting variables 0, 1, and 2, the input clauses are `p`, `¬a ∨ u`,
and `¬a ∨ ¬u ∨ ¬p`; there are no learned clauses and the sole decision is `a`. -/
@[expose]
def conflictState : SATState where
  input := [[(0, true)], [(1, false), (2, true)],
    [(1, false), (2, false), (0, false)]]
  learned := []
  decisions := [(1, true)]
  entails := fun v _ => CNF.satisfies_nil v

/-- Set variable zero true at level zero, then variables one and two true at level one. -/
@[expose]
def positiveTrail : Trail := [⟨(0, true), 0⟩, ⟨(1, true), 1⟩, ⟨(2, true), 1⟩]

/-- Set variable zero true at level zero, then variable one true and variable two false
at level one. -/
@[expose]
def negativeTrail : Trail := [⟨(0, true), 0⟩, ⟨(1, true), 1⟩, ⟨(2, false), 1⟩]

end MathlibExt.Logic.UnitResolutionSATStatesWanted
