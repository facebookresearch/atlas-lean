/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Pomset.Language
public import Mathlib.Logic.Relation

/-!
# Pomset automata and their structural restrictions

Kappé et al., *On series-parallel pomset languages*, Definitions 3.1–3.5 and 4.4,
<https://arxiv.org/abs/1812.03058v2>.
-/

@[expose] public section

namespace Cslib.Pomset

/-- A pomset automaton with states `Q` and letters `α`: a set $F \subseteq Q$ of accepting states
(`final`), a letter transition $\delta : Q \to \alpha \to Q$ (`delta`) and a fork transition
$\gamma : Q \to Q \to Q \to Q$ (`gamma`). It has no designated initial state. Its state set need not
be finite. -/
structure PA (Q α : Type*) where
  final : Set Q
  delta : Q → α → Q
  gamma : Q → Q → Q → Q

namespace PA

/-- The least trace relation $q \xrightarrow{u} t$ closed under four rules: $q \xrightarrow{1} q$
for the empty pomset $1$; $q \xrightarrow{a} \delta(q, a)$ for the one-event pomset $a$; if
$p \xrightarrow{u} q$ and $q \xrightarrow{v} r$, then $p \xrightarrow{u \cdot v} r$ for the
sequential product; and if $r \xrightarrow{u} r'$ and $s \xrightarrow{v} s'$ with $r', s' \in F$,
then $q \xrightarrow{u \parallel v} \gamma(q, r, s)$ for the parallel product. A join is indexed by
the two *starting* states of the branches; their ending states must both be accepting, but do not
determine the join target. -/
inductive Trace {Q α : Type*} (A : PA Q α) : Q → Pom α → Q → Prop where
  | empty (q) : Trace A q empty q
  | letter (q a) : Trace A q (atom a) (A.delta q a)
  | seq {p q r u v} : Trace A p u q → Trace A q v r → Trace A p (seq u v) r
  | fork {r s r' s' u v} (q) : Trace A r u r' → r' ∈ A.final → Trace A s v s' → s' ∈ A.final →
      Trace A q (par u v) (A.gamma q r s)

/-- The pomset language recognized *at* a specified state. -/
def language {Q α : Type*} (A : PA Q α) (q : Q) : Set (Pom α) :=
  {u | ∃ r ∈ A.final, A.Trace q u r}

/-- All traces, not just accepted ones, read series-parallel pomsets. -/
theorem Trace.seriesParallel {Q α : Type*} {A : PA Q α} {q t : Q} {u : Pom α}
    (h : A.Trace q u t) : SeriesParallel u := by
  induction h with
  | empty => exact .empty
  | letter q a => exact .atom a
  | seq _ _ ih jh => exact .seq ih jh
  | fork _ _ _ _ _ ih jh => exact .par ih jh

/-- The distinguished rejecting sink and accepting terminal convention used in the structural Kleene
theorem (p. 8): states `sink` and `finish` with $\mathrm{sink} \notin F$, $\mathrm{finish} \in F$,
$\delta(\mathrm{sink}, a) = \mathrm{sink}$ and $\delta(\mathrm{finish}, a) = \mathrm{sink}$ for
every letter $a$, and $\gamma(\mathrm{sink}, r, s) = \mathrm{sink}$ and
$\gamma(\mathrm{finish}, r, s) = \mathrm{sink}$ for all states $r, s$. This is not imposed on the
general automaton. -/
structure Terminals {Q α : Type*} (A : PA Q α) where
  sink : Q
  finish : Q
  sink_rejects : sink ∉ A.final
  finish_accepts : finish ∈ A.final
  sink_letter : ∀ a, A.delta sink a = sink
  finish_letter : ∀ a, A.delta finish a = sink
  sink_fork : ∀ r s, A.gamma sink r s = sink
  finish_fork : ∀ r s, A.gamma finish r s = sink

/-- Generators of trace dependency, oriented from the dependent child or successor to its
parent. Fork inputs contribute only when the join target is not the rejecting sink. -/
inductive DirectDependency {Q α : Type*} (A : PA Q α) (sink : Q) : Q → Q → Prop where
  | letter (q a) : DirectDependency A sink (A.delta q a) q
  | join (q r s) : DirectDependency A sink (A.gamma q r s) q
  | left (q r s) : A.gamma q r s ≠ sink → DirectDependency A sink r q
  | right (q r s) : A.gamma q r s ≠ sink → DirectDependency A sink s q

/-- The trace dependency preorder is the reflexive transitive closure of these generators. -/
abbrev Depends {Q α : Type*} (A : PA Q α) (sink : Q) :=
  Relation.ReflTransGen (A.DirectDependency sink)

/-- Strict dependency excludes two states in the same mutual dependency class. -/
def StrictlyBelow {Q α : Type*} (A : PA Q α) (sink r q : Q) : Prop :=
  A.Depends sink r q ∧ ¬ A.Depends sink q r

/-- Every state has finite downward support. This need not bound the whole state set. -/
def FinitelySupported {Q α : Type*} (A : PA Q α) (sink : Q) : Prop :=
  ∀ q, {r | A.Depends sink r q}.Finite

/-- A sequential state's live forks have both branch roots strictly below the state. -/
def Sequential {Q α : Type*} (A : PA Q α) (sink q : Q) : Prop :=
  ∀ r s, A.gamma q r s ≠ sink → A.StrictlyBelow sink r q ∧ A.StrictlyBelow sink s q

/-- A recursive state accepts, is not sequential, has no live letter transition, and every
live fork has a strictly lower left branch, itself as right branch, and terminal target. -/
def Recursive {Q α : Type*} (A : PA Q α) (t : A.Terminals) (q : Q) : Prop :=
  q ∈ A.final ∧ ¬ A.Sequential t.sink q ∧ (∀ a, A.delta q a = t.sink) ∧
    ∀ r s, A.gamma q r s ≠ t.sink → s = q ∧ A.StrictlyBelow t.sink r q ∧ A.gamma q r s = t.finish

/-- Every state is sequential or recursive relative to the same distinguished states. -/
def WellNested {Q α : Type*} (A : PA Q α) (t : A.Terminals) : Prop :=
  ∀ q, A.Sequential t.sink q ∨ A.Recursive t q

end PA
end Cslib.Pomset
