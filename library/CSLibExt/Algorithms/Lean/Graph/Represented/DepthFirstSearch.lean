/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Graph_Algorithms/DFS.thy` (Archive of Formal Proofs, entry
`Elementary Graph Traversal Algorithms`, https://www.isa-afp.org/entries/Graph_Algorithms.html):
Copyright (c) 2004, Gerwin Klein, Tobias Nipkow, Lawrence C. Paulson
Copyright (c) 2004, contributing authors (see author notice in individual files)
All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs (https://isa-afp.org/LICENSE).
Authors: Mohammad Abdulaziz (the entry metadata dates the entry 2025-01-14)
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Represented.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Depth-first search on a represented graph

Depth-first search over an adjacency-map graph, with its invariants and
correctness.  `DFSData` fixes the graph ADT, binary set operations on
its vertex sets, the graph, a source, and a target, and it carries the
algorithm itself; `DFSContext` adds the hypotheses on the graph that
preservation, termination, and correctness need.  The algorithm tests
representations, not abstractions: it compares the head of the stack
with the target, and the represented difference between a neighbourhood
and the seen set against the represented empty set.  Those two tests
are why `DFSData` asks for decidable equality on vertices and on vertex
sets, which the graph ADT underneath doesn't need.

## The total run

Isabelle defines this search by partial recursion, so its equations come
with a domain predicate, and termination goes through a lexicographic
relation.  This module doesn't reproduce either layer.  `dfsFuel`
recurses structurally on explicit fuel, with Isabelle's four branches —
an empty stack, the target on top, a head with an unseen neighbour to
push, and otherwise a pop — and `dfs` sizes that fuel from a potential,
`dfsMeasure σ = 2 * (unseen vertices) + σ.stack.length`, plus one.

The potential uses the stack's length rather than the cardinality of the
set of stack vertices, and that choice does real work.  From a
well-formed state in a context, a push sees one new vertex of the
abstract graph while lengthening the stack by only one, and a pop
shortens the stack even when its head was duplicated.  Well-formedness
of the seen set is therefore enough for termination, with no seen/stack
invariant, and `dfsInduct_of_invarWellFormed` is computation induction
under exactly that hypothesis.  Fuel stability
(`dfsFuel_eq_of_dfsTerminal` and, in a context,
`dfs_eq_dfsFuel_of_dfsTerminal`) identifies `dfs` with any fueled run
that reaches a return branch, which is what an executable run with a
computable fuel bound needs.  Away from well-formed states `dfs` still
runs its potential-sized fuel and may truncate; nothing is claimed
about the result there, beyond the two return equations, which need no
hypothesis at all.

## What is proved

All five invariants have proofs for the push, pop, and return branches,
along with whole-run versions for any amount of fuel and for `dfs`, and
monotonicity of the seen set.  Popping a vertex with no unseen
neighbours is the one invariant obligation that isn't automatic
(`invarVisitedThroughSeen_dfsUpd2`).  Correctness then comes in two
halves: a search that reports failure rules out a distinct walk from
the source to the target (`dfs_correct_notReachable`), and a search
that reports success leaves such a walk on the stack, read from the
bottom up (`dfs_correct_reachable`).  Together they give
`dfs_reachable_iff_exists_distinct_walk`.  Getting from an arbitrary
walk to a distinct one takes cycle removal, which isn't in this module.

## References

* [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`, locale `DFS`, function
  `DFS`, `DFS_thms`, `initial_state_props`, `DFS_correct_1` and `DFS_correct_2`; theory
  `Pair_Graph_Specs`, `are_connected_abs`)][abdulaziz2025graphtraversalafp]. Names follow the
  terminology of the cited formalization where that aids traceability, and adapted declarations
  name their own Isabelle declaration.

The branch and whole-run invariant theorems without individual docstrings follow the
corresponding `invar_*_holds*` and `state_rel_1_holds*` lemma families in theory `DFS`, with the
assumptions the section comments describe; the initial-state components are the clauses of
`initial_state_props` there. Explicit fuel, the length potential, terminal states and fuel
stability, and the final equivalence are derived here; the source states the two correctness
halves the equivalence assembles.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RepresentedGraph

/-! ## Walk helpers

This module imports only the represented-graph basics, so the few facts
about walks that DFS needs get local proofs.  They're private for that
reason. -/

section WalkHelpers

variable {V : Type*}

private theorem vwalk_cons_edge {E : DGraph V} {a b : V} {p : List V}
    (h : VWalk E (a :: b :: p)) : (a, b) ∈ E := by
  cases h
  assumption

private theorem vwalk_cons_tail {E : DGraph V} {a b : V} {p : List V}
    (h : VWalk E (a :: b :: p)) : VWalk E (b :: p) := by
  cases h
  assumption

private theorem vwalk_tail {E : DGraph V} {a : V} {p : List V}
    (h : VWalk E (a :: p)) : VWalk E p := by
  cases p with
  | nil => exact .nil
  | cons b p => exact vwalk_cons_tail h

private theorem vwalk_of_append_right {E : DGraph V} :
    ∀ {p q : List V}, VWalk E (p ++ q) → VWalk E q
  | [], _, h => h
  | _ :: _, _, h => vwalk_of_append_right (vwalk_tail h)

private theorem vwalk_of_append_singleton {E : DGraph V} {v : V} :
    ∀ {p : List V}, VWalk E (p ++ [v]) → VWalk E p := by
  intro p
  induction p with
  | nil => intro _; exact .nil
  | cons a p ih =>
      intro h
      cases p with
      | nil =>
          exact .single ⟨v, Or.inl (vwalk_cons_edge h)⟩
      | cons b p =>
          exact .cons (vwalk_cons_edge h) (ih (vwalk_cons_tail h))

private theorem vwalk_append_edge {E : DGraph V} {v u : V} :
    ∀ {p : List V}, VWalk E (p ++ [v]) → (v, u) ∈ E → VWalk E (p ++ [v, u]) := by
  intro p
  induction p with
  | nil =>
      intro _ he
      exact .cons he (.single ⟨v, Or.inr he⟩)
  | cons a p ih =>
      intro h he
      cases p with
      | nil =>
          exact .cons (vwalk_cons_edge h) (.cons he (.single ⟨v, Or.inr he⟩))
      | cons b p =>
          exact .cons (vwalk_cons_edge h) (ih (vwalk_cons_tail h) he)

private theorem mem_of_vwalkBet {E : DGraph V} {u v : V} {p : List V}
    (h : VWalkBet E u p v) : u ∈ p := by
  obtain ⟨_, hne, hhead, _⟩ := h
  cases p with
  | nil => exact absurd rfl hne
  | cons a p =>
      simp at hhead
      simp [hhead]

private theorem vwalkBet_of_append_cons {E : DGraph V} {u v w : V}
    {p q : List V} (h : VWalkBet E u (p ++ v :: q) w) :
    VWalkBet E v (v :: q) w := by
  refine ⟨vwalk_of_append_right h.1, by simp, rfl, ?_⟩
  have hlast := h.2.2.2
  rwa [List.getLast?_append] at hlast

private theorem inter_ne_empty_of_mem {u : V} {p q : List V}
    (hp : u ∈ p) (hq : u ∈ q) : {x | x ∈ p} ∩ {x | x ∈ q} ≠ ∅ :=
  Set.nonempty_iff_ne_empty.mp ⟨u, hp, hq⟩

end WalkHelpers

/-- The fixed data for a depth-first search, corresponding to Isabelle's
`DFS` locale: a pair-graph ADT, `Set2` operations on that graph's own vertex
sets, the graph itself, and its source and target.  The hypotheses aren't
here.  The algorithm, its branch conditions and updates, the branch
equations, the invariants, the potential, and the initial state all
live on this structure alone, as
their counterparts live inside the locale before Isabelle assumes
anything about `G`.

The two decidable-equality instances are for the algorithm's own tests, not
for the graph ADT: `dfsFuel` compares the head of the stack with the target,
and it compares the represented difference of vertex sets with the represented
empty set, as Isabelle does.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`, locale
`DFS`)][abdulaziz2025graphtraversalafp]. -/
structure DFSData (V AdjMap VSet : Type*) [DecidableEq V] [DecidableEq VSet]
    where
  P : PairGraphData V AdjMap VSet
  /-- Union, intersection, and difference on `P`'s vertex sets.  DFS uses
  difference; the field carries the whole `Set2` specification because
  that's what the Isabelle locale combines with the graph. -/
  set2 : Set2Ops V VSet P.vset.toSetData
  G : AdjMap
  s : V
  t : V

namespace DFSData

variable {V AdjMap VSet : Type*} [DecidableEq V] [DecidableEq VSet]
  (D : DFSData V AdjMap VSet)

/-- The initial state: only the source is on the stack, and only the source
has been seen (`initial_state` in Isabelle).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`initial_state`)][abdulaziz2025graphtraversalafp]. -/
def initialState : DFSState V VSet where
  stack := [D.s]
  seen := D.P.vset.insert D.s D.P.vset.empty
  ret := .notReachable

/-- The push branch applies: the stack has a head other than the target,
and the represented difference between its neighbourhood and `seen` isn't
the represented empty set (`DFS_call_1_conds`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_call_1_conds`)][abdulaziz2025graphtraversalafp]. -/
def dfsCall1Conds (σ : DFSState V VSet) : Prop :=
  ∃ v tl, σ.stack = v :: tl ∧ v ≠ D.t ∧
    D.set2.diff (D.P.neighb D.G v) σ.seen ≠ D.P.vset.empty

/-- The pop branch applies: the stack has a head other than the target,
and every neighbour it represents has already been seen
(`DFS_call_2_conds`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_call_2_conds`)][abdulaziz2025graphtraversalafp]. -/
def dfsCall2Conds (σ : DFSState V VSet) : Prop :=
  ∃ v tl, σ.stack = v :: tl ∧ v ≠ D.t ∧
    D.set2.diff (D.P.neighb D.G v) σ.seen = D.P.vset.empty

/-- The unsuccessful return branch applies (`DFS_ret_1_conds`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_ret_1_conds`)][abdulaziz2025graphtraversalafp]. -/
def dfsRet1Conds (_ : DFSData V AdjMap VSet) (σ : DFSState V VSet) : Prop :=
  σ.stack = []

/-- The successful return branch applies: the target is on top of the stack
(`DFS_ret_2_conds`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_ret_2_conds`)][abdulaziz2025graphtraversalafp]. -/
def dfsRet2Conds (σ : DFSState V VSet) : Prop :=
  ∃ tl, σ.stack = D.t :: tl

/-- The push update (`DFS_upd1`).  It chooses a vertex from the represented
difference between the head's neighbourhood and `seen`, pushes that vertex,
and inserts it into `seen`.  An empty stack doesn't arise under the call
conditions, and the update leaves such a state alone.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_upd1`)][abdulaziz2025graphtraversalafp]. -/
def dfsUpd1 (σ : DFSState V VSet) : DFSState V VSet :=
  match σ.stack with
  | [] => σ
  | v :: _ =>
      let u := D.P.vset.sel (D.set2.diff (D.P.neighb D.G v) σ.seen)
      { σ with stack := u :: σ.stack, seen := D.P.vset.insert u σ.seen }

/-- The pop update (`DFS_upd2`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_upd2`)][abdulaziz2025graphtraversalafp]. -/
def dfsUpd2 (_ : DFSData V AdjMap VSet) (σ : DFSState V VSet) : DFSState V VSet :=
  { σ with stack := σ.stack.tail }

/-- The unsuccessful return state (`DFS_ret1`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_ret1`)][abdulaziz2025graphtraversalafp]. -/
def dfsRet1 (_ : DFSData V AdjMap VSet) (σ : DFSState V VSet) : DFSState V VSet :=
  { σ with ret := .notReachable }

/-- The successful return state (`DFS_ret2`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_ret2`)][abdulaziz2025graphtraversalafp]. -/
def dfsRet2 (_ : DFSData V AdjMap VSet) (σ : DFSState V VSet) : DFSState V VSet :=
  { σ with ret := .reachable }

/-- Depth-first search with an explicit fuel bound.  The successor case
follows Isabelle branch for branch.  Running out of fuel returns the
state reached so far unchanged, which is truncation rather than a
return: that state may still satisfy a call condition, or it may satisfy
a return condition without yet carrying the matching return value.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`, function
`DFS`)][abdulaziz2025graphtraversalafp]; the explicit fuel is this module's rendering. -/
def dfsFuel : ℕ → DFSState V VSet → DFSState V VSet
  | 0, σ => σ
  | n + 1, σ =>
      match σ.stack with
      | [] => D.dfsRet1 σ
      | v :: _ =>
          if v = D.t then D.dfsRet2 σ
          else if D.set2.diff (D.P.neighb D.G v) σ.seen ≠ D.P.vset.empty then
            dfsFuel n (D.dfsUpd1 σ)
          else
            dfsFuel n (D.dfsUpd2 σ)

/-- The unseen-vertex count (`call_1_measure` in `DFS.thy`): the
number of vertices of the abstract graph that haven't been seen.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`call_1_measure`)][abdulaziz2025graphtraversalafp]. -/
noncomputable def call_1_measure (σ : DFSState V VSet) : ℕ :=
  (dVs (D.P.digraphAbs D.G) \ D.P.vset.tSet σ.seen).ncard

/-- The potential that bounds the recursion for well-formed states in a
`DFSContext`, and that sizes the fuel in `dfs`.  It adds the stack's
*length* to twice the unseen-vertex count, rather than counting
distinct stack vertices.  Weighting the unseen vertices by two is then
enough for the branches that actually occur under well-formedness,
since a push sees one new vertex while lengthening the stack by only
one, and a pop shortens the stack even when its head was duplicated.
That last point is what buys the well-formedness-only termination proof
below.  Without well-formedness the potential need not bound the
recursion at all. -/
noncomputable def dfsMeasure (σ : DFSState V VSet) : ℕ :=
  2 * D.call_1_measure σ + σ.stack.length

/-! ## The five invariants -/

/-- The represented seen set satisfies its representation invariant
(`invar_well_formed`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`invar_well_formed`)][abdulaziz2025graphtraversalafp]. -/
def invarWellFormed (σ : DFSState V VSet) : Prop :=
  D.P.vset.invar σ.seen

/-- Reading the stack from bottom to top gives a walk in the abstract graph
(`invar_stack_walk`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`invar_stack_walk`)][abdulaziz2025graphtraversalafp]. -/
def invarStackWalk (σ : DFSState V VSet) : Prop :=
  VWalk (D.P.digraphAbs D.G) σ.stack.reverse

/-- The stack is distinct, everything on it has been seen, and `seen`
contains only vertices of the abstract graph (`invar_seen_stack`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`invar_seen_stack`)][abdulaziz2025graphtraversalafp]. -/
def invarSeenStack (σ : DFSState V VSet) : Prop :=
  σ.stack.Nodup ∧ {x | x ∈ σ.stack} ⊆ D.P.vset.tSet σ.seen ∧
    D.P.vset.tSet σ.seen ⊆ dVs (D.P.digraphAbs D.G)

/-- A nonempty stack still has the source at its bottom
(`invar_s_in_stack`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`invar_s_in_stack`)][abdulaziz2025graphtraversalafp]. -/
def invarSInStack (σ : DFSState V VSet) : Prop :=
  σ.stack ≠ [] → σ.stack.getLast? = some D.s

/-- Every distinct walk to the target from a seen vertex meets the stack
(`invar_visited_through_seen`).  This is the invariant that does the real
work when the search reports failure: an empty stack then leaves no room
for such a walk.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`invar_visited_through_seen`)][abdulaziz2025graphtraversalafp]. -/
def invarVisitedThroughSeen (σ : DFSState V VSet) : Prop :=
  ∀ v ∈ D.P.vset.tSet σ.seen, ∀ p,
    VWalkBet (D.P.digraphAbs D.G) v p D.t ∧ p.Nodup →
      {x | x ∈ p} ∩ {x | x ∈ σ.stack} ≠ ∅

/-- The seen set of the first state is contained in that of the second
(`state_rel_1`).  Isabelle defines this inside `DFS_thms`, but the definition
uses no hypothesis, so it sits with the invariants here.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`, `state_rel_1`, in
`DFS_thms`)][abdulaziz2025graphtraversalafp]. -/
def stateRel1 (σ τ : DFSState V VSet) : Prop :=
  D.P.vset.tSet σ.seen ⊆ D.P.vset.tSet τ.seen

/-! ## The four branches -/

/-- The push update, spelled out once the head of the stack is known. -/
theorem dfsUpd1_of_stack {σ : DFSState V VSet} {v : V} {tl : List V}
    (h : σ.stack = v :: tl) :
    D.dfsUpd1 σ =
      { σ with
        stack := D.P.vset.sel (D.set2.diff (D.P.neighb D.G v) σ.seen) :: σ.stack,
        seen := D.P.vset.insert
          (D.P.vset.sel (D.set2.diff (D.P.neighb D.G v) σ.seen)) σ.seen } := by
  unfold dfsUpd1
  rw [h]

/-- One of the four branches always applies (`DFS_cases`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_cases`)][abdulaziz2025graphtraversalafp]. -/
theorem dfs_cases (σ : DFSState V VSet) :
    D.dfsCall1Conds σ ∨ D.dfsCall2Conds σ ∨ D.dfsRet1Conds σ ∨
      D.dfsRet2Conds σ := by
  cases h : σ.stack with
  | nil => exact Or.inr (Or.inr (Or.inl h))
  | cons v tl =>
      by_cases hvt : v = D.t
      · subst hvt; exact Or.inr (Or.inr (Or.inr ⟨tl, h⟩))
      · by_cases hdiff : D.set2.diff (D.P.neighb D.G v) σ.seen = D.P.vset.empty
        · exact Or.inr (Or.inl ⟨v, tl, h, hvt, hdiff⟩)
        · exact Or.inl ⟨v, tl, h, hvt, hdiff⟩

/-- The fueled equation for the push branch.  The right-hand side still
truncates when `n` is too small; the top-level equation, under
well-formedness, is `DFSContext.dfs_call1`. -/
theorem dfsFuel_succ_call1 {n : ℕ} {σ : DFSState V VSet}
    (h : D.dfsCall1Conds σ) :
    D.dfsFuel (n + 1) σ = D.dfsFuel n (D.dfsUpd1 σ) := by
  obtain ⟨v, tl, hstack, hvt, hdiff⟩ := h
  simp [dfsFuel, hstack, hvt, hdiff]

/-- The fueled equation for the pop branch; `DFSContext.dfs_call2` is
the top-level version. -/
theorem dfsFuel_succ_call2 {n : ℕ} {σ : DFSState V VSet}
    (h : D.dfsCall2Conds σ) :
    D.dfsFuel (n + 1) σ = D.dfsFuel n (D.dfsUpd2 σ) := by
  obtain ⟨v, tl, hstack, hvt, hdiff⟩ := h
  simp [dfsFuel, hstack, hvt, hdiff]

/-- The fueled equation for the unsuccessful return, given at least one
unit of fuel to inspect the state; `dfs_ret1` below is the top-level
version. -/
theorem dfsFuel_succ_ret1 {n : ℕ} {σ : DFSState V VSet}
    (h : D.dfsRet1Conds σ) : D.dfsFuel (n + 1) σ = D.dfsRet1 σ := by
  have hstack : σ.stack = [] := h
  simp [dfsFuel, hstack]

/-- The fueled equation for the successful return; `dfs_ret2` below is
the top-level version. -/
theorem dfsFuel_succ_ret2 {n : ℕ} {σ : DFSState V VSet}
    (h : D.dfsRet2Conds σ) : D.dfsFuel (n + 1) σ = D.dfsRet2 σ := by
  obtain ⟨tl, hstack⟩ := h
  simp [dfsFuel, hstack]

/-! ## Terminal states and fuel stability

These lemmas need no hypotheses on the graph or the state.  They are
what lets a run with one sufficient fuel bound be identified with a run
with any other, which is how executable and refinement arguments move
between `dfs` and a fuel bound of their own. -/

/-- A state at which the recursion has actually returned: one of the two
return conditions holds, and the return value is the one that branch
sets.  The second half matters because fuel can run out at a state
satisfying a return condition before the algorithm inspects it, leaving
whatever return value the starting state carried. -/
def dfsTerminal (σ : DFSState V VSet) : Prop :=
  (D.dfsRet1Conds σ ∧ σ.ret = .notReachable) ∨
    (D.dfsRet2Conds σ ∧ σ.ret = .reachable)

theorem dfsTerminal_dfsRet1 {σ : DFSState V VSet}
    (hc : D.dfsRet1Conds σ) : D.dfsTerminal (D.dfsRet1 σ) :=
  Or.inl ⟨hc, rfl⟩

theorem dfsTerminal_dfsRet2 {σ : DFSState V VSet}
    (hc : D.dfsRet2Conds σ) : D.dfsTerminal (D.dfsRet2 σ) :=
  Or.inr ⟨hc, rfl⟩

/-- A terminal state doesn't move, however much fuel it gets.  With no
fuel it is left alone, and with fuel the return branch it satisfies sets
the return value it already carries. -/
theorem dfsFuel_of_dfsTerminal {n : ℕ} {σ : DFSState V VSet}
    (h : D.dfsTerminal σ) : D.dfsFuel n σ = σ := by
  cases n with
  | zero => rfl
  | succ n =>
      rcases h with ⟨hc, hret⟩ | ⟨hc, hret⟩
      · rw [D.dfsFuel_succ_ret1 hc]
        cases σ
        cases hret
        rfl
      · rw [D.dfsFuel_succ_ret2 hc]
        cases σ
        cases hret
        rfl

private theorem dfsFuel_add_of_dfsTerminal {n : ℕ} {σ : DFSState V VSet}
    (h : D.dfsTerminal (D.dfsFuel n σ)) (k : ℕ) :
    D.dfsFuel (n + k) σ = D.dfsFuel n σ := by
  induction n generalizing σ with
  | zero => exact D.dfsFuel_of_dfsTerminal h
  | succ n ih =>
      have hsucc : n + 1 + k = (n + k) + 1 := by omega
      rcases D.dfs_cases σ with hc | hc | hc | hc
      · rw [hsucc, D.dfsFuel_succ_call1 hc, D.dfsFuel_succ_call1 hc]
        apply ih
        rwa [D.dfsFuel_succ_call1 hc] at h
      · rw [hsucc, D.dfsFuel_succ_call2 hc, D.dfsFuel_succ_call2 hc]
        apply ih
        rwa [D.dfsFuel_succ_call2 hc] at h
      · rw [hsucc, D.dfsFuel_succ_ret1 hc, D.dfsFuel_succ_ret1 hc]
      · rw [hsucc, D.dfsFuel_succ_ret2 hc, D.dfsFuel_succ_ret2 hc]

/-- Fuel stability: once a run has reached a terminal state, giving it
more fuel doesn't change the result. -/
theorem dfsFuel_eq_of_le_of_dfsTerminal {m n : ℕ} {σ : DFSState V VSet}
    (h : D.dfsTerminal (D.dfsFuel n σ)) (hnm : n ≤ m) :
    D.dfsFuel m σ = D.dfsFuel n σ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  exact D.dfsFuel_add_of_dfsTerminal h k

/-- Any two amounts of fuel that both reach a terminal state give the
same state. -/
theorem dfsFuel_eq_of_dfsTerminal {m n : ℕ} {σ : DFSState V VSet}
    (hm : D.dfsTerminal (D.dfsFuel m σ))
    (hn : D.dfsTerminal (D.dfsFuel n σ)) :
    D.dfsFuel m σ = D.dfsFuel n σ := by
  rcases le_total m n with h | h
  · exact (D.dfsFuel_eq_of_le_of_dfsTerminal hm h).symm
  · exact D.dfsFuel_eq_of_le_of_dfsTerminal hn h

/-! ## The top-level run

`dfs` sizes its own fuel from the length potential.  The context below
shows that this is always enough from a well-formed state; at a
malformed state the function still runs that many steps and may
truncate, and no call equation is claimed there. -/

/-- Depth-first search (`DFS`), as a total function: the fueled run with
one more unit of fuel than the length potential of the starting state.
`Set.ncard` in the potential makes this noncomputable, even though
`dfsFuel` itself computes from the data.  The extra unit lets the run
inspect the state it reaches after its last recursive call and take a
return branch.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`, function
`DFS`)][abdulaziz2025graphtraversalafp]; the length-potential fuel is this module's rendering. -/
noncomputable def dfs (σ : DFSState V VSet) : DFSState V VSet :=
  D.dfsFuel (D.dfsMeasure σ + 1) σ

/-- The top-level run is always some fueled run.  Preservation
arguments use this, since they hold for every amount of fuel. -/
theorem exists_dfsFuel_eq_dfs (σ : DFSState V VSet) :
    ∃ n, D.dfs σ = D.dfsFuel n σ :=
  ⟨_, rfl⟩

/-- The unsuccessful return equation for the top-level run.  It needs no
hypothesis beyond the branch condition, because `dfs` always has at
least one unit of fuel to inspect the state. -/
theorem dfs_ret1 {σ : DFSState V VSet} (hc : D.dfsRet1Conds σ) :
    D.dfs σ = D.dfsRet1 σ :=
  D.dfsFuel_succ_ret1 hc

/-- The successful return equation for the top-level run, likewise. -/
theorem dfs_ret2 {σ : DFSState V VSet} (hc : D.dfsRet2Conds σ) :
    D.dfs σ = D.dfsRet2 σ :=
  D.dfsFuel_succ_ret2 hc

end DFSData

/-- Depth-first search data together with its hypotheses
(Isabelle's `DFS_thms`, which extends `DFS` by assuming `DFS_axioms`): the
graph invariant, the two finiteness conditions, and that the source is a
vertex of the abstract graph.  Preservation, termination, and correctness
run below, as they do in `DFS_thms`; a few return-branch cases in those
families wouldn't need a hypothesis on their own, and they aren't split away
from the push and pop cases that do.  Dot notation reaches the `DFSData`
definitions above through this inheritance.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`, `DFS_thms` and
`DFS_axioms`)][abdulaziz2025graphtraversalafp]. -/
structure DFSContext (V AdjMap VSet : Type*) [DecidableEq V]
    [DecidableEq VSet] extends DFSData V AdjMap VSet where
  graphInv : P.graphInv G
  finiteGraph : P.finiteGraph G
  finiteVSets : P.finiteVSets
  s_mem : s ∈ dVs (P.digraphAbs G)

namespace DFSContext

variable {V AdjMap VSet : Type*} [DecidableEq V] [DecidableEq VSet]
  (C : DFSContext V AdjMap VSet)

/-! ## Abstraction helpers -/

/-- Every stored or default neighbourhood satisfies the vertex-set
invariant. -/
theorem neighb_invar (v : V) : C.P.vset.invar (C.P.neighb C.G v) := by
  unfold PairGraphData.neighb
  cases h : C.P.adjmap.lookup C.G v with
  | none => exact C.P.vset.invar_empty
  | some s => exact C.graphInv.2 v s h

/-- Membership in a represented neighbourhood is membership in the
abstract graph (`are_connected_abs`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`are_connected_abs`)][abdulaziz2025graphtraversalafp]. -/
theorem mem_tSet_neighb_iff (u v : V) :
    v ∈ C.P.vset.tSet (C.P.neighb C.G u) ↔ (u, v) ∈ C.P.digraphAbs C.G :=
  (C.P.vset.set_isin (C.neighb_invar u)).symm

/-- The abstract graph has finitely many vertices, since only finitely many
vertices have stored neighbourhoods and each neighbourhood is finite. -/
theorem finite_dVs : (dVs (C.P.digraphAbs C.G)).Finite := by
  have hfin : {v | C.P.adjmap.lookup C.G v ≠ none}.Finite := C.finiteGraph
  apply Set.Finite.subset
    (hfin.union (hfin.biUnion fun v _ => C.finiteVSets (C.P.neighb C.G v)))
  intro x hx
  obtain ⟨u, hu | hu⟩ := hx
  · -- `x` has an outgoing edge, so it has a stored neighbourhood.
    left
    change C.P.adjmap.lookup C.G x ≠ none
    intro hnone
    have hmem : u ∈ C.P.vset.tSet (C.P.neighb C.G x) :=
      (C.mem_tSet_neighb_iff x u).mpr hu
    unfold PairGraphData.neighb at hmem
    rw [hnone] at hmem
    simp [C.P.vset.set_empty] at hmem
  · -- `x` lies in the stored neighbourhood of its predecessor.
    right
    have hmem : x ∈ C.P.vset.tSet (C.P.neighb C.G u) :=
      (C.mem_tSet_neighb_iff u x).mpr hu
    refine Set.mem_biUnion ?_ hmem
    change C.P.adjmap.lookup C.G u ≠ none
    intro hnone
    unfold PairGraphData.neighb at hmem
    rw [hnone] at hmem
    simp [C.P.vset.set_empty] at hmem

private theorem sel_diff_mem {σ : DFSState V VSet} {v : V}
    (hwf : C.invarWellFormed σ)
    (hdiff : C.set2.diff (C.P.neighb C.G v) σ.seen ≠ C.P.vset.empty) :
    C.P.vset.sel (C.set2.diff (C.P.neighb C.G v) σ.seen) ∈
        C.P.vset.tSet (C.P.neighb C.G v) ∧
      C.P.vset.sel (C.set2.diff (C.P.neighb C.G v) σ.seen) ∉
        C.P.vset.tSet σ.seen := by
  have hinv := C.set2.invar_diff (C.neighb_invar v) hwf
  have hmem := (C.P.vset.set_isin hinv).mp (C.P.vset.choose hdiff)
  rwa [C.set2.set_diff (C.neighb_invar v) hwf] at hmem

private theorem neighb_subset_seen {σ : DFSState V VSet} {v : V}
    (hwf : C.invarWellFormed σ)
    (hdiff : C.set2.diff (C.P.neighb C.G v) σ.seen = C.P.vset.empty) :
    C.P.vset.tSet (C.P.neighb C.G v) ⊆ C.P.vset.tSet σ.seen := by
  have h : C.P.vset.tSet (C.set2.diff (C.P.neighb C.G v) σ.seen) = ∅ := by
    rw [hdiff]; exact C.P.vset.set_empty
  rw [C.set2.set_diff (C.neighb_invar v) hwf] at h
  exact Set.sdiff_eq_empty.mp h

/-! ## Preservation under one branch

Each invariant survives the push, the pop, and both returns.  The returns
change only the return value, so those cases are immediate; they're stated
anyway because the whole-run argument runs through all four branches.  The
assumptions are the ones the Isabelle lemmas carry, even in the couple of
places where Lean's proof gets by without one of them. -/

theorem invarWellFormed_dfsUpd1 {σ : DFSState V VSet}
    (hc : C.dfsCall1Conds σ) (hwf : C.invarWellFormed σ) :
    C.invarWellFormed (C.dfsUpd1 σ) := by
  obtain ⟨v, tl, hstack, _, _⟩ := hc
  rw [C.dfsUpd1_of_stack hstack]
  exact C.P.vset.invar_insert hwf

theorem invarWellFormed_dfsUpd2 {σ : DFSState V VSet}
    (_hc : C.dfsCall2Conds σ) (hwf : C.invarWellFormed σ) :
    C.invarWellFormed (C.dfsUpd2 σ) :=
  hwf

theorem invarWellFormed_dfsRet1 {σ : DFSState V VSet}
    (_hc : C.dfsRet1Conds σ) (hwf : C.invarWellFormed σ) :
    C.invarWellFormed (C.dfsRet1 σ) :=
  hwf

theorem invarWellFormed_dfsRet2 {σ : DFSState V VSet}
    (_hc : C.dfsRet2Conds σ) (hwf : C.invarWellFormed σ) :
    C.invarWellFormed (C.dfsRet2 σ) :=
  hwf

theorem invarStackWalk_dfsUpd1 {σ : DFSState V VSet}
    (hc : C.dfsCall1Conds σ) (hwf : C.invarWellFormed σ)
    (h : C.invarStackWalk σ) : C.invarStackWalk (C.dfsUpd1 σ) := by
  obtain ⟨v, tl, hstack, _, hdiff⟩ := hc
  have hsel := C.sel_diff_mem hwf hdiff
  have hedge : (v, C.P.vset.sel (C.set2.diff (C.P.neighb C.G v) σ.seen)) ∈
      C.P.digraphAbs C.G := (C.mem_tSet_neighb_iff v _).mp hsel.1
  have hwalk : VWalk (C.P.digraphAbs C.G) (tl.reverse ++ [v]) := by
    simpa [DFSData.invarStackWalk, hstack] using h
  rw [C.dfsUpd1_of_stack hstack]
  simpa [DFSData.invarStackWalk, hstack, List.reverse_cons, List.append_assoc] using
    vwalk_append_edge hwalk hedge

theorem invarStackWalk_dfsUpd2 {σ : DFSState V VSet}
    (hc : C.dfsCall2Conds σ) (h : C.invarStackWalk σ) :
    C.invarStackWalk (C.dfsUpd2 σ) := by
  obtain ⟨v, tl, hstack, _, _⟩ := hc
  have hwalk : VWalk (C.P.digraphAbs C.G) (tl.reverse ++ [v]) := by
    simpa [DFSData.invarStackWalk, hstack] using h
  simpa [DFSData.invarStackWalk, DFSData.dfsUpd2, hstack] using vwalk_of_append_singleton hwalk

theorem invarStackWalk_dfsRet1 {σ : DFSState V VSet}
    (_hc : C.dfsRet1Conds σ) (h : C.invarStackWalk σ) :
    C.invarStackWalk (C.dfsRet1 σ) :=
  h

theorem invarStackWalk_dfsRet2 {σ : DFSState V VSet}
    (_hc : C.dfsRet2Conds σ) (h : C.invarStackWalk σ) :
    C.invarStackWalk (C.dfsRet2 σ) :=
  h

theorem invarSeenStack_dfsUpd1 {σ : DFSState V VSet}
    (hc : C.dfsCall1Conds σ) (hwf : C.invarWellFormed σ)
    (h : C.invarSeenStack σ) : C.invarSeenStack (C.dfsUpd1 σ) := by
  obtain ⟨v, tl, hstack, _, hdiff⟩ := hc
  obtain ⟨hnd, hsub, hseen⟩ := h
  have hsel := C.sel_diff_mem hwf hdiff
  set u := C.P.vset.sel (C.set2.diff (C.P.neighb C.G v) σ.seen) with hu
  have hedge : (v, u) ∈ C.P.digraphAbs C.G := (C.mem_tSet_neighb_iff v _).mp hsel.1
  have hu_stack : u ∉ σ.stack := fun hm => hsel.2 (hsub hm)
  rw [C.dfsUpd1_of_stack hstack, ← hu]
  refine ⟨List.nodup_cons.mpr ⟨hu_stack, hnd⟩, ?_, ?_⟩
  · intro x hx
    rw [C.P.vset.set_insert hwf]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (hsub hx)
  · intro x hx
    rw [C.P.vset.set_insert hwf] at hx
    rcases hx with hx | hx
    · have : x = u := hx
      subst this
      exact ⟨v, Or.inr hedge⟩
    · exact hseen hx

theorem invarSeenStack_dfsUpd2 {σ : DFSState V VSet}
    (hc : C.dfsCall2Conds σ) (_hwf : C.invarWellFormed σ)
    (h : C.invarSeenStack σ) : C.invarSeenStack (C.dfsUpd2 σ) := by
  obtain ⟨v, tl, hstack, _, _⟩ := hc
  obtain ⟨hnd, hsub, hseen⟩ := h
  rw [hstack] at hnd hsub
  refine ⟨?_, ?_, hseen⟩
  · simpa [DFSData.dfsUpd2, hstack] using (List.nodup_cons.mp hnd).2
  · intro x hx
    apply hsub
    have : x ∈ tl := by simpa [DFSData.dfsUpd2, hstack] using hx
    exact List.mem_cons_of_mem v this

theorem invarSeenStack_dfsRet1 {σ : DFSState V VSet}
    (_hc : C.dfsRet1Conds σ) (h : C.invarSeenStack σ) :
    C.invarSeenStack (C.dfsRet1 σ) :=
  h

theorem invarSeenStack_dfsRet2 {σ : DFSState V VSet}
    (_hc : C.dfsRet2Conds σ) (h : C.invarSeenStack σ) :
    C.invarSeenStack (C.dfsRet2 σ) :=
  h

theorem invarSInStack_dfsUpd1 {σ : DFSState V VSet}
    (hc : C.dfsCall1Conds σ) (_hwf : C.invarWellFormed σ)
    (h : C.invarSInStack σ) : C.invarSInStack (C.dfsUpd1 σ) := by
  obtain ⟨v, tl, hstack, _, _⟩ := hc
  have hne : σ.stack ≠ [] := by rw [hstack]; simp
  rw [C.dfsUpd1_of_stack hstack]
  intro _
  change (_ :: σ.stack).getLast? = some C.s
  rw [List.getLast?_cons_of_ne_nil hne]
  exact h hne

theorem invarSInStack_dfsUpd2 {σ : DFSState V VSet}
    (hc : C.dfsCall2Conds σ) (_hwf : C.invarWellFormed σ)
    (h : C.invarSInStack σ) : C.invarSInStack (C.dfsUpd2 σ) := by
  obtain ⟨v, tl, hstack, _, _⟩ := hc
  intro hne
  have htl : tl ≠ [] := by simpa [DFSData.dfsUpd2, hstack] using hne
  have hlast := h (by rw [hstack]; simp)
  rw [hstack, List.getLast?_cons_of_ne_nil htl] at hlast
  simpa [DFSData.dfsUpd2, hstack] using hlast

theorem invarSInStack_dfsRet1 {σ : DFSState V VSet}
    (_hc : C.dfsRet1Conds σ) (h : C.invarSInStack σ) :
    C.invarSInStack (C.dfsRet1 σ) :=
  h

theorem invarSInStack_dfsRet2 {σ : DFSState V VSet}
    (_hc : C.dfsRet2Conds σ) (h : C.invarSInStack σ) :
    C.invarSInStack (C.dfsRet2 σ) :=
  h

theorem invarVisitedThroughSeen_dfsUpd1 {σ : DFSState V VSet}
    (hc : C.dfsCall1Conds σ) (hwf : C.invarWellFormed σ)
    (_hseen : C.invarSeenStack σ) (h : C.invarVisitedThroughSeen σ) :
    C.invarVisitedThroughSeen (C.dfsUpd1 σ) := by
  obtain ⟨v, tl, hstack, _, _⟩ := hc
  set u := C.P.vset.sel (C.set2.diff (C.P.neighb C.G v) σ.seen) with hu
  rw [C.dfsUpd1_of_stack hstack, ← hu]
  intro w hw p hp
  rw [C.P.vset.set_insert hwf] at hw
  rcases hw with hw | hw
  · -- The walk starts at the vertex just pushed, so it meets the new stack
    -- at its own first vertex.
    have : w = u := hw
    subst this
    exact inter_ne_empty_of_mem (mem_of_vwalkBet hp.1) (by simp)
  · obtain ⟨x, hxp, hxstack⟩ :=
      Set.nonempty_iff_ne_empty.mpr (h w hw p hp)
    exact inter_ne_empty_of_mem hxp (List.mem_cons_of_mem u hxstack)

/-- Popping a vertex (`invar_visited_through_seen_holds_2`): popping one
with no unseen neighbours preserves `invar_visited_through_seen`.  This is
the one invariant obligation that isn't automatic, and the proof follows
Isabelle's case analysis.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`invar_visited_through_seen_holds_2`)][abdulaziz2025graphtraversalafp]. -/
theorem invarVisitedThroughSeen_dfsUpd2 {σ : DFSState V VSet}
    (hc : C.dfsCall2Conds σ) (hwf : C.invarWellFormed σ)
    (_hseen : C.invarSeenStack σ) (h : C.invarVisitedThroughSeen σ) :
    C.invarVisitedThroughSeen (C.dfsUpd2 σ) := by
  obtain ⟨v, tl, hstack, hvt, hdiff⟩ := hc
  intro w hw p hp
  obtain ⟨hbet, hnd⟩ := hp
  -- A distinct walk from the seen vertex `w` to the target meets the old
  -- stack `v :: tl` somewhere, say at `x`.
  obtain ⟨x, hxp, hxstack⟩ :=
    Set.nonempty_iff_ne_empty.mpr (h w hw p ⟨hbet, hnd⟩)
  by_cases hxtl : x ∈ tl
  · -- If `x` is still on the stack after the pop, we're done.
    exact inter_ne_empty_of_mem hxp (by simpa [DFSData.dfsUpd2, hstack] using hxtl)
  · -- The interesting case: the walk meets the old stack at `v`, the vertex
    -- about to be popped.  Write the walk as `p1 ++ v :: p2`.
    have hxv : x = v := by
      have hm : x ∈ v :: tl := hstack ▸ hxstack
      rcases List.mem_cons.mp hm with rfl | hm
      · rfl
      · exact absurd hm hxtl
    rw [hxv] at hxp
    obtain ⟨p1, p2, hp_eq⟩ := List.append_of_mem hxp
    cases p2 with
    | nil =>
        -- Case a: the walk ends at `v`, which would make `v` the target and
        -- contradict the pop branch's conditions.
        exfalso
        have hlast := hbet.2.2.2
        rw [hp_eq] at hlast
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.some.injEq] at hlast
        exact hvt hlast
    | cons y p2 =>
        -- Case b: the walk leaves `v` along an edge to `y`.  The pop branch
        -- says every neighbour of `v` has been seen, so the invariant at the
        -- old state applies to the suffix starting at `y`, and that suffix
        -- meets the old stack.  Distinctness keeps `v` out of the suffix, so
        -- the meeting point lies in `tl`.
        have hsuff : VWalkBet (C.P.digraphAbs C.G) v (v :: y :: p2) C.t := by
          rw [hp_eq] at hbet
          exact vwalkBet_of_append_cons hbet
        have hedge : (v, y) ∈ C.P.digraphAbs C.G := vwalk_cons_edge hsuff.1
        have hy_seen : y ∈ C.P.vset.tSet σ.seen :=
          C.neighb_subset_seen hwf hdiff ((C.mem_tSet_neighb_iff v y).mpr hedge)
        have hbet_y : VWalkBet (C.P.digraphAbs C.G) y (y :: p2) C.t :=
          vwalkBet_of_append_cons (p := [v]) hsuff
        rw [hp_eq] at hnd
        have hnd_suff : (v :: y :: p2).Nodup := (List.nodup_append.mp hnd).2.1
        have hv_not : v ∉ y :: p2 := (List.nodup_cons.mp hnd_suff).1
        have hnd_y : (y :: p2).Nodup := (List.nodup_cons.mp hnd_suff).2
        obtain ⟨z, hzp, hzstack⟩ :=
          Set.nonempty_iff_ne_empty.mpr (h y hy_seen (y :: p2) ⟨hbet_y, hnd_y⟩)
        have hztl : z ∈ tl := by
          have hm : z ∈ v :: tl := hstack ▸ hzstack
          rcases List.mem_cons.mp hm with rfl | hm
          · exact absurd hzp hv_not
          · exact hm
        apply inter_ne_empty_of_mem (u := z) (q := (C.dfsUpd2 σ).stack)
        · rw [hp_eq]
          exact List.mem_append_right p1 (List.mem_cons_of_mem v hzp)
        · simpa [DFSData.dfsUpd2, hstack] using hztl

theorem invarVisitedThroughSeen_dfsRet1 {σ : DFSState V VSet}
    (_hc : C.dfsRet1Conds σ) (h : C.invarVisitedThroughSeen σ) :
    C.invarVisitedThroughSeen (C.dfsRet1 σ) :=
  h

theorem invarVisitedThroughSeen_dfsRet2 {σ : DFSState V VSet}
    (_hc : C.dfsRet2Conds σ) (h : C.invarVisitedThroughSeen σ) :
    C.invarVisitedThroughSeen (C.dfsRet2 σ) :=
  h

theorem stateRel1_refl (σ : DFSState V VSet) : C.stateRel1 σ σ :=
  Set.Subset.refl _

theorem stateRel1_trans {σ τ ρ : DFSState V VSet}
    (h₁ : C.stateRel1 σ τ) (h₂ : C.stateRel1 τ ρ) : C.stateRel1 σ ρ :=
  h₁.trans h₂

theorem stateRel1_dfsUpd1 {σ : DFSState V VSet}
    (hc : C.dfsCall1Conds σ) (hwf : C.invarWellFormed σ) :
    C.stateRel1 σ (C.dfsUpd1 σ) := by
  obtain ⟨v, tl, hstack, _, _⟩ := hc
  rw [C.dfsUpd1_of_stack hstack]
  intro x hx
  rw [C.P.vset.set_insert hwf]
  exact Or.inr hx

theorem stateRel1_dfsUpd2 {σ : DFSState V VSet}
    (_hc : C.dfsCall2Conds σ) (_hwf : C.invarWellFormed σ) :
    C.stateRel1 σ (C.dfsUpd2 σ) :=
  Set.Subset.refl _

theorem stateRel1_dfsRet1 {σ : DFSState V VSet}
    (_hc : C.dfsRet1Conds σ) : C.stateRel1 σ (C.dfsRet1 σ) :=
  Set.Subset.refl _

theorem stateRel1_dfsRet2 {σ : DFSState V VSet}
    (_hc : C.dfsRet2Conds σ) : C.stateRel1 σ (C.dfsRet2 σ) :=
  Set.Subset.refl _

/-! ## Whole-run invariants

A single induction on fuel lifts any property that survives the four
branches to a whole run.  Notice that this works for every amount of
fuel, not just a sufficient one: running out early leaves either an
intermediate call state or a return state that hasn't been inspected
yet, and the invariants hold in both places.  The top-level versions
follow because `dfs` is some fueled run.  Preservation itself doesn't
need to know whether the fuel was sufficient. -/

private theorem dfsFuel_preserves {Q : DFSState V VSet → Prop}
    (h1 : ∀ σ, C.dfsCall1Conds σ → Q σ → Q (C.dfsUpd1 σ))
    (h2 : ∀ σ, C.dfsCall2Conds σ → Q σ → Q (C.dfsUpd2 σ))
    (hr1 : ∀ σ, C.dfsRet1Conds σ → Q σ → Q (C.dfsRet1 σ))
    (hr2 : ∀ σ, C.dfsRet2Conds σ → Q σ → Q (C.dfsRet2 σ)) :
    ∀ {n : ℕ} {σ : DFSState V VSet}, Q σ → Q (C.dfsFuel n σ) := by
  intro n
  induction n with
  | zero => intro σ h; exact h
  | succ n ih =>
      intro σ h
      rcases C.dfs_cases σ with hc | hc | hc | hc
      · rw [C.dfsFuel_succ_call1 hc]; exact ih (h1 σ hc h)
      · rw [C.dfsFuel_succ_call2 hc]; exact ih (h2 σ hc h)
      · rw [C.dfsFuel_succ_ret1 hc]; exact hr1 σ hc h
      · rw [C.dfsFuel_succ_ret2 hc]; exact hr2 σ hc h

private theorem dfs_of_forall_dfsFuel {Q : DFSState V VSet → Prop}
    {σ : DFSState V VSet} (h : ∀ n, Q (C.dfsFuel n σ)) : Q (C.dfs σ) := by
  obtain ⟨n, hn⟩ := C.exists_dfsFuel_eq_dfs σ
  rw [hn]
  exact h n

theorem invarWellFormed_dfsFuel {n : ℕ} {σ : DFSState V VSet}
    (hwf : C.invarWellFormed σ) : C.invarWellFormed (C.dfsFuel n σ) :=
  C.dfsFuel_preserves (fun _ hc h => C.invarWellFormed_dfsUpd1 hc h)
    (fun _ hc h => C.invarWellFormed_dfsUpd2 hc h)
    (fun _ hc h => C.invarWellFormed_dfsRet1 hc h)
    (fun _ hc h => C.invarWellFormed_dfsRet2 hc h) hwf

theorem invarStackWalk_dfsFuel {n : ℕ} {σ : DFSState V VSet}
    (hwf : C.invarWellFormed σ) (h : C.invarStackWalk σ) :
    C.invarStackWalk (C.dfsFuel n σ) :=
  (C.dfsFuel_preserves (Q := fun σ => C.invarWellFormed σ ∧ C.invarStackWalk σ)
    (fun _ hc h => ⟨C.invarWellFormed_dfsUpd1 hc h.1,
      C.invarStackWalk_dfsUpd1 hc h.1 h.2⟩)
    (fun _ hc h => ⟨C.invarWellFormed_dfsUpd2 hc h.1,
      C.invarStackWalk_dfsUpd2 hc h.2⟩)
    (fun _ hc h => ⟨C.invarWellFormed_dfsRet1 hc h.1,
      C.invarStackWalk_dfsRet1 hc h.2⟩)
    (fun _ hc h => ⟨C.invarWellFormed_dfsRet2 hc h.1,
      C.invarStackWalk_dfsRet2 hc h.2⟩) ⟨hwf, h⟩).2

theorem invarSeenStack_dfsFuel {n : ℕ} {σ : DFSState V VSet}
    (hwf : C.invarWellFormed σ) (h : C.invarSeenStack σ) :
    C.invarSeenStack (C.dfsFuel n σ) :=
  (C.dfsFuel_preserves (Q := fun σ => C.invarWellFormed σ ∧ C.invarSeenStack σ)
    (fun _ hc h => ⟨C.invarWellFormed_dfsUpd1 hc h.1,
      C.invarSeenStack_dfsUpd1 hc h.1 h.2⟩)
    (fun _ hc h => ⟨C.invarWellFormed_dfsUpd2 hc h.1,
      C.invarSeenStack_dfsUpd2 hc h.1 h.2⟩)
    (fun _ hc h => ⟨C.invarWellFormed_dfsRet1 hc h.1,
      C.invarSeenStack_dfsRet1 hc h.2⟩)
    (fun _ hc h => ⟨C.invarWellFormed_dfsRet2 hc h.1,
      C.invarSeenStack_dfsRet2 hc h.2⟩) ⟨hwf, h⟩).2

theorem invarSInStack_dfsFuel {n : ℕ} {σ : DFSState V VSet}
    (hwf : C.invarWellFormed σ) (h : C.invarSInStack σ) :
    C.invarSInStack (C.dfsFuel n σ) :=
  (C.dfsFuel_preserves (Q := fun σ => C.invarWellFormed σ ∧ C.invarSInStack σ)
    (fun _ hc h => ⟨C.invarWellFormed_dfsUpd1 hc h.1,
      C.invarSInStack_dfsUpd1 hc h.1 h.2⟩)
    (fun _ hc h => ⟨C.invarWellFormed_dfsUpd2 hc h.1,
      C.invarSInStack_dfsUpd2 hc h.1 h.2⟩)
    (fun _ hc h => ⟨C.invarWellFormed_dfsRet1 hc h.1,
      C.invarSInStack_dfsRet1 hc h.2⟩)
    (fun _ hc h => ⟨C.invarWellFormed_dfsRet2 hc h.1,
      C.invarSInStack_dfsRet2 hc h.2⟩) ⟨hwf, h⟩).2

theorem invarVisitedThroughSeen_dfsFuel {n : ℕ} {σ : DFSState V VSet}
    (hwf : C.invarWellFormed σ) (hseen : C.invarSeenStack σ)
    (h : C.invarVisitedThroughSeen σ) :
    C.invarVisitedThroughSeen (C.dfsFuel n σ) :=
  (C.dfsFuel_preserves
    (Q := fun σ => C.invarWellFormed σ ∧ C.invarSeenStack σ ∧
      C.invarVisitedThroughSeen σ)
    (fun _ hc h => ⟨C.invarWellFormed_dfsUpd1 hc h.1,
      C.invarSeenStack_dfsUpd1 hc h.1 h.2.1,
      C.invarVisitedThroughSeen_dfsUpd1 hc h.1 h.2.1 h.2.2⟩)
    (fun _ hc h => ⟨C.invarWellFormed_dfsUpd2 hc h.1,
      C.invarSeenStack_dfsUpd2 hc h.1 h.2.1,
      C.invarVisitedThroughSeen_dfsUpd2 hc h.1 h.2.1 h.2.2⟩)
    (fun _ hc h => ⟨C.invarWellFormed_dfsRet1 hc h.1,
      C.invarSeenStack_dfsRet1 hc h.2.1,
      C.invarVisitedThroughSeen_dfsRet1 hc h.2.2⟩)
    (fun _ hc h => ⟨C.invarWellFormed_dfsRet2 hc h.1,
      C.invarSeenStack_dfsRet2 hc h.2.1,
      C.invarVisitedThroughSeen_dfsRet2 hc h.2.2⟩) ⟨hwf, hseen, h⟩).2.2

theorem invarWellFormed_dfs {σ : DFSState V VSet}
    (hwf : C.invarWellFormed σ) : C.invarWellFormed (C.dfs σ) :=
  C.dfs_of_forall_dfsFuel fun _ => C.invarWellFormed_dfsFuel hwf

theorem invarStackWalk_dfs {σ : DFSState V VSet}
    (hwf : C.invarWellFormed σ) (h : C.invarStackWalk σ) :
    C.invarStackWalk (C.dfs σ) :=
  C.dfs_of_forall_dfsFuel fun _ => C.invarStackWalk_dfsFuel hwf h

theorem invarSeenStack_dfs {σ : DFSState V VSet}
    (hwf : C.invarWellFormed σ) (h : C.invarSeenStack σ) :
    C.invarSeenStack (C.dfs σ) :=
  C.dfs_of_forall_dfsFuel fun _ => C.invarSeenStack_dfsFuel hwf h

theorem invarSInStack_dfs {σ : DFSState V VSet}
    (hwf : C.invarWellFormed σ) (h : C.invarSInStack σ) :
    C.invarSInStack (C.dfs σ) :=
  C.dfs_of_forall_dfsFuel fun _ => C.invarSInStack_dfsFuel hwf h

/-- The whole run preserves `invar_visited_through_seen`
(`invar_visited_through_seen_holds`).  Preservation goes through every
amount of fuel, so no termination hypothesis belongs here.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`invar_visited_through_seen_holds`)][abdulaziz2025graphtraversalafp]. -/
theorem invarVisitedThroughSeen_dfs {σ : DFSState V VSet}
    (hwf : C.invarWellFormed σ) (hseen : C.invarSeenStack σ)
    (h : C.invarVisitedThroughSeen σ) :
    C.invarVisitedThroughSeen (C.dfs σ) :=
  C.dfs_of_forall_dfsFuel fun _ => C.invarVisitedThroughSeen_dfsFuel hwf hseen h

/-- The seen set only grows during a fueled run, sufficient or not; the
top-level `state_rel_1_holds` is `stateRel1_dfs` just below.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`state_rel_1_holds`)][abdulaziz2025graphtraversalafp]; that lemma is the top-level run below;
the fueled form is stated here. -/
theorem stateRel1_dfsFuel {n : ℕ} {σ : DFSState V VSet}
    (hwf : C.invarWellFormed σ) : C.stateRel1 σ (C.dfsFuel n σ) := by
  induction n generalizing σ with
  | zero => exact C.stateRel1_refl σ
  | succ n ih =>
      rcases C.dfs_cases σ with hc | hc | hc | hc
      · rw [C.dfsFuel_succ_call1 hc]
        exact C.stateRel1_trans (C.stateRel1_dfsUpd1 hc hwf)
          (ih (C.invarWellFormed_dfsUpd1 hc hwf))
      · rw [C.dfsFuel_succ_call2 hc]
        exact C.stateRel1_trans (C.stateRel1_dfsUpd2 hc hwf)
          (ih (C.invarWellFormed_dfsUpd2 hc hwf))
      · rw [C.dfsFuel_succ_ret1 hc]; exact C.stateRel1_dfsRet1 hc
      · rw [C.dfsFuel_succ_ret2 hc]; exact C.stateRel1_dfsRet2 hc

theorem stateRel1_dfs {σ : DFSState V VSet} (hwf : C.invarWellFormed σ) :
    C.stateRel1 σ (C.dfs σ) :=
  C.dfs_of_forall_dfsFuel fun _ => C.stateRel1_dfsFuel hwf

/-! ## The length potential and termination

The context's graph hypotheses do their termination work through one
fact: at a push from a well-formed state, the vertex chosen from the
represented difference really is a neighbour in the abstract graph that
`seen` doesn't yet contain, and that graph has finitely many vertices.
The length potential asks for nothing else about the state.  The stack
may repeat vertices, contain
vertices outside the graph, or miss the source entirely, and `seen` may
abstract to vertices the graph doesn't have; the potential still drops
at every call and well-formedness survives. -/

private theorem call_1_measure_dfsUpd1_add_one {σ : DFSState V VSet}
    (hc : C.dfsCall1Conds σ) (hwf : C.invarWellFormed σ) :
    C.call_1_measure (C.dfsUpd1 σ) + 1 = C.call_1_measure σ := by
  obtain ⟨v, tl, hstack, _, hdiff⟩ := hc
  have hsel := C.sel_diff_mem hwf hdiff
  set u := C.P.vset.sel (C.set2.diff (C.P.neighb C.G v) σ.seen) with hu
  have hedge : (v, u) ∈ C.P.digraphAbs C.G := (C.mem_tSet_neighb_iff v _).mp hsel.1
  have hu_unseen : u ∈ dVs (C.P.digraphAbs C.G) \ C.P.vset.tSet σ.seen :=
    ⟨⟨v, Or.inr hedge⟩, hsel.2⟩
  have hfin : (dVs (C.P.digraphAbs C.G) \ C.P.vset.tSet σ.seen).Finite :=
    C.finite_dVs.subset Set.sdiff_subset
  have hcard := Set.ncard_sdiff_singleton_add_one hu_unseen hfin
  rw [C.dfsUpd1_of_stack hstack, ← hu]
  unfold DFSData.call_1_measure
  rw [C.P.vset.set_insert hwf]
  have hset : dVs (C.P.digraphAbs C.G) \ ({u} ∪ C.P.vset.tSet σ.seen) =
      (dVs (C.P.digraphAbs C.G) \ C.P.vset.tSet σ.seen) \ {u} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    tauto
  rw [hset]
  exact hcard

/-- A push from a well-formed state sees a new vertex of the abstract
graph, so the unseen-vertex count drops (`call_1_terminates`, without
its seen/stack assumption).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`call_1_terminates`)][abdulaziz2025graphtraversalafp]. -/
theorem call_1_measure_dfsUpd1_lt {σ : DFSState V VSet}
    (hc : C.dfsCall1Conds σ) (hwf : C.invarWellFormed σ) :
    C.call_1_measure (C.dfsUpd1 σ) < C.call_1_measure σ := by
  have h := C.call_1_measure_dfsUpd1_add_one hc hwf
  omega

/-- A pop doesn't change the seen set (`call_2_measure_1`).  The update
touches only the stack, so this holds for every state.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`call_2_measure_1`)][abdulaziz2025graphtraversalafp]. -/
theorem call_1_measure_dfsUpd2 (σ : DFSState V VSet) :
    C.call_1_measure (C.dfsUpd2 σ) = C.call_1_measure σ :=
  rfl

/-- A pop always shortens the stack, duplicated head or not.  This is
the extra strength that the potential spends to drop the seen/stack
invariant from the termination argument. -/
theorem dfsUpd2_stack_length_lt {σ : DFSState V VSet}
    (hc : C.dfsCall2Conds σ) :
    (C.dfsUpd2 σ).stack.length < σ.stack.length := by
  obtain ⟨v, tl, hstack, _, _⟩ := hc
  simp [DFSData.dfsUpd2, hstack]

/-- The length potential drops along a push from a well-formed state:
the potential charges the push one unit for the longer stack and
credits it two for the newly seen vertex. -/
theorem dfsMeasure_dfsUpd1_lt {σ : DFSState V VSet}
    (hc : C.dfsCall1Conds σ) (hwf : C.invarWellFormed σ) :
    C.dfsMeasure (C.dfsUpd1 σ) < C.dfsMeasure σ := by
  have h1 := C.call_1_measure_dfsUpd1_add_one hc hwf
  have h2 : (C.dfsUpd1 σ).stack.length = σ.stack.length + 1 := by
    obtain ⟨v, tl, hstack, _, _⟩ := hc
    rw [C.dfsUpd1_of_stack hstack]
    simp
  unfold DFSData.dfsMeasure
  omega

/-- The length potential drops along a pop, with no assumption on the
state beyond the pop conditions themselves. -/
theorem dfsMeasure_dfsUpd2_lt {σ : DFSState V VSet}
    (hc : C.dfsCall2Conds σ) :
    C.dfsMeasure (C.dfsUpd2 σ) < C.dfsMeasure σ := by
  have h1 := C.call_1_measure_dfsUpd2 σ
  have h2 := C.dfsUpd2_stack_length_lt hc
  unfold DFSData.dfsMeasure
  omega

/-- Termination for the fueled function.  Well-formedness alone is
enough: if there's more fuel than the length potential of the starting
state, the run doesn't truncate, and instead reaches one of the two return
branches with the return value matching the branch.  The proof only has
to carry well-formedness along, because that's the only invariant the
length-potential lemmas ask for. -/
theorem dfsFuel_terminates {n : ℕ} {σ : DFSState V VSet}
    (hn : C.dfsMeasure σ < n) (hwf : C.invarWellFormed σ) :
    (C.dfsRet1Conds (C.dfsFuel n σ) ∧ (C.dfsFuel n σ).ret = .notReachable) ∨
      (C.dfsRet2Conds (C.dfsFuel n σ) ∧ (C.dfsFuel n σ).ret = .reachable) := by
  induction n generalizing σ with
  | zero => exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
      rcases C.dfs_cases σ with hc | hc | hc | hc
      · rw [C.dfsFuel_succ_call1 hc]
        refine ih ?_ (C.invarWellFormed_dfsUpd1 hc hwf)
        have hlt := C.dfsMeasure_dfsUpd1_lt hc hwf
        omega
      · rw [C.dfsFuel_succ_call2 hc]
        refine ih ?_ (C.invarWellFormed_dfsUpd2 hc hwf)
        have hlt := C.dfsMeasure_dfsUpd2_lt hc
        omega
      · rw [C.dfsFuel_succ_ret1 hc]
        exact Or.inl ⟨hc, rfl⟩
      · rw [C.dfsFuel_succ_ret2 hc]
        exact Or.inr ⟨hc, rfl⟩

/-- The top-level run from a well-formed state really returns: the final
state satisfies one of the two return conditions, with the matching
return value. -/
theorem dfsTerminal_dfs {σ : DFSState V VSet} (hwf : C.invarWellFormed σ) :
    C.dfsTerminal (C.dfs σ) :=
  C.dfsFuel_terminates (Nat.lt_succ_self _) hwf

/-- From a well-formed state, any fueled run that reaches a terminal
state is the top-level run.  This is the form executable runs use: a
program can supply its own computable fuel bound, and once that fuel is
shown to be enough, fuel stability identifies the result with `dfs`.
Well-formedness is what says the potential in `dfs` was enough fuel in
the first place. -/
theorem dfs_eq_dfsFuel_of_dfsTerminal {n : ℕ} {σ : DFSState V VSet}
    (hwf : C.invarWellFormed σ) (h : C.dfsTerminal (C.dfsFuel n σ)) :
    C.dfs σ = C.dfsFuel n σ :=
  C.dfsFuel_eq_of_dfsTerminal (C.dfsTerminal_dfs hwf) h

/-- The top-level run is the run fueled by one more than the length
potential.  This holds by definition, malformed states included; the
well-formedness hypothesis is kept in the place callers expect it, and
it is what makes that much fuel sufficient
(`dfsTerminal_dfs`). -/
theorem dfs_eq_dfsFuel_dfsMeasure_add_one {σ : DFSState V VSet}
    (_hwf : C.invarWellFormed σ) :
    C.dfs σ = C.dfsFuel (C.dfsMeasure σ + 1) σ :=
  rfl

/-- The push equation for the top-level run (the first part of
Isabelle's `DFS_simps`, with well-formedness in place of a domain
hypothesis).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_simps`)][abdulaziz2025graphtraversalafp]. -/
theorem dfs_call1 {σ : DFSState V VSet} (hwf : C.invarWellFormed σ)
    (hc : C.dfsCall1Conds σ) : C.dfs σ = C.dfs (C.dfsUpd1 σ) := by
  have hwf' := C.invarWellFormed_dfsUpd1 hc hwf
  rw [C.dfs_eq_dfsFuel_of_dfsTerminal hwf
      (n := (C.dfsMeasure (C.dfsUpd1 σ) + 1) + 1)
      (by rw [C.dfsFuel_succ_call1 hc]; exact C.dfsTerminal_dfs hwf'),
    C.dfsFuel_succ_call1 hc]
  rfl

/-- The pop equation for the top-level run, likewise.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_simps`)][abdulaziz2025graphtraversalafp]. -/
theorem dfs_call2 {σ : DFSState V VSet} (hwf : C.invarWellFormed σ)
    (hc : C.dfsCall2Conds σ) : C.dfs σ = C.dfs (C.dfsUpd2 σ) := by
  have hwf' := C.invarWellFormed_dfsUpd2 hc hwf
  rw [C.dfs_eq_dfsFuel_of_dfsTerminal hwf
      (n := (C.dfsMeasure (C.dfsUpd2 σ) + 1) + 1)
      (by rw [C.dfsFuel_succ_call2 hc]; exact C.dfsTerminal_dfs hwf'),
    C.dfsFuel_succ_call2 hc]
  rfl

/-- Computation induction from well-formedness alone: the step receives
induction hypotheses only for the recursive calls that the branch
conditions allow, and it may assume well-formedness at every state it
sees.  The proof is strong induction on the length potential, which
drops along both calls; no seen/stack invariant has to be carried
through the induction. -/
theorem dfsInduct_of_invarWellFormed {P : DFSState V VSet → Prop}
    {σ : DFSState V VSet} (hwf : C.invarWellFormed σ)
    (step : ∀ σ, C.invarWellFormed σ →
      (C.dfsCall1Conds σ → P (C.dfsUpd1 σ)) →
      (C.dfsCall2Conds σ → P (C.dfsUpd2 σ)) → P σ) : P σ := by
  have key : ∀ n σ, C.dfsMeasure σ = n → C.invarWellFormed σ → P σ := by
    intro n
    refine Nat.strong_induction_on n fun n ih σ hσ hwf => ?_
    exact step σ hwf
      (fun hc => ih _ (by rw [← hσ]; exact C.dfsMeasure_dfsUpd1_lt hc hwf) _ rfl
        (C.invarWellFormed_dfsUpd1 hc hwf))
      (fun hc => ih _ (by rw [← hσ]; exact C.dfsMeasure_dfsUpd2_lt hc) _ rfl
        (C.invarWellFormed_dfsUpd2 hc hwf))
  exact key _ σ rfl hwf

/-- Termination of `dfs` itself, observed at the final state:
well-formedness alone leaves the run at one of the two return branches,
with the matching return value. -/
theorem dfs_terminates {σ : DFSState V VSet} (hwf : C.invarWellFormed σ) :
    (C.dfsRet1Conds (C.dfs σ) ∧ (C.dfs σ).ret = .notReachable) ∨
      (C.dfsRet2Conds (C.dfs σ) ∧ (C.dfs σ).ret = .reachable) :=
  C.dfsTerminal_dfs hwf

/-- An unsuccessful run from a well-formed state really did take the
first return branch (`ret1_holds`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`ret1_holds`)][abdulaziz2025graphtraversalafp]. -/
theorem ret1_holds_dfs {σ : DFSState V VSet} (hwf : C.invarWellFormed σ)
    (hret : (C.dfs σ).ret = .notReachable) : C.dfsRet1Conds (C.dfs σ) := by
  rcases C.dfsTerminal_dfs hwf with ⟨h, -⟩ | ⟨-, h⟩
  · exact h
  · rw [hret] at h; cases h

/-- A successful run from a well-formed state really did take the second
return branch (`ret2_holds`, likewise).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`ret2_holds`)][abdulaziz2025graphtraversalafp]. -/
theorem ret2_holds_dfs {σ : DFSState V VSet} (hwf : C.invarWellFormed σ)
    (hret : (C.dfs σ).ret = .reachable) : C.dfsRet2Conds (C.dfs σ) := by
  rcases C.dfsTerminal_dfs hwf with ⟨-, h⟩ | ⟨h, -⟩
  · rw [hret] at h; cases h
  · exact h

/-! ## What the return branches mean -/

/-- If the stack is empty and `invar_visited_through_seen` holds, there's
nothing for a distinct walk from a seen vertex to meet, so no such walk
exists (`DFS_correct_ret_1`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_correct_ret_1`)][abdulaziz2025graphtraversalafp]. -/
theorem dfsCorrectRet1 {σ : DFSState V VSet} {u : V}
    (h : C.invarVisitedThroughSeen σ) (hc : C.dfsRet1Conds σ)
    (hu : u ∈ C.P.vset.tSet σ.seen) :
    ¬ ∃ p, p.Nodup ∧ VWalkBet (C.P.digraphAbs C.G) u p C.t := by
  rintro ⟨p, hnd, hbet⟩
  have hinter := h u hu p ⟨hbet, hnd⟩
  have hstack : σ.stack = [] := hc
  simp [hstack] at hinter

/-- If the target is on top of the stack, the reversed stack is a walk from
the stack's bottom to the target (`DFS_correct_ret_2`).  Lean names the
bottom through `getLast?`, where Isabelle writes `last`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_correct_ret_2`)][abdulaziz2025graphtraversalafp]. -/
theorem dfsCorrectRet2 {σ : DFSState V VSet} {a : V}
    (h : C.invarStackWalk σ) (hc : C.dfsRet2Conds σ)
    (hlast : σ.stack.getLast? = some a) :
    VWalkBet (C.P.digraphAbs C.G) a σ.stack.reverse C.t := by
  obtain ⟨tl, hstack⟩ := hc
  refine ⟨h, by simp [hstack], ?_, ?_⟩
  · rw [List.head?_reverse]; exact hlast
  · rw [List.getLast?_reverse, hstack]; rfl

/-! ## Initialization and the final correctness theorems -/

theorem tSet_initialState_seen :
    C.P.vset.tSet C.initialState.seen = {C.s} := by
  change C.P.vset.tSet (C.P.vset.insert C.s C.P.vset.empty) = {C.s}
  rw [C.P.vset.set_insert C.P.vset.invar_empty, C.P.vset.set_empty,
    Set.union_empty]

theorem initialState_invarWellFormed : C.invarWellFormed C.initialState :=
  C.P.vset.invar_insert C.P.vset.invar_empty

theorem initialState_invarStackWalk : C.invarStackWalk C.initialState :=
  .single C.s_mem

theorem initialState_invarSeenStack : C.invarSeenStack C.initialState := by
  refine ⟨by simp [DFSData.initialState], ?_, ?_⟩
  · intro x hx
    rw [C.tSet_initialState_seen]
    simpa [DFSData.initialState] using hx
  · intro x hx
    rw [C.tSet_initialState_seen] at hx
    have : x = C.s := hx
    subst this
    exact C.s_mem

theorem initialState_invarSInStack : C.invarSInStack C.initialState := by
  intro _
  rfl

theorem initialState_invarVisitedThroughSeen :
    C.invarVisitedThroughSeen C.initialState := by
  intro v hv p hp
  rw [C.tSet_initialState_seen] at hv
  have : v = C.s := hv
  subst this
  exact inter_ne_empty_of_mem (mem_of_vwalkBet hp.1) (by simp [DFSData.initialState])

/-- The initial state satisfies all five invariants
(`initial_state_props`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`initial_state_props`)][abdulaziz2025graphtraversalafp]. -/
theorem initialState_props :
    C.invarWellFormed C.initialState ∧ C.invarStackWalk C.initialState ∧
      C.invarSeenStack C.initialState ∧
      C.invarVisitedThroughSeen C.initialState ∧
      C.invarSInStack C.initialState :=
  ⟨C.initialState_invarWellFormed, C.initialState_invarStackWalk,
    C.initialState_invarSeenStack, C.initialState_invarVisitedThroughSeen,
    C.initialState_invarSInStack⟩

/-- The run from the initial state terminates at a return branch. -/
theorem dfs_initialState_terminates :
    (C.dfsRet1Conds (C.dfs C.initialState) ∧
        (C.dfs C.initialState).ret = .notReachable) ∨
      (C.dfsRet2Conds (C.dfs C.initialState) ∧
        (C.dfs C.initialState).ret = .reachable) :=
  C.dfs_terminates C.initialState_invarWellFormed

/-- Correctness, failure half (`DFS_correct_1`).  If the search reports the
target as not reachable, there is no distinct walk from `s` to `t` in the
abstract graph.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_correct_1`)][abdulaziz2025graphtraversalafp]. -/
theorem dfs_correct_notReachable
    (hret : (C.dfs C.initialState).ret = .notReachable) :
    ¬ ∃ p, p.Nodup ∧ VWalkBet (C.P.digraphAbs C.G) C.s p C.t := by
  apply C.dfsCorrectRet1
  · exact C.invarVisitedThroughSeen_dfs
      C.initialState_invarWellFormed C.initialState_invarSeenStack
      C.initialState_invarVisitedThroughSeen
  · exact C.ret1_holds_dfs C.initialState_invarWellFormed hret
  · apply C.stateRel1_dfs C.initialState_invarWellFormed
    rw [C.tSet_initialState_seen]; rfl

/-- Correctness, success half (`DFS_correct_2`).  If the search reports the
target as reachable, the reversed final stack is a walk from `s` to `t` in
the abstract graph.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_correct_2`)][abdulaziz2025graphtraversalafp]. -/
theorem dfs_correct_reachable
    (hret : (C.dfs C.initialState).ret = .reachable) :
    VWalkBet (C.P.digraphAbs C.G) C.s (C.dfs C.initialState).stack.reverse
      C.t := by
  have hc := C.ret2_holds_dfs C.initialState_invarWellFormed hret
  have hne : (C.dfs C.initialState).stack ≠ [] := by
    obtain ⟨tl, hstack⟩ := hc
    rw [hstack]; simp
  exact C.dfsCorrectRet2
    (C.invarStackWalk_dfs C.initialState_invarWellFormed
      C.initialState_invarStackWalk) hc
    (C.invarSInStack_dfs C.initialState_invarWellFormed
      C.initialState_invarSInStack hne)

/-- The two correctness theorems together: the search reports success
exactly when a distinct walk from `s` to `t` exists.  The cited
formalization doesn't state this equivalence, and it says nothing about
walks with repeated vertices — getting from an arbitrary walk to a
distinct one takes cycle removal, which isn't in this module.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`, `DFS_correct_1`
and `DFS_correct_2`)][abdulaziz2025graphtraversalafp]; the equivalence itself is assembled here. -/
theorem dfs_reachable_iff_exists_distinct_walk :
    (C.dfs C.initialState).ret = .reachable ↔
      ∃ p, p.Nodup ∧ VWalkBet (C.P.digraphAbs C.G) C.s p C.t := by
  constructor
  · intro hret
    refine ⟨(C.dfs C.initialState).stack.reverse, ?_,
      C.dfs_correct_reachable hret⟩
    have hseen := C.invarSeenStack_dfs C.initialState_invarWellFormed
      C.initialState_invarSeenStack
    exact List.nodup_reverse.mpr hseen.1
  · intro hex
    cases hret : (C.dfs C.initialState).ret with
    | reachable => rfl
    | notReachable => exact absurd hex (C.dfs_correct_notReachable hret)
end DFSContext

end Cslib.Algorithms.Lean.RepresentedGraph
