/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Combinatorics.Quiver.Path.Weight

/-!
# Supergraphs and valid paths

`Supergraph.Edge` assembles the flow graphs of the procedures into a quiver. A path keeps
its edges, not just its end points or the word they spell. Only transfers to a callee and
back contribute letters. An index records the caller and a call in that procedure, not
just the callee: several calls can lead to the very same entry.

`Supergraph.Matched` and `Supergraph.Valid` are inductive word predicates, one constructor
per production. This lets the productions range over arbitrary call indices without a
finiteness assumption on the set of rules.

## References

- [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis via Graph
  Reachability*, POPL 1995 (§2, Definitions 2.1–2.3)][reps1995precise].
-/

@[expose] public section

namespace Cslib.StaticAnalysis

universe u v w

/-- **Nodes of one procedure.** Besides its unique start and exit, the flow graph has
ordinary nodes indexed by `S` and two distinct nodes for each call in `C`: the call itself
and its return site.

Source: [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis via
Graph Reachability*, POPL 1995 (§2, Definition 2.1)][reps1995precise]. -/
inductive FlowNode (S : Type v) (C : Type w) where
  | start
  | exit
  | ordinary (s : S)
  | call (i : C)
  | returnSite (i : C)

/-- **Supergraph data.** Each procedure has its own ordinary nodes, calls and ordinary
intraprocedural edges. One procedure is designated as main. Each call specifies a callee;
`Supergraph.Edge` adds the three edges determined by that call.

Source: [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis via
Graph Reachability*, POPL 1995 (§2, Definition 2.1)][reps1995precise]. -/
structure Supergraph (P : Type u) where
  /-- The main procedure. -/
  main : P
  /-- Ordinary node identifiers local to a procedure. -/
  Stmt : P → Type v
  /-- Call identifiers local to a procedure. -/
  Call : P → Type w
  /-- The procedure invoked at a call. -/
  callee : (p : P) → Call p → P
  /-- Ordinary control flow within each procedure. -/
  flow : (p : P) → FlowNode (Stmt p) (Call p) → FlowNode (Stmt p) (Call p) → Prop

namespace Supergraph

variable {P : Type u} (G : Supergraph.{u, v, w} P)

/-- A supergraph node belongs to one procedure and names a node in its flow graph.

Source: [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis via
Graph Reachability*, POPL 1995 (§2, Definition 2.1)][reps1995precise]. -/
structure Node where
  /-- The enclosing procedure. -/
  proc : P
  /-- The node in that procedure. -/
  point : FlowNode (G.Stmt proc) (G.Call proc)

/-- **Supergraph edges.** Ordinary flow and the direct edge from a call to its return site
stay in the caller. The other two edges enter the callee at its start and lead from its exit
to that call's return site. These edge kinds remain distinct even for recursive calls.

Source: [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis via
Graph Reachability*, POPL 1995 (§2, Definition 2.1)][reps1995precise]. -/
inductive Edge : G.Node → G.Node → Type (max u v w) where
  | ordinary {p : P} {a b} (h : G.flow p a b) : Edge ⟨p, a⟩ ⟨p, b⟩
  | bypass (p : P) (i : G.Call p) : Edge ⟨p, .call i⟩ ⟨p, .returnSite i⟩
  | enter (p : P) (i : G.Call p) : Edge ⟨p, .call i⟩ ⟨G.callee p i, .start⟩
  | leave (p : P) (i : G.Call p) : Edge ⟨G.callee p i, .exit⟩ ⟨p, .returnSite i⟩

/-- `Quiver.Path m n` records a composable sequence of supergraph edges, possibly empty.

Source: [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis via
Graph Reachability*, POPL 1995 (§2, Definition 2.2)][reps1995precise]. -/
instance instQuiver : Quiver G.Node := ⟨G.Edge⟩

/-- A call node's global index pairs its procedure with its local call identifier.

Source: [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis via
Graph Reachability*, POPL 1995 (§2, Definition 2.3)][reps1995precise]. -/
abbrev CallIndex := Σ p, G.Call p

variable {G} {m n : G.Node}

/-- Entering a call contributes its opening parenthesis (`inl`), and returning contributes
its closing parenthesis (`inr`). An ordinary step or a bypass contributes the empty word.

Source: [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis via
Graph Reachability*, POPL 1995 (§2, Definition 2.3)][reps1995precise]. -/
def Edge.label : G.Edge m n → FreeMonoid (G.CallIndex ⊕ G.CallIndex)
  | .ordinary _ | .bypass .. => 1
  | .enter p i => FreeMonoid.of (.inl ⟨p, i⟩)
  | .leave p i => FreeMonoid.of (.inr ⟨p, i⟩)

/-- The word read along a path, in traversal order, omitting unlabelled edges.

Source: [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis via
Graph Reachability*, POPL 1995 (§2, Definition 2.3)][reps1995precise]. -/
def labels (q : Quiver.Path m n) : List (G.CallIndex ⊕ G.CallIndex) :=
  (q.weight Edge.label).toList

variable {ι : Type*}

/-- **Matched words.** Either the word is empty, or a pair of parentheses of the same
index surrounds one matched word and is followed by another.

Source: [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis via
Graph Reachability*, POPL 1995 (§2, Definition 2.3)][reps1995precise]. -/
inductive Matched : List (ι ⊕ ι) → Prop where
  | nil : Matched []
  | pair (i : ι) {u v} (inner : Matched u) (rest : Matched v) :
      Matched (.inl i :: (u ++ .inr i :: v))

/-- **Valid words.** Start with a matched word. After any valid prefix one may append an
opening parenthesis and a matched word, leaving the new call outstanding.

Source: [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis via
Graph Reachability*, POPL 1995 (§2, Definition 2.3)][reps1995precise]. -/
inductive Valid : List (ι ⊕ ι) → Prop where
  | matched {w} (h : Matched w) : Valid w
  | pending (i : ι) {u v} (prior : Valid u) (rest : Matched v) : Valid (u ++ .inl i :: v)

/-- A path is same-level valid when its endpoints belong to the same procedure and the
labels form a matched word.

Source: [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis via
Graph Reachability*, POPL 1995 (§2, Definition 2.3)][reps1995precise]. -/
def IsSameLevelValid (q : Quiver.Path m n) : Prop := m.proc = n.proc ∧ Matched (labels q)

/-- A path is valid precisely when its labels form a valid word, with no restriction on
the procedures of the endpoints.

Source: [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis via
Graph Reachability*, POPL 1995 (§2, Definition 2.3)][reps1995precise]. -/
def IsValid (q : Quiver.Path m n) : Prop := Valid (labels q)

/-- **IVP(m, n).** All valid paths from `m` to `n` in the supergraph.

Source: [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis via
Graph Reachability*, POPL 1995 (§2, Definition 2.3)][reps1995precise]. -/
def ivp (m n : G.Node) : Set (Quiver.Path m n) := {q | IsValid q}

/-- The call stack has its top at the head of the list. An opening pushes its index; a
closing can pop only that very index from the top. This transition system formalizes the
stack interpretation of the labels.

Source: [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis via
Graph Reachability*, POPL 1995 (§2, discussion after Definition 2.3)][reps1995precise]. -/
def callStack (ι : Type*) : LTS (List ι) (ι ⊕ ι) where
  Tr s a t := a.elim (fun i => t = i :: s) (fun i => s = i :: t)

private theorem matched_run {w : List (ι ⊕ ι)} (h : Matched w) (s : List ι) :
    (callStack ι).MTr s w s := by
  induction h generalizing s with
  | nil => exact .refl
  | pair i _ _ inner rest =>
    exact .stepL (s2 := i :: s) rfl ((inner (i :: s)).comp _ (.stepL rfl (rest s)))

private theorem valid_run {w : List (ι ⊕ ι)} (h : Valid w) : ∃ s, (callStack ι).MTr [] w s := by
  induction h with
  | matched h => exact ⟨[], matched_run h []⟩
  | pending i _ rest ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨i :: s, hs.comp _ (.stepL rfl (matched_run rest (i :: s)))⟩

/-- **Stack discipline from main.** On a valid path from the start of main, the labels
can be read from the empty stack, so every return matches the most recent outstanding
call. The final stack need not be empty. The run is derived here from the two grammars.

Source: [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis via
Graph Reachability*, POPL 1995 (§2, Definition 2.3 and following discussion)][reps1995precise]. -/
theorem stack_of_mem_ivp {q : Quiver.Path (⟨G.main, .start⟩ : G.Node) n}
    (h : q ∈ ivp _ _) : ∃ s, (callStack G.CallIndex).MTr [] (labels q) s :=
  valid_run h

end Supergraph

end Cslib.StaticAnalysis
