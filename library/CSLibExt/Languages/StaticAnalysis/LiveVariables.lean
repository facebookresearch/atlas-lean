/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.OmegaRun
public import Mathlib.Order.FixedPoints
public import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Live-variables analysis

A program is represented by a control-flow graph whose nodes carry the information needed by
live-variables analysis: assignments record the variable written and the variables read, branch
conditions and outputs record the variables read, and declarations record the variables they
introduce. For every node `v`, `join G x v` is the union of `x w` over the successors `w` of `v`.
The node constraints remove written or declared variables and add read variables exactly as in the
classical backward analysis. Their least solution is `liveVariables G`.

## Main definitions

- `LiveVariables.NodeKind`: the information about a control-flow-graph node used by the analysis.
- `LiveVariables.CFG`: a control-flow graph with a kind for every node.
- `LiveVariables.constraint`: the right-hand side of a node's live-variables constraint.
- `LiveVariables.liveVariables`: the least solution of all the constraints.

## References

- A. Møller and M. I. Schwartzbach, *Static Program Analysis*, lecture notes, Aarhus University,
  September 2026, Section 5.4.
-/

@[expose] public section

namespace Cslib.StaticAnalysis.LiveVariables

universe u v

/-- **Kinds of control-flow-graph nodes for live-variables analysis.** An assignment records its
written variable and the set of variables read by its right-hand side. A branch condition or output
records the variables read by its expression. A declaration records the variables it introduces.
The exit and every other node read and write no variables. (Møller and Schwartzbach, *Static
Program Analysis*, Section 5.4.) -/
inductive NodeKind (V : Type v)
  | assign (written : V) (read : Set V)
  | branch (read : Set V)
  | output (read : Set V)
  | declare (declared : Set V)
  | exit
  | other

/-- **Control-flow graph for live-variables analysis.** The edges of `graph` are the possible
control-flow steps between statement nodes, and `kind v` records the information about node `v`
needed by live-variables analysis. The type `V` represents the variables of the program. (Møller
and Schwartzbach, *Static Program Analysis*, Section 5.4.) -/
structure CFG (N : Type u) (V : Type v) where
  /-- The edges of the control-flow graph. -/
  graph : LTS N Unit
  /-- The information about each node used by live-variables analysis. -/
  kind : N → NodeKind V

variable {N : Type u} {V : Type v} (G : CFG N V)

/-- **Join over the successors.** `JOIN(v)` is the union of the values `x w` over all successors
`w` of `v`; it is empty when `v` has no successor. This is a backward analysis, so it joins
successors rather than predecessors. (Møller and Schwartzbach, *Static Program Analysis*, Section
5.4.) -/
def join (x : N → Set V) (v : N) : Set V :=
  ⋃ (w : N) (_ : G.graph.Tr v () w), x w

@[simp] theorem mem_join {x : N → Set V} {v : N} {X : V} :
    X ∈ join G x v ↔ ∃ w, G.graph.Tr v () w ∧ X ∈ x w := by
  simp [join]

/-- **Constraint of live-variables analysis.** The right-hand side of the constraint for node `v`:

- `(JOIN(v) \ {X}) ∪ read` for an assignment to `X` whose right-hand side reads `read`;
- `JOIN(v) ∪ read` for a branch condition or output expression;
- `JOIN(v) \ declared` for a variable declaration;
- `∅` for an exit node; and
- `JOIN(v)` for every other node.

(Møller and Schwartzbach, *Static Program Analysis*, Section 5.4.) -/
def constraint (x : N → Set V) (v : N) : Set V :=
  match G.kind v with
  | .assign X read => (join G x v \ {X}) ∪ read
  | .branch read => join G x v ∪ read
  | .output read => join G x v ∪ read
  | .declare declared => join G x v \ declared
  | .exit => ∅
  | .other => join G x v

@[simp] theorem constraint_assign {x : N → Set V} {v : N} {X : V} {read : Set V}
    (hv : G.kind v = .assign X read) :
    constraint G x v = (join G x v \ {X}) ∪ read := by
  simp [constraint, hv]

@[simp] theorem constraint_branch {x : N → Set V} {v : N} {read : Set V}
    (hv : G.kind v = .branch read) : constraint G x v = join G x v ∪ read := by
  simp [constraint, hv]

@[simp] theorem constraint_output {x : N → Set V} {v : N} {read : Set V}
    (hv : G.kind v = .output read) : constraint G x v = join G x v ∪ read := by
  simp [constraint, hv]

@[simp] theorem constraint_declare {x : N → Set V} {v : N} {declared : Set V}
    (hv : G.kind v = .declare declared) : constraint G x v = join G x v \ declared := by
  simp [constraint, hv]

@[simp] theorem constraint_exit {x : N → Set V} {v : N} (hv : G.kind v = .exit) :
    constraint G x v = ∅ := by
  simp [constraint, hv]

@[simp] theorem constraint_other {x : N → Set V} {v : N} (hv : G.kind v = .other) :
    constraint G x v = join G x v := by
  simp [constraint, hv]

theorem join_mono {x y : N → Set V} (h : x ≤ y) (v : N) : join G x v ⊆ join G y v :=
  Set.iUnion₂_mono fun w _ => h w

theorem constraint_mono {x y : N → Set V} (h : x ≤ y) (v : N) :
    constraint G x v ⊆ constraint G y v := by
  cases hv : G.kind v with
  | assign X read =>
      rw [constraint_assign G hv, constraint_assign G hv]
      exact Set.union_subset_union (Set.sdiff_subset_sdiff_left (join_mono G h v))
        (fun _ hread => hread)
  | branch read =>
      rw [constraint_branch G hv, constraint_branch G hv]
      exact Set.union_subset_union (join_mono G h v) (fun _ hread => hread)
  | output read =>
      rw [constraint_output G hv, constraint_output G hv]
      exact Set.union_subset_union (join_mono G h v) (fun _ hread => hread)
  | declare declared =>
      rw [constraint_declare G hv, constraint_declare G hv]
      exact Set.sdiff_subset_sdiff_left (join_mono G h v)
  | exit =>
      rw [constraint_exit G hv, constraint_exit G hv]
  | other =>
      rw [constraint_other G hv, constraint_other G hv]
      exact join_mono G h v

/-- **Constraint map of live-variables analysis.** The monotone map sending an assignment `x` of
a set of live variables to every node to the right-hand sides of all the node constraints. Its
fixed points are the solutions of the constraints. (Møller and Schwartzbach, *Static Program
Analysis*, Section 5.4.) -/
def constraintMap : (N → Set V) →o (N → Set V) where
  toFun x v := constraint G x v
  monotone' _ _ h v := constraint_mono G h v

/-- **Live-variables analysis.** For a control-flow graph `G`, the result of live-variables analysis
is the least solution of its backward constraints. Its value at a node is the set assigned by that
least solution immediately before the node, with sets ordered by inclusion. (Møller and
Schwartzbach, *Static Program Analysis*, Section 5.4.) -/
def liveVariables : N → Set V :=
  OrderHom.lfp (constraintMap G)

/-- **The result of live-variables analysis is the least solution.** The result satisfies every
node constraint and lies below every other solution. (Møller and Schwartzbach, *Static Program
Analysis*, Section 5.4.) -/
theorem isLeast_liveVariables :
    IsLeast {x : N → Set V | ∀ v, x v = constraint G x v} (liveVariables G) := by
  refine ⟨fun v => (congrFun (OrderHom.map_lfp (constraintMap G)) v).symm, fun x hx => ?_⟩
  exact OrderHom.lfp_le_fixed _ (funext fun v => (hx v).symm)

theorem liveVariables_eq (v : N) :
    liveVariables G v = constraint G (liveVariables G) v :=
  (isLeast_liveVariables G).1 v

/-- **Live variables before an assignment.** The variables live before an assignment to `X` are
the variables live before its successors except `X`, together with the variables read by its
right-hand side. -/
theorem liveVariables_assign {v : N} {X : V} {read : Set V}
    (hv : G.kind v = .assign X read) :
    liveVariables G v = (join G (liveVariables G) v \ {X}) ∪ read := by
  rw [liveVariables_eq, constraint_assign G hv]

/-- **Live variables before a branch condition.** They are the variables live before its successors
together with the variables read by its condition. -/
theorem liveVariables_branch {v : N} {read : Set V} (hv : G.kind v = .branch read) :
    liveVariables G v = join G (liveVariables G) v ∪ read := by
  rw [liveVariables_eq, constraint_branch G hv]

/-- **Live variables before an output.** They are the variables live before its successors together
with the variables read by its expression. -/
theorem liveVariables_output {v : N} {read : Set V} (hv : G.kind v = .output read) :
    liveVariables G v = join G (liveVariables G) v ∪ read := by
  rw [liveVariables_eq, constraint_output G hv]

/-- **Live variables before a declaration.** The declared variables are removed from the variables
live before its successors. -/
theorem liveVariables_declare {v : N} {declared : Set V}
    (hv : G.kind v = .declare declared) :
    liveVariables G v = join G (liveVariables G) v \ declared := by
  rw [liveVariables_eq, constraint_declare G hv]

/-- **No variable is live before exit.** -/
theorem liveVariables_exit {v : N} (hv : G.kind v = .exit) : liveVariables G v = ∅ := by
  rw [liveVariables_eq, constraint_exit G hv]

/-- **Live variables before any other node.** They are exactly the variables live before its
successors. -/
theorem liveVariables_other {v : N} (hv : G.kind v = .other) :
    liveVariables G v = join G (liveVariables G) v := by
  rw [liveVariables_eq, constraint_other G hv]

end Cslib.StaticAnalysis.LiveVariables
