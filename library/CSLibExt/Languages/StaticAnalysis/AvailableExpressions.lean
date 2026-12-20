/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.OmegaRun
public import MathlibExt.Logic.StrictEncompassment
public import Mathlib.ModelTheory.Syntax
public import Mathlib.Order.FixedPoints

/-!
# Available expressions analysis

A program is a control-flow graph whose nodes are statements, with an entry node that has no
predecessors and performs no computation. A nontrivial expression is available at a program point
if, on every path from the entry to that point, it is computed and none of its variables is
assigned afterwards on that path. Available expressions analysis approximates, for every node, the
set of expressions available at the point after it, as the least solution of constraints in the
lattice of sets of nontrivial expressions ordered by reverse inclusion.

## Main definitions

* `Cslib.StaticAnalysis.AvailableExpressions.IsNontrivial`: nontrivial expressions.
* `Cslib.StaticAnalysis.AvailableExpressions.exps`: the nontrivial subexpressions of an
  expression.
* `Cslib.StaticAnalysis.AvailableExpressions.Stmt`: the statements of the nodes.
* `Cslib.StaticAnalysis.AvailableExpressions.CFG`: control-flow graphs.
* `Cslib.StaticAnalysis.AvailableExpressions.CFG.Exps`: the nontrivial expressions of a program.
* `Cslib.StaticAnalysis.AvailableExpressions.CFG.Lattice`: the lattice of the analysis.
* `Cslib.StaticAnalysis.AvailableExpressions.removeContaining`: the function $S \mapsto S
  \downarrow X$.
* `Cslib.StaticAnalysis.AvailableExpressions.join`: the intersection over the predecessors.
* `Cslib.StaticAnalysis.AvailableExpressions.constraint`: the right-hand sides of the
  constraints.
* `Cslib.StaticAnalysis.AvailableExpressions.availableExpressions`: the result of the analysis.
* `Cslib.StaticAnalysis.AvailableExpressions.Available`: available expressions.

## Implementation notes

The expressions are the terms `FirstOrder.Language.Term L V` of a first-order language `L` over the
variables `V`. An expression is nontrivial when it is built with an operator of positive arity, it
contains the variable $X$ when $X$ is in its `varFinset`, and its subexpressions, itself included,
are given by main's subterm relation `MathlibExt.Logic.StrictEncompassmentWanted.IsSubterm`. The
lattice $(\mathcal{P}(\mathrm{Exps}), \supseteq)$ is the order dual of the powerset lattice of
$\mathrm{Exps}$, and the result is `OrderHom.lfp` of the constraint map on it.

## References

* [A. Møller and M. I. Schwartzbach, *Static Program Analysis* (Section 5.5 (the
  reverse-inclusion lattice, $\mathrm{JOIN}$ by intersection over predecessors, the functions
  $\downarrow X$ and $\mathrm{exps}$, and the constraints for entry, assignment, condition and
  output nodes) and Section 5.8 (forward and must analyses))][moller2026spa] (not read;
  unverified).
-/

@[expose] public section

namespace Cslib.StaticAnalysis.AvailableExpressions

open FirstOrder FirstOrder.Language

universe u v w z

variable {L : Language.{w, z}} {V : Type v}

/-- **Nontrivial expressions.** An expression, a term over the variables built with operator
symbols, is nontrivial when it is built with an operator: it is an operator symbol of positive
arity applied to expressions.

Source: [A. Møller and M. I. Schwartzbach, *Static Program Analysis*
(Section 5.5)][moller2026spa] (not read; unverified). -/
def IsNontrivial : L.Term V → Prop
  | .var _ => False
  | @Term.func _ _ l _ _ => 0 < l

/-- **Nontrivial subexpressions.** For an expression $E$, $\mathrm{exps}(E)$ is the set of
nontrivial subexpressions of $E$, including $E$ itself when it is nontrivial.

Source: [A. Møller and M. I. Schwartzbach, *Static Program Analysis*
(Section 5.5)][moller2026spa] (not read; unverified). -/
def exps (E : L.Term V) : Set (L.Term V) :=
  {e | MathlibExt.Logic.StrictEncompassmentWanted.IsSubterm e E ∧ IsNontrivial e}

/-- **Statements of a control-flow graph.** A node of a control-flow graph for available
expressions analysis is an assignment $X = E$ of an expression $E$ to a variable $X$, a branch
condition $E$, an output statement $E$, or another statement, which computes no expression.

Source: [A. Møller and M. I. Schwartzbach, *Static Program Analysis*
(Section 5.5)][moller2026spa] (not read; unverified). -/
inductive Stmt (L : Language.{w, z}) (V : Type v) where
  /-- An assignment $X = E$. -/
  | assign (X : V) (E : L.Term V)
  /-- A branch condition $E$. -/
  | cond (E : L.Term V)
  /-- An output statement $E$. -/
  | output (E : L.Term V)
  /-- Another statement, which computes no expression. -/
  | other

namespace Stmt

/-- **Nontrivial expressions of a statement.** The set $\mathrm{exps}(E)$ for an assignment
$X = E$, a branch condition $E$ or an output statement $E$, and the empty set for another
statement.

Source: [A. Møller and M. I. Schwartzbach, *Static Program Analysis*
(Section 5.5)][moller2026spa] (not read; unverified). -/
def exps : Stmt L V → Set (L.Term V)
  | .assign _ E => AvailableExpressions.exps E
  | .cond E => AvailableExpressions.exps E
  | .output E => AvailableExpressions.exps E
  | .other => ∅

/-- **Assigned variable of a statement.** The variable $X$ of an assignment $X = E$, and none for
the other statements.

Source: [A. Møller and M. I. Schwartzbach, *Static Program Analysis*
(Section 5.5)][moller2026spa] (not read; unverified). -/
def assigned : Stmt L V → Option V
  | .assign X _ => some X
  | _ => none

end Stmt

/-- **Control-flow graph for available expressions analysis.** A control-flow graph whose nodes
$N$ are statements: its edges form a transition system with unit labels, each node has a
statement, and its entry node has no predecessors and performs no computation.

Source: [A. Møller and M. I. Schwartzbach, *Static Program Analysis*
(Section 5.5)][moller2026spa] (not read; unverified). -/
structure CFG (N : Type u) (L : Language.{w, z}) (V : Type v) where
  /-- The edges of the control-flow graph. -/
  graph : LTS N Unit
  /-- The entry node. -/
  entry : N
  /-- The statement of each node. -/
  stmt : N → Stmt L V
  /-- The entry node has no predecessors. -/
  entry_no_pred : ∀ p, ¬ graph.Tr p () entry
  /-- The entry node performs no computation. -/
  entry_stmt : stmt entry = .other

variable {N : Type u} (G : CFG N L V)

namespace CFG

/-- **Nontrivial expressions of a program.** $\mathrm{Exps}$ is the set of nontrivial expressions
occurring in the program: the union of the sets $\mathrm{exps}(E)$ over the expressions $E$ of its
statements. The page takes $\mathrm{Exps}$ finite; the definition makes sense for every
control-flow graph.

Source: [A. Møller and M. I. Schwartzbach, *Static Program Analysis*
(Section 5.5)][moller2026spa] (not read; unverified). -/
def Exps : Set (L.Term V) :=
  ⋃ v, (G.stmt v).exps

/-- **Nontrivial expressions of a program as a type.** The elements of $\mathrm{Exps}$, as a type.

Source: [A. Møller and M. I. Schwartzbach, *Static Program Analysis*
(Section 5.5)][moller2026spa] (not read; unverified). -/
abbrev Expression :=
  {e : L.Term V // e ∈ G.Exps}

/-- **Lattice of available expressions analysis.** The lattice
$(\mathcal{P}(\mathrm{Exps}), \supseteq)$ of the subsets of $\mathrm{Exps}$, ordered by reverse
inclusion.

Source: [A. Møller and M. I. Schwartzbach, *Static Program Analysis*
(Section 5.5)][moller2026spa] (not read; unverified). -/
abbrev Lattice :=
  (Set G.Expression)ᵒᵈ

end CFG

/-- **Removing the expressions that contain a variable.** For a set $S$ of nontrivial expressions
of the program and a variable $X$, $S \downarrow X$ is $S$ without the expressions that contain
$X$.

Source: [A. Møller and M. I. Schwartzbach, *Static Program Analysis*
(Section 5.5)][moller2026spa] (not read; unverified). -/
def removeContaining [DecidableEq V] (S : Set G.Expression) (X : V) : Set G.Expression :=
  {e | e ∈ S ∧ X ∉ (e : L.Term V).varFinset}

/-- **Join over the predecessors.** For a family $x$ of sets of nontrivial expressions of the
program indexed by the nodes, $\mathrm{JOIN}(v) = \bigcap_{w \in \mathrm{pred}(v)} x(w)$ is the
intersection of the sets $x(w)$ over the predecessors $w$ of the node $v$.

Source: [A. Møller and M. I. Schwartzbach, *Static Program Analysis*
(Section 5.5)][moller2026spa] (not read; unverified). -/
def join (x : N → Set G.Expression) (v : N) : Set G.Expression :=
  ⋂ (w : N) (_ : G.graph.Tr w () v), x w

/-- **Constraints of available expressions analysis.** For a family $x$ of sets of nontrivial
expressions of the program indexed by the nodes, the right-hand side of the constraint for the
node $v$: the empty set at the entry; $(\mathrm{JOIN}(v) \cup \mathrm{exps}(E)) \downarrow X$
for an assignment $X = E$; $\mathrm{JOIN}(v) \cup \mathrm{exps}(E)$ for a branch condition $E$
and for an output statement $E$; and $\mathrm{JOIN}(v)$ for every other node.

Source: [A. Møller and M. I. Schwartzbach, *Static Program Analysis*
(Section 5.5)][moller2026spa] (not read; unverified). -/
noncomputable def constraint [DecidableEq V] (x : N → Set G.Expression) (v : N) :
    Set G.Expression := by
  classical
  exact if v = G.entry then ∅ else
    match G.stmt v with
    | .assign X E => removeContaining G (join G x v ∪ Subtype.val ⁻¹' exps E) X
    | .cond E => join G x v ∪ Subtype.val ⁻¹' exps E
    | .output E => join G x v ∪ Subtype.val ⁻¹' exps E
    | .other => join G x v

theorem constraint_mono [DecidableEq V] {x y : N → Set G.Expression} (h : ∀ w, x w ⊆ y w)
    (v : N) : constraint G x v ⊆ constraint G y v := by
  classical
  unfold constraint
  split_ifs with hv
  · exact le_rfl
  · have hj : join G x v ⊆ join G y v := Set.iInter₂_mono fun w _ => h w
    cases G.stmt v with
    | assign X E => exact fun e he => ⟨Set.union_subset_union_left _ hj he.1, he.2⟩
    | cond E => exact Set.union_subset_union_left _ hj
    | output E => exact Set.union_subset_union_left _ hj
    | other => exact hj

/-- **Constraint map of available expressions analysis.** The monotone map on the families of
elements of the lattice $(\mathcal{P}(\mathrm{Exps}), \supseteq)$ indexed by the nodes, sending a
family to the family of the right-hand sides of the constraints of all the nodes.

Source: [A. Møller and M. I. Schwartzbach, *Static Program Analysis*
(Section 5.5)][moller2026spa] (not read; unverified). -/
noncomputable def constraintMap [DecidableEq V] : (N → G.Lattice) →o (N → G.Lattice) where
  toFun x v := OrderDual.toDual (constraint G (fun w => OrderDual.ofDual (x w)) v)
  monotone' _ _ h v := constraint_mono G (fun w => h w) v

/-- **Available expressions analysis.** The result of available expressions analysis on a
control-flow graph: the least solution of the constraints in the lattice
$(\mathcal{P}(\mathrm{Exps}), \supseteq)$, that is, the largest family of sets of nontrivial
expressions of the program satisfying them.

Source: [A. Møller and M. I. Schwartzbach, *Static Program Analysis*
(Section 5.5)][moller2026spa] (not read; unverified). -/
noncomputable def availableExpressions [DecidableEq V] (v : N) : Set G.Expression :=
  OrderDual.ofDual (OrderHom.lfp (constraintMap G) v)

/-- **Available expressions.** An expression $e$ is available at the point after the node $v$ if,
on every path from the entry to $v$, it is computed at some node of the path and none of its
variables is assigned afterwards on that path, the assignment of the node that computes it
included. The page defines availability for nontrivial expressions; the definition makes sense
for every expression.

Source: [A. Møller and M. I. Schwartzbach, *Static Program Analysis*
(Section 5.5)][moller2026spa] (not read; unverified). -/
def Available [DecidableEq V] (e : L.Term V) (v : N) : Prop :=
  ∀ (ss : ℕ → N) (k : ℕ), ss 0 = G.entry → ss k = v → G.graph.FiniteRun ss k →
    ∃ i ≤ k, e ∈ (G.stmt (ss i)).exps ∧
      ∀ j, i ≤ j → j ≤ k → ∀ X, (G.stmt (ss j)).assigned = some X → X ∉ e.varFinset

end Cslib.StaticAnalysis.AvailableExpressions
