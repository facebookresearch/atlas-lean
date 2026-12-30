/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Monadic second-order logic over labelled graphs
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
# Monadic second-order logic over labelled graphs

A graph over a node alphabet $\Sigma$ and an edge alphabet $\Gamma$ (`LabelledGraph`) has nodes,
each labelled by a symbol of $\Sigma$, and directed edges, each labelled by a symbol of $\Gamma$.
The monadic second-order logic $\mathrm{MSO}(\Sigma, \Gamma)$ (`Formula`) has node variables and
node-set variables; its atomic formulas say that a node has a given label, that there is an edge
with a given label from one node to another, that two nodes are equal, and that a node belongs to a
set; formulas are closed under the propositional connectives and under quantification over nodes
and over sets of nodes. `Formula.Realize` is satisfaction in a graph under a valuation of the
variables in scope. Graphs are compared up to isomorphism (`LabelledGraph.Iso`).

This is the logic in which Engelfriet and Hoogeboom specify MSO-definable graph and string
transductions (`CSLibExt.Computability.Automata.Transducers.MSOTransduction`). The syntax and its
satisfaction relation follow `Cslib.Logic.MonadicOrder.Formula` and `Formula.realize` (module
`CSLibExt.Logics.MonadicOrder`): the same de Bruijn scopes and constructors and the same derived
negation and existential quantifiers (`neg`, `ex`, `exSet`; conjunction and disjunction are added
here), with edge and node-label atoms in place of the order and unary predicates, and with no
weak/full mode for set quantifiers. Those formulas, used for words in
`Cslib.Logic.MSOOverWordsWanted`, are interpreted in nonempty linear orders with unary predicates
and have no binary edge relations, so they cannot express the labelled edges of a graph. Two
graph structures in the library are near-matches that cannot replace `LabelledGraph`: the
edge-type multigraphs `MetaMathlibExt.LabeledDigraph` (source, target and label maps on a type of
edges, with parallel edges and no node labels) and CSLib's labelled transition systems `Cslib.LTS`
(a transition relation of the shape of `LabelledGraph.edge`, with no node labels and no notion of
isomorphism of labelled graphs).

## Main definitions

* `LabelledGraph V A B`: graphs with node set `V`, node labels in `A` and edge labels in `B`.
* `LabelledGraph.Iso g h`: `g` and `h` are isomorphic.
* `Formula A B n m`: formulas of $\mathrm{MSO}(A, B)$ with `n` node variables and `m` node-set
  variables in scope.
* `Formula.Realize g φ ν μ`: the formula `φ` holds in `g` when its node variables take the values
  `ν` and its node-set variables the values `μ`.

## Conventions

The node set of a graph is a type parameter, as for Mathlib's `SimpleGraph`. The source's graphs
have finitely many nodes, and on a finite node type `Formula.Realize` is the source's satisfaction
relation. Variables are de Bruijn indices: in `Formula A B n m` the node
variables are `Fin n` and the node-set variables `Fin m`; a quantifier binds the index `0` of its
kind and shifts the others up by one. Falsity, implication and the two universal quantifiers are
primitive, and negation, conjunction, disjunction and the two existential quantifiers are derived
from them (`Formula.neg`, `Formula.and`, `Formula.or`, `Formula.ex`, `Formula.exSet`). Alphabets
are arbitrary types; in the source they are finite. An unlabelled graph, in the source's notation
a graph over $*$, is one whose labels are in `Unit`.

## References

* J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite state
  transducers*, Leiden University technical report 98-13 (1998), arXiv:cs/9906007, Section 1
  (graphs and their monadic second-order logic).
-/

public section

namespace Cslib.Logic.GraphMSO

/-- **Graph with labelled nodes and edges.** For a node alphabet $\Sigma$ and an edge alphabet
$\Gamma$, a graph over $\Sigma$ and $\Gamma$ with node set $V$ is a pair $(E, \ell)$ of a set
$E \subseteq V \times \Gamma \times V$ of edges, where $(u, \gamma, v)$ is an edge from $u$ to $v$
with label $\gamma$, and a node labelling $\ell : V \to \Sigma$; with its node set it is the
source's triple $(V, E, \ell)$. A graph over $\Sigma$ and $*$ (unlabelled edges) or over $*$ and
$\Gamma$ (unlabelled nodes) is one whose edge or node labels are in `Unit`.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 1
(graphs), which defines them for finite alphabets and a finite set of nodes; here the alphabets and
the node set $V$ are any types. -/
structure LabelledGraph (V A B : Type*) where
  /-- The edges: `edge u b v` when there is an edge from `u` to `v` with label `b`. -/
  edge : V → B → V → Prop
  /-- The node labelling. -/
  label : V → A

namespace LabelledGraph

variable {V W X A B : Type*}

/-- **Isomorphism of labelled graphs.** A graph $g$ with node set $V$ and a graph $h$ with node set
$W$, over the same alphabets, are isomorphic if some bijection $e : V \to W$ preserves node labels
and labelled edges: $\ell_h(e(v)) = \ell_g(v)$ for every node $v$, and $(e(u), \gamma, e(v))$ is an
edge of $h$ exactly when $(u, \gamma, v)$ is an edge of $g$.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 1
(graphs); the source compares graphs without naming isomorphism, which is made explicit here. -/
def Iso (g : LabelledGraph V A B) (h : LabelledGraph W A B) : Prop :=
  ∃ e : V ≃ W, (∀ v, h.label (e v) = g.label v) ∧ ∀ u b v, h.edge (e u) b (e v) ↔ g.edge u b v

/-- Two labelled graphs `g` and `h` are isomorphic exactly when some bijection `e` from the nodes
of `g` to the nodes of `h` has `h.label (e v) = g.label v` for every node `v`, and has
`h.edge (e u) b (e v)` exactly when `g.edge u b v`, for all nodes `u`, `v` and labels `b`. -/
theorem iso_iff (g : LabelledGraph V A B) (h : LabelledGraph W A B) :
    g.Iso h ↔ ∃ e : V ≃ W, (∀ v, h.label (e v) = g.label v) ∧
      ∀ u b v, h.edge (e u) b (e v) ↔ g.edge u b v := by
  rw [Iso]

/-- Every labelled graph is isomorphic to itself, by the identity bijection. -/
theorem Iso.refl (g : LabelledGraph V A B) : g.Iso g :=
  ⟨Equiv.refl V, fun _ => rfl, fun _ _ _ => Iff.rfl⟩

/-- Isomorphism of labelled graphs is symmetric: if `g` is isomorphic to `h`, then `h` is
isomorphic to `g`. -/
theorem Iso.symm {g : LabelledGraph V A B} {h : LabelledGraph W A B} (hgh : g.Iso h) :
    h.Iso g := by
  obtain ⟨e, hl, he⟩ := hgh
  refine ⟨e.symm, fun v => ?_, fun u b v => ?_⟩
  · simpa using (hl (e.symm v)).symm
  · simpa using (he (e.symm u) b (e.symm v)).symm

/-- Isomorphism of labelled graphs is transitive: if `g` is isomorphic to `h` and `h` is
isomorphic to `k`, then `g` is isomorphic to `k`. -/
theorem Iso.trans {g : LabelledGraph V A B} {h : LabelledGraph W A B} {k : LabelledGraph X A B}
    (hgh : g.Iso h) (hhk : h.Iso k) : g.Iso k := by
  obtain ⟨e, hl, he⟩ := hgh
  obtain ⟨f, fl, fe⟩ := hhk
  exact ⟨e.trans f, fun v => (fl (e v)).trans (hl v),
    fun u b v => (fe (e u) b (e v)).trans (he u b v)⟩

end LabelledGraph

/-- **Formula of monadic second-order logic over labelled graphs.** For a node alphabet $\Sigma$
and an edge alphabet $\Gamma$, the formulas of $\mathrm{MSO}(\Sigma, \Gamma)$ with `n` node
variables and `m` node-set variables in scope. The atomic formulas are $\mathrm{lab}_\sigma(x)$
(the node $x$ has label $\sigma \in \Sigma$), $\mathrm{edge}_\gamma(x, y)$ (there is an edge from
$x$ to $y$ with label $\gamma \in \Gamma$), $x = y$ for node variables $x, y$, and $x \in X$ for a
node variable $x$ and a node-set variable $X$. Formulas are built from them and falsity by
implication and by universal quantification over nodes (`all`) and over sets of nodes (`allSet`),
each of which binds the index `0` of its kind; the other connectives and quantifiers of the source
are derived (`Formula.neg`, `Formula.and`, `Formula.or`, `Formula.ex`, `Formula.exSet`).

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 1
(logic for graphs), which defines it for finite alphabets; here the alphabets are arbitrary
types. -/
inductive Formula (A B : Type*) : ℕ → ℕ → Type _ where
  /-- Falsity. -/
  | bot {n m : ℕ} : Formula A B n m
  /-- Equality of two nodes. -/
  | eq {n m : ℕ} (x y : Fin n) : Formula A B n m
  /-- The node `x` has label `a`. -/
  | lab {n m : ℕ} (a : A) (x : Fin n) : Formula A B n m
  /-- There is an edge from `x` to `y` with label `b`. -/
  | edge {n m : ℕ} (b : B) (x y : Fin n) : Formula A B n m
  /-- The node `x` belongs to the set `X`. -/
  | mem {n m : ℕ} (x : Fin n) (X : Fin m) : Formula A B n m
  /-- Implication. -/
  | imp {n m : ℕ} (φ ψ : Formula A B n m) : Formula A B n m
  /-- Universal quantification over the nodes, binding the node variable `0`. -/
  | all {n m : ℕ} (φ : Formula A B (n + 1) m) : Formula A B n m
  /-- Universal quantification over the sets of nodes, binding the node-set variable `0`. -/
  | allSet {n m : ℕ} (φ : Formula A B n (m + 1)) : Formula A B n m

namespace Formula

variable {V A B : Type*} {n m : ℕ}

/-- **Negation of an MSO formula.** The negation $\neg\varphi$, written as $\varphi \to \bot$.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 1
(logic for graphs: the propositional connectives). -/
def neg (φ : Formula A B n m) : Formula A B n m :=
  .imp φ .bot

/-- **Conjunction of MSO formulas.** The conjunction $\varphi \wedge \psi$, written as
$\neg(\varphi \to \neg\psi)$.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 1
(logic for graphs: the propositional connectives). -/
def and (φ ψ : Formula A B n m) : Formula A B n m :=
  (φ.imp ψ.neg).neg

/-- **Disjunction of MSO formulas.** The disjunction $\varphi \vee \psi$, written as
$\neg\varphi \to \psi$.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 1
(logic for graphs: the propositional connectives). -/
def or (φ ψ : Formula A B n m) : Formula A B n m :=
  φ.neg.imp ψ

/-- **Existential quantification over nodes.** The formula $(\exists x)\varphi$, binding the node
variable `0` of `φ`, written as $\neg(\forall x)\neg\varphi$.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 1
(logic for graphs: quantifiers over nodes). -/
def ex (φ : Formula A B (n + 1) m) : Formula A B n m :=
  (Formula.all φ.neg).neg

/-- **Existential quantification over sets of nodes.** The formula $(\exists X)\varphi$, binding
the node-set variable `0` of `φ`, written as $\neg(\forall X)\neg\varphi$.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 1
(logic for graphs: quantifiers over sets of nodes). -/
def exSet (φ : Formula A B n (m + 1)) : Formula A B n m :=
  (Formula.allSet φ.neg).neg

/-- **Satisfaction of an MSO formula in a labelled graph.** For a graph $g$ over $\Sigma$ and
$\Gamma$, a formula $\varphi$ of $\mathrm{MSO}(\Sigma, \Gamma)$ and a valuation assigning a node
$\nu(x)$ of $g$ to each node variable $x$ and a set $\mu(X)$ of nodes of $g$ to each node-set
variable $X$, the relation $g, \nu \models \varphi$: $\mathrm{lab}_\sigma(x)$ holds when the node
$\nu(x)$ has label $\sigma$, $\mathrm{edge}_\gamma(x, y)$ when there is an edge from $\nu(x)$ to
$\nu(y)$ with label $\gamma$, $x = y$ when $\nu(x) = \nu(y)$, $x \in X$ when
$\nu(x) \in \mu(X)$; implication is material, and the universal quantifiers range over all nodes
and all sets of nodes of $g$.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 1
(logic for graphs: $g, \nu \models \varphi$). -/
def Realize (g : LabelledGraph V A B) :
    {n m : ℕ} → Formula A B n m → (Fin n → V) → (Fin m → Set V) → Prop
  | _, _, .bot, _, _ => False
  | _, _, .eq x y, ν, _ => ν x = ν y
  | _, _, .lab a x, ν, _ => g.label (ν x) = a
  | _, _, .edge b x y, ν, _ => g.edge (ν x) b (ν y)
  | _, _, .mem x X, ν, μ => ν x ∈ μ X
  | _, _, .imp φ ψ, ν, μ => φ.Realize g ν μ → ψ.Realize g ν μ
  | _, _, .all φ, ν, μ => ∀ v, φ.Realize g (Fin.cons v ν) μ
  | _, _, .allSet φ, ν, μ => ∀ U, φ.Realize g ν (Fin.cons U μ)

variable {g : LabelledGraph V A B} {ν : Fin n → V} {μ : Fin m → Set V}

/-- The formula `bot` never holds: in every graph and under all valuations, it is `False`. -/
@[simp]
theorem realize_bot : (bot : Formula A B n m).Realize g ν μ ↔ False := by
  rw [Realize]

/-- The equality `eq x y` holds under the node valuation `ν` exactly when `ν x = ν y`. -/
@[simp]
theorem realize_eq (x y : Fin n) : (eq x y : Formula A B n m).Realize g ν μ ↔ ν x = ν y := by
  rw [Realize]

/-- The atom `lab a x` holds in `g` under the node valuation `ν` exactly when the node `ν x` has
label `a`. -/
@[simp]
theorem realize_lab (a : A) (x : Fin n) :
    (lab a x : Formula A B n m).Realize g ν μ ↔ g.label (ν x) = a := by
  rw [Realize]

/-- The atom `edge b x y` holds in `g` under the node valuation `ν` exactly when `g` has an edge
with label `b` from `ν x` to `ν y`. -/
@[simp]
theorem realize_edge (b : B) (x y : Fin n) :
    (edge b x y : Formula A B n m).Realize g ν μ ↔ g.edge (ν x) b (ν y) := by
  rw [Realize]

/-- The atom `mem x X` holds under the valuations `ν` and `μ` exactly when the node `ν x` belongs
to the set `μ X`. -/
@[simp]
theorem realize_mem (x : Fin n) (X : Fin m) :
    (mem x X : Formula A B n m).Realize g ν μ ↔ ν x ∈ μ X := by
  rw [Realize]

/-- The implication `imp φ ψ` holds under given valuations exactly when `ψ` holds under them
whenever `φ` does. -/
@[simp]
theorem realize_imp (φ ψ : Formula A B n m) :
    (imp φ ψ).Realize g ν μ ↔ (φ.Realize g ν μ → ψ.Realize g ν μ) := by
  rw [Realize]

/-- The formula `all φ` holds in `g` under the valuations `ν` and `μ` exactly when, for every
node `v` of `g`, the formula `φ` holds under the node valuation `Fin.cons v ν`, which gives the
bound node variable `0` the value `v` and the node variable `i + 1` the value `ν i`. -/
@[simp]
theorem realize_all (φ : Formula A B (n + 1) m) :
    (all φ).Realize g ν μ ↔ ∀ v, φ.Realize g (Fin.cons v ν) μ := by
  rw [Realize]

/-- The formula `allSet φ` holds in `g` under the valuations `ν` and `μ` exactly when, for every
set `U` of nodes of `g`, the formula `φ` holds under the node-set valuation `Fin.cons U μ`, which
gives the bound node-set variable `0` the value `U` and the node-set variable `i + 1` the value
`μ i`. -/
@[simp]
theorem realize_allSet (φ : Formula A B n (m + 1)) :
    (allSet φ).Realize g ν μ ↔ ∀ U, φ.Realize g ν (Fin.cons U μ) := by
  rw [Realize]

/-- The negation `φ.neg` holds under given valuations exactly when `φ` does not. -/
@[simp]
theorem realize_neg (φ : Formula A B n m) : φ.neg.Realize g ν μ ↔ ¬ φ.Realize g ν μ := by
  rw [Formula.neg, realize_imp, realize_bot]

/-- The conjunction `φ.and ψ` holds under given valuations exactly when both `φ` and `ψ` hold
under them. -/
@[simp]
theorem realize_and (φ ψ : Formula A B n m) :
    (φ.and ψ).Realize g ν μ ↔ φ.Realize g ν μ ∧ ψ.Realize g ν μ := by
  rw [Formula.and, realize_neg, realize_imp, realize_neg]
  tauto

/-- The disjunction `φ.or ψ` holds under given valuations exactly when `φ` or `ψ` holds under
them. -/
@[simp]
theorem realize_or (φ ψ : Formula A B n m) :
    (φ.or ψ).Realize g ν μ ↔ φ.Realize g ν μ ∨ ψ.Realize g ν μ := by
  rw [Formula.or, realize_imp, realize_neg]
  tauto

/-- The formula `φ.ex` holds in `g` under the valuations `ν` and `μ` exactly when some node `v`
of `g` makes `φ` hold under the node valuation `Fin.cons v ν`. -/
@[simp]
theorem realize_ex (φ : Formula A B (n + 1) m) :
    φ.ex.Realize g ν μ ↔ ∃ v, φ.Realize g (Fin.cons v ν) μ := by
  simp only [Formula.ex, realize_neg, realize_all, not_forall, not_not]

/-- The formula `φ.exSet` holds in `g` under the valuations `ν` and `μ` exactly when some set `U`
of nodes of `g` makes `φ` hold under the node-set valuation `Fin.cons U μ`. -/
@[simp]
theorem realize_exSet (φ : Formula A B n (m + 1)) :
    φ.exSet.Realize g ν μ ↔ ∃ U, φ.Realize g ν (Fin.cons U μ) := by
  simp only [Formula.exSet, realize_neg, realize_allSet, not_forall, not_not]

end Formula

end Cslib.Logic.GraphMSO
