/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MSO-definable graph and string transductions
-/
module

public import CSLibExt.Logics.GraphMSO
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.EquivFin

/-!
# MSO-definable graph and string transductions

An MSO-definable graph transduction (`MSOTransduction`) builds an output graph from an input graph
with formulas of monadic second-order logic over labelled graphs (`Cslib.Logic.GraphMSO`): a domain
formula selects the input graphs, a finite copy set $C$ gives $|C|$ copies of each input node, node
formulas decide which copies are kept and with which label, and edge formulas decide which labelled
edges join the kept copies. With parameters, free node-set variables shared by all the formulas,
each valuation of the parameters that satisfies the domain formula gives an output graph, and the
transduction is nondeterministic.

For alphabets $\Sigma_1$ and $\Sigma_2$, a string transduction
$m \subseteq \Sigma_1^* \times \Sigma_2^*$ is MSO definable (in the family $\mathrm{MSOS}$) when,
with each word $w$ represented by the graph `edgeGraph w`, a path of $|w| + 1$ unlabelled nodes
whose $|w|$ edges carry the letters of $w$, the induced graph transduction is MSO definable;
$\mathrm{NMSOS}$ is the same with parameters. Representing words by `nodeGraph w`, a path of $|w|$
nodes labelled by the letters of $w$, gives the family $\mathrm{MSOS}_{nd}$ of $\lambda$-restricted
transductions; in it, the empty input word can only be mapped to the empty word
(`IsNodeMSOStringTransduction.eq_nil`).

## Main definitions

* `MSOTransduction A₁ B₁ A₂ B₂ k`: the specification of an MSO graph transduction from graphs over
  `A₁` and `B₁` to graphs over `A₂` and `B₂`, with `k` parameters (`k = 0`: deterministic).
* `MSOTransduction.image τ g U`: the output graph of `τ` on the input `g` under the valuation `U`
  of the parameters.
* `MSOTransduction.Rel τ`: the graph transduction specified by `τ`, up to isomorphism of output
  graphs.
* `IsMSOGraphTransduction`, `IsNMSOGraphTransduction`: the families $\mathrm{grMSO}$ and
  $\mathrm{grNMSO}$.
* `MSOTransduction.edgeGraph`, `MSOTransduction.nodeGraph`: the two graph representations of a
  word.
* `IsMSOStringTransduction`, `IsNodeMSOStringTransduction`, `IsNMSOStringTransduction`: the
  families $\mathrm{MSOS}$, $\mathrm{MSOS}_{nd}$ and $\mathrm{NMSOS}$.

## Main results

* `IsNodeMSOStringTransduction.eq_nil`: a $\lambda$-restricted MSO-definable string transduction
  maps the empty word only to the empty word.

## Conventions

Graph transductions are relations between graphs taken up to isomorphism: `τ.Rel g h` holds when
`g` satisfies the domain formula (for some valuation of the parameters) and `h` is isomorphic to
the output graph. A graph transduction is given for graphs on all node types, and it belongs to
$\mathrm{grMSO}$ when it agrees with the graph transduction of some specification on all graphs
with finitely many nodes, the source's graphs. A string transduction is translated to graphs as
the relation between graphs isomorphic to the representations of its pairs. The source's node
formulas $\varphi^c_\sigma(x)$ and edge formulas $\varphi^{c_1, c_2}_\gamma(x, y)$ have the node
variable `0` for $x$ and `1` for $y$; the parameters are the node-set variables `Fin k`.

Alphabets are arbitrary types, while the source's are finite; with finite alphabets the families
defined here are the source's. With a nonempty copy set, an infinite output alphabet gives a
specification infinitely many node or edge formulas.

## References

* J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite state
  transducers*, Leiden University technical report 98-13 (1998), arXiv:cs/9906007, Section 3
  (Definitions 10 and 13, Lemma 18) and Section 5 (parameters).
-/

public section

namespace Cslib.Automata

open Cslib.Logic.GraphMSO

/-- **Specification of an MSO-definable graph transduction.** For graphs over $\Sigma_1$ and
$\Gamma_1$ as inputs and graphs over $\Sigma_2$ and $\Gamma_2$ as outputs, with `k` parameters
$X_1, \dots, X_k$ (node-set variables, free in every formula): a domain formula
$\varphi_{dom}(X_1, \dots, X_k)$, a finite copy set $C$, a node formula $\varphi^c_\sigma(x)$ with
one free node variable for every $c \in C$ and $\sigma \in \Sigma_2$, and an edge formula
$\varphi^{c_1, c_2}_\gamma(x, y)$ with two free node variables for all $c_1, c_2 \in C$ and
$\gamma \in \Gamma_2$, all in $\mathrm{MSO}(\Sigma_1, \Gamma_1)$. With `k = 0` this is the
deterministic (parameterless) case, with a closed domain formula.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998),
Definition 10 (mso definable graph transductions) and Section 5 (nondeterministic mso definable
graph transductions, with parameters), which define them for finite alphabets; here the alphabets
are arbitrary types, and with a nonempty copy set an infinite output alphabet gives infinitely many
node or edge formulas. -/
structure MSOTransduction (A₁ B₁ A₂ B₂ : Type*) (k : ℕ) where
  /-- The copy set $C$. -/
  Copy : Type
  /-- The copy set is finite. -/
  [finite_copy : Finite Copy]
  /-- The domain formula $\varphi_{dom}$, with the parameters free. -/
  domain : Formula A₁ B₁ 0 k
  /-- The node formula $\varphi^c_\sigma(x)$, with `x` the node variable `0`. -/
  node : Copy → A₂ → Formula A₁ B₁ 1 k
  /-- The edge formula $\varphi^{c_1, c_2}_\gamma(x, y)$, with `x` and `y` the node variables `0`
  and `1`. -/
  edge : Copy → Copy → B₂ → Formula A₁ B₁ 2 k

attribute [instance] MSOTransduction.finite_copy

namespace MSOTransduction

variable {A₁ B₁ A₂ B₂ A B V : Type*} {k : ℕ}

/-- **Output graph of an MSO-definable graph transduction.** For a specification $\tau$ with copy
set $C$, an input graph $g$ with node set $V_g$ and a valuation $U$ of the parameters by sets of
nodes of $g$, the graph $\tau(g)$: its nodes are the copies $u^c$, for $u \in V_g$ and $c \in C$,
such that exactly one $\sigma \in \Sigma_2$ has $g \models \varphi^c_\sigma(u)$, and $u^c$ has that
label $\sigma$; it has an edge from $u^{c_1}$ to $v^{c_2}$ with label $\gamma$ when
$g \models \varphi^{c_1, c_2}_\gamma(u, v)$. All formulas are evaluated with the parameters valued
by $U$.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998),
Definition 10 (the image $\tau(g)$) and Section 5 (the graph $\hat\tau(g)$ for a valuation of the
parameters). -/
noncomputable def image (τ : MSOTransduction A₁ B₁ A₂ B₂ k) (g : LabelledGraph V A₁ B₁)
    (U : Fin k → Set V) :
    LabelledGraph {p : V × τ.Copy // ∃! a, (τ.node p.2 a).Realize g ![p.1] U} A₂ B₂ where
  edge p b q := (τ.edge p.1.2 q.1.2 b).Realize g ![p.1.1, q.1.1] U
  label p := p.2.exists.choose

/-- **Graph transduction of a specification.** The graph transduction specified by $\tau$, with
output graphs up to isomorphism: it relates an input graph $g$ to a graph $h$ when, for some
valuation $U$ of the parameters by sets of nodes of $g$, the graph $g$ satisfies the domain formula
under $U$ and $h$ is isomorphic to the output graph of $\tau$ on $g$ under $U$.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998),
Definition 10 (the transduction on $GL(\varphi_{dom})$) and Section 5 (the relation
$\tau = \{(g|_{\Sigma_1}, \hat\tau(g)) \mid g \in GL(\varphi_{dom})\}$). -/
def Rel {W : Type*} (τ : MSOTransduction A₁ B₁ A₂ B₂ k) (g : LabelledGraph V A₁ B₁)
    (h : LabelledGraph W A₂ B₂) : Prop :=
  ∃ U : Fin k → Set V, τ.domain.Realize g Fin.elim0 U ∧ (τ.image g U).Iso h

/-- **Edge representation of a word.** For a word $w$ over $\Sigma$ of length $k$, the graph
$\mathrm{ed\text{-}gr}(w)$ over $*$ and $\Sigma$: $k + 1$ unlabelled nodes $0, 1, \dots, k$, with an
edge from $i$ to $i + 1$ labelled by the letter at position $i$ of $w$, for each $i < k$
(positions in $w$ counted from $0$); the empty word is a single node.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 3
(the representation $\mathrm{ed\text{-}gr}(w)$). -/
def edgeGraph (w : List A) : LabelledGraph (Fin (w.length + 1)) Unit A where
  edge i a j := w[(i : ℕ)]? = some a ∧ (j : ℕ) = i + 1
  label _ := ()

/-- **Node representation of a word.** For a word $w$ over $\Sigma$ of length $k$, the graph
$\mathrm{nd\text{-}gr}(w)$ over $\Sigma$ and $*$: $k$ nodes $0, \dots, k - 1$, labelled by the
consecutive letters of $w$, with an unlabelled edge from $i$ to $i + 1$ for each $i < k - 1$; the
empty word is the empty graph.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 1
(string representation, $\mathrm{nd\text{-}gr}(w)$) and Section 3. -/
def nodeGraph (w : List A) : LabelledGraph (Fin w.length) A Unit where
  edge i _ j := (j : ℕ) = i + 1
  label i := w[i]

/-- **Translation of a string transduction to edge representations.** For alphabets $\Sigma_1$
and $\Sigma_2$ and a string transduction $m \subseteq \Sigma_1^* \times \Sigma_2^*$, the graph
transduction $\mathrm{ed\text{-}gr}(m)$ of the pairs
$(\mathrm{ed\text{-}gr}(w), \mathrm{ed\text{-}gr}(z))$ with $(w, z) \in m$, with graphs up to
isomorphism.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998),
Definition 13(1)(i), which defines it for finite alphabets; here the alphabets are arbitrary
types. -/
def edgeGraphRel (m : Set (List A × List B)) {V W : Type} (g : LabelledGraph V Unit A)
    (h : LabelledGraph W Unit B) : Prop :=
  ∃ p ∈ m, g.Iso (edgeGraph p.1) ∧ h.Iso (edgeGraph p.2)

/-- **Translation of a string transduction to node representations.** For alphabets $\Sigma_1$
and $\Sigma_2$ and a string transduction $m \subseteq \Sigma_1^* \times \Sigma_2^*$, the graph
transduction $\mathrm{nd\text{-}gr}(m)$ of the pairs
$(\mathrm{nd\text{-}gr}(w), \mathrm{nd\text{-}gr}(z))$ with $(w, z) \in m$, with graphs up to
isomorphism.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998),
Definition 13(1)(ii), which defines it for finite alphabets; here the alphabets are arbitrary
types. -/
def nodeGraphRel (m : Set (List A × List B)) {V W : Type} (g : LabelledGraph V A Unit)
    (h : LabelledGraph W B Unit) : Prop :=
  ∃ p ∈ m, g.Iso (nodeGraph p.1) ∧ h.Iso (nodeGraph p.2)

/-- In the output graph `τ.image g U`, there is an edge with label `b` from the node `p`, the copy
`p.1.2` of the node `p.1.1` of `g`, to the node `q`, the copy `q.1.2` of `q.1.1`, exactly when `g`
satisfies the edge formula `τ.edge p.1.2 q.1.2 b` with its node variables `0` and `1` valued by
`p.1.1` and `q.1.1` and its parameters valued by `U`. -/
theorem image_edge (τ : MSOTransduction A₁ B₁ A₂ B₂ k) (g : LabelledGraph V A₁ B₁)
    (U : Fin k → Set V) (p q : {p : V × τ.Copy // ∃! a, (τ.node p.2 a).Realize g ![p.1] U})
    (b : B₂) :
    (τ.image g U).edge p b q ↔ (τ.edge p.1.2 q.1.2 b).Realize g ![p.1.1, q.1.1] U := by
  rw [image]

/-- In the output graph `τ.image g U`, the node `p`, the copy `p.1.2` of the node `p.1.1` of `g`,
has label `a` exactly when `g` satisfies the node formula `τ.node p.1.2 a` with its node variable
`0` valued by `p.1.1` and its parameters valued by `U`. -/
theorem image_label_eq_iff (τ : MSOTransduction A₁ B₁ A₂ B₂ k) (g : LabelledGraph V A₁ B₁)
    (U : Fin k → Set V) (p : {p : V × τ.Copy // ∃! a, (τ.node p.2 a).Realize g ![p.1] U})
    (a : A₂) :
    (τ.image g U).label p = a ↔ (τ.node p.1.2 a).Realize g ![p.1.1] U := by
  rw [image]
  exact ⟨fun h => h ▸ p.2.exists.choose_spec, fun h => (p.2.unique p.2.exists.choose_spec h)⟩

/-- The specification `τ` relates the graph `g` to the graph `h` exactly when some `U`, which
assigns a set of nodes of `g` to each parameter, makes `g` satisfy the domain formula with the
parameters valued by `U` and makes the output graph `τ.image g U` isomorphic to `h`. -/
theorem rel_iff {W : Type*} (τ : MSOTransduction A₁ B₁ A₂ B₂ k) (g : LabelledGraph V A₁ B₁)
    (h : LabelledGraph W A₂ B₂) :
    τ.Rel g h ↔ ∃ U : Fin k → Set V, τ.domain.Realize g Fin.elim0 U ∧ (τ.image g U).Iso h := by
  rw [Rel]

/-- The edge representation of a word `w` has an edge with label `a` from the node `i` to the node
`j` exactly when `w` has the letter `a` at position `i`, counting from `0`, and `j = i + 1`. -/
theorem edgeGraph_edge (w : List A) (i j : Fin (w.length + 1)) (a : A) :
    (edgeGraph w).edge i a j ↔ w[(i : ℕ)]? = some a ∧ (j : ℕ) = i + 1 := by
  rw [edgeGraph]

/-- Every node of the edge representation of a word has the label `()`. -/
theorem edgeGraph_label (w : List A) (i : Fin (w.length + 1)) : (edgeGraph w).label i = () := by
  rw [edgeGraph]

/-- The node representation of a word has an edge, with label `()`, from the node `i` to the node
`j` exactly when `j = i + 1`. -/
theorem nodeGraph_edge (w : List A) (i j : Fin w.length) (b : Unit) :
    (nodeGraph w).edge i b j ↔ (j : ℕ) = i + 1 := by
  rw [nodeGraph]

/-- In the node representation of a word `w`, the node `i` has as its label the letter `w[i]` at
position `i` of `w`, counting from `0`. -/
theorem nodeGraph_label (w : List A) (i : Fin w.length) : (nodeGraph w).label i = w[i] := by
  rw [nodeGraph]

/-- The translation of a string transduction `m` to edge representations relates `g` to `h`
exactly when some pair `p` in `m` has `g` isomorphic to the edge representation of `p.1` and `h`
isomorphic to the edge representation of `p.2`. -/
theorem edgeGraphRel_iff (m : Set (List A × List B)) {V W : Type} (g : LabelledGraph V Unit A)
    (h : LabelledGraph W Unit B) :
    edgeGraphRel m g h ↔ ∃ p ∈ m, g.Iso (edgeGraph p.1) ∧ h.Iso (edgeGraph p.2) := by
  rw [edgeGraphRel]

/-- The translation of a string transduction `m` to node representations relates `g` to `h`
exactly when some pair `p` in `m` has `g` isomorphic to the node representation of `p.1` and `h`
isomorphic to the node representation of `p.2`. -/
theorem nodeGraphRel_iff (m : Set (List A × List B)) {V W : Type} (g : LabelledGraph V A Unit)
    (h : LabelledGraph W B Unit) :
    nodeGraphRel m g h ↔ ∃ p ∈ m, g.Iso (nodeGraph p.1) ∧ h.Iso (nodeGraph p.2) := by
  rw [nodeGraphRel]

end MSOTransduction

open MSOTransduction

/-- **MSO-definable graph transduction (the family $\mathrm{grMSO}$).** For node alphabets
$\Sigma_1, \Sigma_2$ and edge alphabets $\Gamma_1, \Gamma_2$, a graph transduction $R$ from graphs
over $\Sigma_1$ and $\Gamma_1$ to graphs over $\Sigma_2$ and $\Gamma_2$, taken up to
isomorphism, is MSO definable if it is the graph transduction of a specification without
parameters: for all graphs $g$ and $h$ with finitely many nodes, $R$ relates $g$ to $h$ exactly
when the specification does.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Definition 10
and the family $\mathrm{grMSO}$ after Example 11, which defines it for finite alphabets; here the
alphabets are arbitrary types. -/
def IsMSOGraphTransduction {A₁ B₁ A₂ B₂ : Type*}
    (R : ∀ {V W : Type}, LabelledGraph V A₁ B₁ → LabelledGraph W A₂ B₂ → Prop) : Prop :=
  ∃ τ : MSOTransduction A₁ B₁ A₂ B₂ 0, ∀ (V : Type) [Finite V] (g : LabelledGraph V A₁ B₁)
    (W : Type) [Finite W] (h : LabelledGraph W A₂ B₂), R g h ↔ τ.Rel g h

/-- **Nondeterministic MSO-definable graph transduction (the family $\mathrm{grNMSO}$).** For node
alphabets $\Sigma_1, \Sigma_2$ and edge alphabets $\Gamma_1, \Gamma_2$, a graph transduction $R$
from graphs over $\Sigma_1$ and $\Gamma_1$ to graphs over $\Sigma_2$ and $\Gamma_2$, taken up to
isomorphism, is a nondeterministic MSO-definable graph transduction if it is the graph transduction
of a specification with some number $k \ge 0$ of parameters: for all graphs $g$ and $h$ with
finitely many nodes, $R$ relates $g$ to $h$ exactly when the specification does.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 5
(nondeterministic mso definable graph transductions, the family $\mathrm{grNMSO}$), which defines it
for finite alphabets; here the alphabets are arbitrary types. -/
def IsNMSOGraphTransduction {A₁ B₁ A₂ B₂ : Type*}
    (R : ∀ {V W : Type}, LabelledGraph V A₁ B₁ → LabelledGraph W A₂ B₂ → Prop) : Prop :=
  ∃ k, ∃ τ : MSOTransduction A₁ B₁ A₂ B₂ k, ∀ (V : Type) [Finite V] (g : LabelledGraph V A₁ B₁)
    (W : Type) [Finite W] (h : LabelledGraph W A₂ B₂), R g h ↔ τ.Rel g h

/-- **MSO-definable string transduction (the family $\mathrm{MSOS}$).** For alphabets $\Sigma_1$
and $\Sigma_2$, a string transduction $m \subseteq \Sigma_1^* \times \Sigma_2^*$ is MSO definable if
its translation $\mathrm{ed\text{-}gr}(m)$ to edge representations, in which a word $w$ is the path
of $|w| + 1$ unlabelled nodes whose edges spell $w$, is an MSO-definable graph transduction (without
parameters).

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998),
Definition 13(2) (the family $\mathrm{MSOS}$), which defines it for finite alphabets; here the
alphabets are arbitrary types. -/
def IsMSOStringTransduction {A B : Type*} (m : Set (List A × List B)) : Prop :=
  IsMSOGraphTransduction fun g h => edgeGraphRel m g h

/-- **$\lambda$-restricted MSO-definable string transduction (the family $\mathrm{MSOS}_{nd}$).**
For alphabets $\Sigma_1$ and $\Sigma_2$, a string transduction
$m \subseteq \Sigma_1^* \times \Sigma_2^*$ is a $\lambda$-restricted
MSO-definable string transduction if its translation $\mathrm{nd\text{-}gr}(m)$ to node
representations, in which a word $w$ is the path of $|w|$ nodes labelled by its letters, is an
MSO-definable graph transduction (without parameters).

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998),
Definition 13(2) (the family $\mathrm{MSOS}_{nd}$) and the terminology after it, which defines it
for finite alphabets; here the alphabets are arbitrary types. -/
def IsNodeMSOStringTransduction {A B : Type*} (m : Set (List A × List B)) : Prop :=
  IsMSOGraphTransduction fun g h => nodeGraphRel m g h

/-- **Nondeterministic MSO-definable string transduction (the family $\mathrm{NMSOS}$).** For
alphabets $\Sigma_1$ and $\Sigma_2$, a string transduction
$m \subseteq \Sigma_1^* \times \Sigma_2^*$ is a nondeterministic MSO-definable string transduction
if its translation $\mathrm{ed\text{-}gr}(m)$ to edge representations is a nondeterministic
MSO-definable graph transduction, given by a specification with parameters.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Section 5
(the family $\mathrm{NMSOS}$, the nondeterministic counterpart of $\mathrm{MSOS}$), which defines it
for finite alphabets; here the alphabets are arbitrary types. -/
def IsNMSOStringTransduction {A B : Type*} (m : Set (List A × List B)) : Prop :=
  IsNMSOGraphTransduction fun g h => edgeGraphRel m g h

/-- A graph transduction `R` is MSO definable exactly when some specification `τ` without
parameters agrees with `R` on graphs with finitely many nodes: `R g h ↔ τ.Rel g h` for all graphs
`g` and `h` whose node types, in `Type`, are finite. -/
theorem isMSOGraphTransduction_iff {A₁ B₁ A₂ B₂ : Type*}
    (R : ∀ {V W : Type}, LabelledGraph V A₁ B₁ → LabelledGraph W A₂ B₂ → Prop) :
    IsMSOGraphTransduction R ↔ ∃ τ : MSOTransduction A₁ B₁ A₂ B₂ 0,
      ∀ (V : Type) [Finite V] (g : LabelledGraph V A₁ B₁) (W : Type) [Finite W]
        (h : LabelledGraph W A₂ B₂), R g h ↔ τ.Rel g h := by
  rw [IsMSOGraphTransduction]

/-- A graph transduction `R` is a nondeterministic MSO-definable graph transduction exactly when,
for some number `k` of parameters, some specification `τ` with `k` parameters agrees with `R` on
graphs with finitely many nodes: `R g h ↔ τ.Rel g h` for all graphs `g` and `h` whose node types,
in `Type`, are finite. -/
theorem isNMSOGraphTransduction_iff {A₁ B₁ A₂ B₂ : Type*}
    (R : ∀ {V W : Type}, LabelledGraph V A₁ B₁ → LabelledGraph W A₂ B₂ → Prop) :
    IsNMSOGraphTransduction R ↔ ∃ k, ∃ τ : MSOTransduction A₁ B₁ A₂ B₂ k,
      ∀ (V : Type) [Finite V] (g : LabelledGraph V A₁ B₁) (W : Type) [Finite W]
        (h : LabelledGraph W A₂ B₂), R g h ↔ τ.Rel g h := by
  rw [IsNMSOGraphTransduction]

/-- A string transduction `m` is MSO definable exactly when its translation `edgeGraphRel m` to
edge representations is an MSO-definable graph transduction. -/
theorem isMSOStringTransduction_iff {A B : Type*} (m : Set (List A × List B)) :
    IsMSOStringTransduction m ↔ IsMSOGraphTransduction fun g h => edgeGraphRel m g h := by
  rw [IsMSOStringTransduction]

/-- A string transduction `m` is a $\lambda$-restricted MSO-definable string transduction exactly
when its translation `nodeGraphRel m` to node representations is an MSO-definable graph
transduction. -/
theorem isNodeMSOStringTransduction_iff {A B : Type*} (m : Set (List A × List B)) :
    IsNodeMSOStringTransduction m ↔ IsMSOGraphTransduction fun g h => nodeGraphRel m g h := by
  rw [IsNodeMSOStringTransduction]

/-- A string transduction `m` is a nondeterministic MSO-definable string transduction exactly
when its translation `edgeGraphRel m` to edge representations is a nondeterministic MSO-definable
graph transduction. -/
theorem isNMSOStringTransduction_iff {A B : Type*} (m : Set (List A × List B)) :
    IsNMSOStringTransduction m ↔ IsNMSOGraphTransduction fun g h => edgeGraphRel m g h := by
  rw [IsNMSOStringTransduction]

/-- **A $\lambda$-restricted MSO-definable string transduction maps the empty word only to the
empty word.** For alphabets $\Sigma_1$ and $\Sigma_2$, let
$m \subseteq \Sigma_1^* \times \Sigma_2^*$ be in $\mathrm{MSOS}_{nd}$, and write $\lambda$ for the
empty word. If $(\lambda, z) \in m$, then $z = \lambda$.

Source: J. Engelfriet and H. J. Hoogeboom, *MSO definable string transductions and two-way finite
state transducers*, arXiv:cs/9906007 (Leiden University technical report 98-13, 1998), Lemma 18
and its proof (every transduction in $\mathrm{MSOS}_{nd}$ maps $\lambda$ only to $\lambda$). -/
theorem IsNodeMSOStringTransduction.eq_nil {A B : Type*} {m : Set (List A × List B)}
    (hm : IsNodeMSOStringTransduction m) {z : List B} (hz : ([], z) ∈ m) : z = [] := by
  obtain ⟨τ, hτ⟩ := hm
  obtain ⟨U, -, hiso⟩ := (hτ _ (nodeGraph []) _ (nodeGraph z)).mp
    ⟨([], z), hz, LabelledGraph.Iso.refl _, LabelledGraph.Iso.refl _⟩
  obtain ⟨e, -, -⟩ := (LabelledGraph.iso_iff _ _).mp hiso
  cases z with
  | nil => rfl
  | cons b z => exact (e.symm ⟨0, Nat.succ_pos _⟩).1.1.elim0

end Cslib.Automata
