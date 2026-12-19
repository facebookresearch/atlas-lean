/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.ArithmeticCircuit
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Lattice.Nat

set_option autoImplicit false

/-!
# Arithmetic proof systems for polynomial identities

The systems $\mathbb P_f(\mathbb F)$ and $\mathbb P_c(\mathbb F)$ prove equations $F = G$ between
arithmetic formulas, respectively circuits, over a field $\mathbb F$. The rules R1–R4 and the
axiom A1 deal with equality, A2–A10 are the identities of a commutative ring (A10 doing the
arithmetic of $\mathbb F$ on its elements), and $\mathbb P_c(\mathbb F)$ adds the axioms C1 and
C2.
Extended $\mathbb P_f(\mathbb F)$ also allows extension axioms $z_i = F_i$.

The definitions ask of $\mathbb F$ only what they use: the axioms and proofs are defined over any
semiring, since A7–A10 use only $0$, $1$, $+$ and $\cdot$ of $\mathbb F$, and the polynomial
$\widehat F$ computed by a circuit over any commutative ring. The results about the systems,
in `WantedExt`, are stated over a field, as in the source.

## Circuits as data

A `PreCircuit` lists leaf nodes $\ell_0, \dots, \ell_{n-1}$, each labelled by a variable or by
an element of the field, and stores the other nodes as the gates of a library
`ArithmeticCircuit` without constants (constant type `Empty`), whose inputs are the leaves and
whose single output operand names the output node. A gate reads only leaves and earlier gates,
so the graph is acyclic. The first operand of a gate is its *left* incoming edge and the second
its *right* one; both may come from the same node. `PreCircuit.IsCircuit` and
`PreCircuit.IsFormula` say when such data is an arithmetic circuit, respectively an arithmetic
formula.

One circuit has many such presentations, which differ in how its leaves and gates are numbered,
and `F + G` and `F * G` number the nodes of `F` before those of `G`. Axiom A1 therefore relates
any two presentations of the same circuit (`PreCircuit.Isomorphic`), and the subcircuits of
axioms C1 and C2 are also taken up to renumbering. An axiom A1 asking for equal data would leave
$\mathbb P_f(\mathbb F)$ incomplete: no proof would relate the formula $x + y$ stored with its
leaves in the order $y, x$ to `leaf x + leaf y`.

## Proofs

A proof is a list of equations, each stored as a pair `(F, G)`, and it proves its last equation.
Extended $\mathbb P_f(\mathbb F)$ proofs of equations over the variables `V` use the variables
`V ⊕ ℕ`, where `Sum.inr i` is the extension variable $z_i$.

## References

* Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities", *SIAM Journal
  on Computing*, 2015 (conference version STOC 2012), https://doi.org/10.1137/130917788;
  numbering as in arXiv:1112.6265v2 (Section 1.1, definitions of the systems, Proposition 1,
  Proposition 2 and Remark 3).
-/

universe u v

namespace Cslib.Logic.ArithmeticProofSystems

open Cslib.Complexity.Algebraic

@[expose] public section

/-- **Side of an incoming edge.** The label *left* or *right* of one of the two incoming edges
of a gate.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
inductive Side
  | left
  | right
  deriving DecidableEq

instance : Fintype Side where
  elems := {.left, .right}
  complete b := by cases b <;> simp

/-- **Operand on a side.** For a gate $g$ that adds, subtracts or multiplies the operands $x$ and
$y$, in this order, the operand of $g$ on the side *left* is $x$ and on the side *right* is $y$.

Source: derived here, as part of this encoding of the arithmetic circuits of
Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 4). -/
def gateOperand {E A : Type*} {n : ℕ} : ArithmeticGate E A n → Side → ArithmeticOperand E A n
  | .add x _, .left => x
  | .add _ y, .right => y
  | .sub x _, .left => x
  | .sub _ y, .right => y
  | .mul x _, .left => x
  | .mul _ y, .right => y

/-- **Gate label.** The label $+$ or $\times$ of a node of in-degree two.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
inductive GateLabel
  | plus
  | times
  deriving DecidableEq

/-- **Label of a gate.** The label of a gate is $+$ if it adds and $\times$ if it multiplies; a
gate that subtracts has neither label.

Source: derived here, as part of this encoding of the arithmetic circuits of
Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 4). -/
def gateLabel {E A : Type*} {n : ℕ} : ArithmeticGate E A n → Option GateLabel
  | .add _ _ => some .plus
  | .sub _ _ => none
  | .mul _ _ => some .times

/-- **Leaf label.** The label of a node of in-degree zero: a variable $x \in V$ or an element
$a \in \mathbb F$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
inductive LeafLabel (𝔽 : Type u) (V : Type v)
  | var (x : V)
  | const (a : 𝔽)
  deriving DecidableEq

/-- **Renaming the references of an operand.** Given maps $f_E$, $f_A$ and $f_N$ on constants,
inputs and node indices, the constant $e$ becomes the constant $f_E(e)$, the input $a$ becomes
the input $f_A(a)$, and the reference to node $k$ becomes the reference to node $f_N(k)$.

Source: derived here, as part of this encoding of the arithmetic circuits of
Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 4). -/
def mapOperand {E E' A A' : Type*} {n n' : ℕ} (fE : E → E') (fA : A → A')
    (fN : Fin n → Fin n') : ArithmeticOperand E A n → ArithmeticOperand E' A' n'
  | .constant e => .constant (fE e)
  | .input a => .input (fA a)
  | .node k => .node (fN k)

/-- **Renaming the references of a gate.** Given maps $f_E$, $f_A$ and $f_N$ on constants,
inputs and node indices, a gate keeps its operation (addition, subtraction or multiplication)
and both of its operands are renamed as for an operand: constants by $f_E$, inputs by $f_A$
and node references by $f_N$.

Source: derived here, as part of this encoding of the arithmetic circuits of
Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 4). -/
def mapGate {E E' A A' : Type*} {n n' : ℕ} (fE : E → E') (fA : A → A') (fN : Fin n → Fin n') :
    ArithmeticGate E A n → ArithmeticGate E' A' n'
  | .add x y => .add (mapOperand fE fA fN x) (mapOperand fE fA fN y)
  | .sub x y => .sub (mapOperand fE fA fN x) (mapOperand fE fA fN y)
  | .mul x y => .mul (mapOperand fE fA fN x) (mapOperand fE fA fN y)

/-- **Pre-circuit.** A pre-circuit over $\mathbb F$ with variables in $V$ consists of a
number $n$ of leaf nodes $\ell_0, \dots, \ell_{n-1}$, a label for each leaf (a variable in $V$
or an element of $\mathbb F$), and an arithmetic circuit with inputs $\ell_0, \dots, \ell_{n-1}$,
no constants and one output. Its nodes are the leaves and the gates
$g_0, \dots, g_{s-1}$ of that arithmetic circuit. An operand of the gate $g_i$ that is the input
$\ell$, respectively a reference to the gate $g_j$ (where $j < i$), is an edge from $\ell$,
respectively from $g_j$, to $g_i$, labelled *left* if it is the first operand and *right* if it
is the second; both operands may name the same node, giving two edges from it. The output
operand names the output node.

Source: derived here, as part of this encoding of the arithmetic circuits of
Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 4). -/
structure PreCircuit (𝔽 : Type u) (V : Type v) where
  /-- The number $n$ of leaf nodes. -/
  leaves : ℕ
  /-- The label of each leaf node. -/
  label : Fin leaves → LeafLabel 𝔽 V
  /-- The gates with their incoming edges, and the output node. -/
  graph : ArithmeticCircuit Empty (Fin leaves) Unit

namespace PreCircuit

variable {𝔽 : Type u} {V : Type v}

/-- **Nodes.** The nodes of a pre-circuit $F$ with $n$ leaves and $s$ gates: its leaves
$\ell_0, \dots, \ell_{n-1}$ and its gates $g_0, \dots, g_{s-1}$, kept apart as two kinds of
node.

Source: derived here, as part of this encoding of the arithmetic circuits of
Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 4). -/
abbrev Node (F : PreCircuit 𝔽 V) : Type :=
  Fin F.leaves ⊕ Fin F.graph.size

/-- **Node of an operand.** The node of $F$ that an operand names: the input $\ell$ names the leaf
$\ell$, and a reference to the gate $g_k$ names $g_k$.

Source: derived here, as part of this encoding of the arithmetic circuits of
Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 4). -/
def Refers (F : PreCircuit 𝔽 V) {n : ℕ} :
    ArithmeticOperand Empty (Fin F.leaves) n → F.Node → Prop
  | .input l, .inl l' => l = l'
  | .node k, .inr i => k.val = i.val
  | _, _ => False

instance instDecidableRefers (F : PreCircuit 𝔽 V) {n : ℕ}
    (o : ArithmeticOperand Empty (Fin F.leaves) n) (u : F.Node) : Decidable (F.Refers o u) :=
  match o, u with
  | .constant e, _ => e.elim
  | .input l, .inl l' => inferInstanceAs (Decidable (l = l'))
  | .input _, .inr _ => isFalse id
  | .node _, .inl _ => isFalse id
  | .node k, .inr i => inferInstanceAs (Decidable (k.val = i.val))

/-- **Output node.** The node of $F$ that its output operand names: the leaf $\ell$ if the output
operand is the input $\ell$, and the gate $g_j$ if it is a reference to $g_j$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 4). -/
def outputNode (F : PreCircuit 𝔽 V) : F.Node :=
  match F.graph.output () with
  | .constant e => e.elim
  | .input l => .inl l
  | .node j => .inr j

/-- **Out-degree.** The out-degree of a node $u$ of $F$ is the number of edges leaving $u$: the
number of pairs $(i, b)$ of a gate $g_i$ and a side $b$ such that the operand of $g_i$ on side $b$
names $u$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 4). -/
def outDegree (F : PreCircuit 𝔽 V) (u : F.Node) : ℕ :=
  (Finset.univ.filter fun e : Fin F.graph.size × Side =>
    F.Refers (gateOperand (F.graph.gate e.1) e.2) u).card

/-- **Edge relation.** There is an edge from a node $u$ to a node $v$ of $F$ when $v$ is a gate
$g_i$ and the operand of $g_i$ on some side names $u$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 4). -/
def Edge (F : PreCircuit 𝔽 V) (u v : F.Node) : Prop :=
  ∃ (i : Fin F.graph.size) (b : Side), v = .inr i ∧ F.Refers (gateOperand (F.graph.gate i) b) u

/-- **Arithmetic circuit.** A pre-circuit $F$ is an arithmetic circuit when every gate of $F$
adds or multiplies (none subtracts), that is, every gate is labelled $+$ or $\times$, and the
output node is the only node of out-degree zero: a node of $F$ has out-degree $0$ if and only if
it is the output node.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
def IsCircuit (F : PreCircuit 𝔽 V) : Prop :=
  (∀ i, gateLabel (F.graph.gate i) ≠ none) ∧ ∀ u, F.outDegree u = 0 ↔ u = F.outputNode

/-- **Arithmetic formula.** A pre-circuit $F$ is an arithmetic formula when it is an arithmetic
circuit in which every node other than the output node has out-degree one.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
def IsFormula (F : PreCircuit 𝔽 V) : Prop :=
  F.IsCircuit ∧ ∀ u, u ≠ F.outputNode → F.outDegree u = 1

/-- **Size.** The size of $F$ is its number of nodes, $n + s$: the leaves plus the gates.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
def size (F : PreCircuit 𝔽 V) : ℕ :=
  F.leaves + F.graph.size

/-- **Depth.** The depth of $F$ is the length of a longest directed path: the supremum in
$\mathbb N$ of the numbers $k$ for which there are nodes $u_0, \dots, u_k$ of $F$ with an edge
from $u_t$ to $u_{t+1}$ for every $t < k$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
noncomputable def depth (F : PreCircuit 𝔽 V) : ℕ :=
  sSup {k | ∃ p : Fin (k + 1) → F.Node, ∀ t : Fin k, F.Edge (p t.castSucc) (p t.succ)}

/-- **Gates over a ring.** The arithmetic circuit of $F$ as an arithmetic circuit whose constants
are taken from $R$: the same inputs, gates, operands and output operand, and no constant.

Source: derived here, as part of this encoding of the arithmetic circuits of
Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 4). -/
def graphOver (R : Type*) (F : PreCircuit 𝔽 V) : ArithmeticCircuit R (Fin F.leaves) Unit where
  size := F.graph.size
  gate i := mapGate Empty.elim id id (F.graph.gate i)
  output b := mapOperand Empty.elim id id (F.graph.output b)

/-- **Polynomial computed by a circuit.** For a commutative ring $\mathbb F$, the polynomial
$\widehat F \in \mathbb F[V]$ is the value of the output node of $F$ when a leaf labelled by a
variable $x$ has the value $x$, a leaf labelled by an element $a \in \mathbb F$ has the constant
value $a$, and a gate has the sum, difference or product of the values of its left and right
operands according as it adds, subtracts or multiplies.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 5);
the value of a subtraction gate is derived here, since the source's circuits have only $+$ and
$\times$ gates. -/
noncomputable def poly [CommRing 𝔽] (F : PreCircuit 𝔽 V) : MvPolynomial V 𝔽 :=
  (F.graphOver (MvPolynomial V 𝔽)).evaluate
    (fun l => match F.label l with
      | .var x => MvPolynomial.X x
      | .const a => MvPolynomial.C a) ()

/-- **Single-node circuit.** For a leaf label $z$, the circuit with a single node: a leaf labelled
$z$, which is its output node.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
def leaf (z : LeafLabel 𝔽 V) : PreCircuit 𝔽 V where
  leaves := 1
  label _ := z
  graph :=
    { size := 0
      gate := fun i => i.elim0
      output := fun _ => .input 0 }

/-- **Combining disjoint copies.** For pre-circuits $F, G$ and a way $\mathrm{op}$ to build a
gate from two operands, the pre-circuit with the leaves of $F$ followed by those of $G$, with
their labels; then the gates of $F$, the gates of $G$ with their references renumbered, and one
last gate, its output node, built by $\mathrm{op}$ from the output operand of $F$ and the
renumbered output operand of $G$.

Source: derived here, as part of this encoding of the circuits $F + G$ and $F \cdot G$ of
Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 5). -/
def combine (F G : PreCircuit 𝔽 V)
    (op : ArithmeticOperand Empty (Fin (F.leaves + G.leaves)) (F.graph.size + G.graph.size) →
      ArithmeticOperand Empty (Fin (F.leaves + G.leaves)) (F.graph.size + G.graph.size) →
      ArithmeticGate Empty (Fin (F.leaves + G.leaves)) (F.graph.size + G.graph.size)) :
    PreCircuit 𝔽 V where
  leaves := F.leaves + G.leaves
  label := Fin.append F.label G.label
  graph :=
    { size := F.graph.size + G.graph.size + 1
      gate := Fin.lastCases
        (motive := fun i => ArithmeticGate Empty (Fin (F.leaves + G.leaves)) i.val)
        (op (mapOperand id (Fin.castAdd G.leaves) (Fin.castAdd G.graph.size) (F.graph.output ()))
          (mapOperand id (Fin.natAdd F.leaves) (Fin.natAdd F.graph.size) (G.graph.output ())))
        (Fin.addCases
          (motive := fun i => ArithmeticGate Empty (Fin (F.leaves + G.leaves)) i.castSucc.val)
          (fun i => mapGate id (Fin.castAdd G.leaves) id (F.graph.gate i))
          (fun j => mapGate id (Fin.natAdd F.leaves) (Fin.natAdd F.graph.size) (G.graph.gate j)))
      output := fun _ => .node (Fin.last _) }

/-- **Sum of disjoint copies.** $F + G$ consists of disjoint copies of $F$ and $G$, the nodes of
$F$ numbered first, and an addition gate, its output node, whose left operand is the output of
$F$ and whose right operand is the output of $G$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
instance instAdd : Add (PreCircuit 𝔽 V) :=
  ⟨fun F G => F.combine G ArithmeticGate.add⟩

/-- **Product of disjoint copies.** $F \cdot G$ consists of disjoint copies of $F$ and $G$, the
nodes of $F$ numbered first, and a multiplication gate, its output node, whose left operand is
the output of $F$ and whose right operand is the output of $G$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
instance instMul : Mul (PreCircuit 𝔽 V) :=
  ⟨fun F G => F.combine G ArithmeticGate.mul⟩

/-- **Embedding.** A map $f$ from the nodes of $F$ to the nodes of $H$ is an embedding when it is
injective, sends each leaf of $F$ to a leaf of $H$ with the same label, and sends each gate $g$
of $F$ to a gate $g'$ of $H$ with the same label such that, for every side $b$ and node $u$ of
$F$, if the operand of $g$ on side $b$ names $u$ then the operand of $g'$ on side $b$ names
$f(u)$.

Source: derived here, as part of this encoding of the arithmetic circuits of
Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 4). -/
def IsEmbedding (F H : PreCircuit 𝔽 V) (f : F.Node → H.Node) : Prop :=
  Function.Injective f ∧
    (∀ l, ∃ l', f (.inl l) = .inl l' ∧ H.label l' = F.label l) ∧
    ∀ i, ∃ i', f (.inr i) = .inr i' ∧ gateLabel (H.graph.gate i') = gateLabel (F.graph.gate i) ∧
      ∀ (b : Side) (u : F.Node), F.Refers (gateOperand (F.graph.gate i) b) u →
        H.Refers (gateOperand (H.graph.gate i') b) (f u)

/-- **Same circuit.** Pre-circuits $F$ and $G$ present the same circuit, that is, $G$ is $F$ with
its nodes renumbered, when some surjective embedding of $F$ into $G$ sends the output node of
$F$ to the output node of $G$.

Source: derived here, as part of this encoding of the arithmetic circuits of
Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 4). -/
def Isomorphic (F G : PreCircuit 𝔽 V) : Prop :=
  ∃ f, F.IsEmbedding G f ∧ Function.Surjective f ∧ f F.outputNode = G.outputNode

/-- **Subcircuit at a node.** The subcircuit $H_x$ of $H$ with output node $x$ is $F$ when some
embedding $f$ of $F$ into $H$ sends the output node of $F$ to $x$ and the image of $f$ is the
set of nodes $v$ of $H$ from which there is a directed path to $x$ (of length zero for $x$).

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
def IsSubcircuitAt (H : PreCircuit 𝔽 V) (x : H.Node) (F : PreCircuit 𝔽 V) : Prop :=
  ∃ f, F.IsEmbedding H f ∧ f F.outputNode = x ∧
    ∀ v, (∃ w, f w = v) ↔ Relation.ReflTransGen H.Edge v x

/-- **Shared sum and product.** A pre-circuit $H$ has the form $F_1 \oplus F_2$ (for the label
$+$), respectively $F_1 \otimes F_2$ (for the label $\times$), when the output node of $H$ is a
gate with that label whose left operand names a node $x$ and whose right operand names a node
$y$ such that $H_x = F_1$ and $H_y = F_2$. The two subcircuits may share nodes, and $x = y$ is
allowed.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
def IsJoin (op : GateLabel) (H F₁ F₂ : PreCircuit 𝔽 V) : Prop :=
  ∃ (o : Fin H.graph.size) (x y : H.Node), H.outputNode = .inr o ∧
    gateLabel (H.graph.gate o) = some op ∧
    H.Refers (gateOperand (H.graph.gate o) .left) x ∧
    H.Refers (gateOperand (H.graph.gate o) .right) y ∧
    H.IsSubcircuitAt x F₁ ∧ H.IsSubcircuitAt y F₂

/-- **Renaming variables.** For a map $f : V \to W$, the pre-circuit $F$ with each leaf labelled
by a variable $x$ relabelled $f(x)$; leaves labelled by elements of $\mathbb F$, the gates and
the output stay as they are.

Source: derived here, as part of this encoding of the arithmetic circuits of
Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 4). -/
def relabel {W : Type*} (f : V → W) (F : PreCircuit 𝔽 V) : PreCircuit 𝔽 W where
  leaves := F.leaves
  label l := match F.label l with
    | .var x => .var (f x)
    | .const a => .const a
  graph := F.graph

/-- **Occurrence of a variable.** A variable $x$ occurs in $F$ when some leaf of $F$ is labelled
$x$.

Source: derived here, as part of this encoding of the arithmetic circuits of
Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 4). -/
def Mentions (F : PreCircuit 𝔽 V) (x : V) : Prop :=
  ∃ l, F.label l = .var x

end PreCircuit

open PreCircuit

/-- **Equation.** A proof line $F = G$, stored as the pair $(F, G)$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
abbrev Equation (𝔽 : Type u) (V : Type v) : Type (max u v) :=
  PreCircuit 𝔽 V × PreCircuit 𝔽 V

variable {𝔽 : Type u} {V : Type v}

/-- **Axioms A1–A10.** For a semiring $\mathbb F$, the equations: A1 $F = G$ for presentations $F$
and $G$ of the same circuit, that is, $G$ is $F$ with its nodes renumbered; A2 $F + G = G + F$;
A3 $F + (G + H) = (F + G) + H$; A4 $F \cdot G = G \cdot F$;
A5 $F \cdot (G \cdot H) = (F \cdot G) \cdot H$; A6 $F \cdot (G + H) = F \cdot G + F \cdot H$;
A7 $F + 0 = F$; A8 $F \cdot 0 = 0$; A9 $F \cdot 1 = F$; and A10 $a = b + c$ and
$a' = b' \cdot c'$ for $a, b, c, a', b', c'$ in $\mathbb F$ with $a = b + c$ and $a' = b' c'$ in
$\mathbb F$. Here $0$, $1$ and each element of $\mathbb F$ stand for the circuit with a single
node labelled by that element, and $F + G$ and $F \cdot G$ are built from disjoint copies of $F$
and $G$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
inductive RingAxiom [Semiring 𝔽] : Equation 𝔽 V → Prop
  /-- A1: $F = G$ for presentations $F$ and $G$ of the same circuit. -/
  | a1 {F G : PreCircuit 𝔽 V} : F.Isomorphic G → RingAxiom (F, G)
  /-- A2: $F + G = G + F$. -/
  | a2 (F G : PreCircuit 𝔽 V) : RingAxiom (F + G, G + F)
  /-- A3: $F + (G + H) = (F + G) + H$. -/
  | a3 (F G H : PreCircuit 𝔽 V) : RingAxiom (F + (G + H), F + G + H)
  /-- A4: $F \cdot G = G \cdot F$. -/
  | a4 (F G : PreCircuit 𝔽 V) : RingAxiom (F * G, G * F)
  /-- A5: $F \cdot (G \cdot H) = (F \cdot G) \cdot H$. -/
  | a5 (F G H : PreCircuit 𝔽 V) : RingAxiom (F * (G * H), F * G * H)
  /-- A6: $F \cdot (G + H) = F \cdot G + F \cdot H$. -/
  | a6 (F G H : PreCircuit 𝔽 V) : RingAxiom (F * (G + H), F * G + F * H)
  /-- A7: $F + 0 = F$. -/
  | a7 (F : PreCircuit 𝔽 V) : RingAxiom (F + leaf (.const 0), F)
  /-- A8: $F \cdot 0 = 0$. -/
  | a8 (F : PreCircuit 𝔽 V) : RingAxiom (F * leaf (.const 0), leaf (.const 0))
  /-- A9: $F \cdot 1 = F$. -/
  | a9 (F : PreCircuit 𝔽 V) : RingAxiom (F * leaf (.const 1), F)
  /-- A10: $a = b + c$, for $a, b, c \in \mathbb F$ with $a = b + c$ in $\mathbb F$. -/
  | a10Add (a b c : 𝔽) : a = b + c →
      RingAxiom (leaf (.const a), leaf (.const b) + leaf (.const c))
  /-- A10: $a' = b' \cdot c'$, for $a', b', c' \in \mathbb F$ with $a' = b' c'$ in
  $\mathbb F$. -/
  | a10Mul (a' b' c' : 𝔽) : a' = b' * c' →
      RingAxiom (leaf (.const a'), leaf (.const b') * leaf (.const c'))

/-- **Rules R1–R4.** An equation is derived from a list of earlier equations by one of the following
rules: R1 from $F = G$ infer $G = F$; R2 from $F = G$ and $G = H$ infer $F = H$; R3 from
$F_1 = G_1$ and $F_2 = G_2$ infer $F_1 + F_2 = G_1 + G_2$; R4 from $F_1 = G_1$ and $F_2 = G_2$ infer
$F_1 \cdot F_2 = G_1 \cdot G_2$; each premise being one of the earlier equations.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
inductive RuleStep (earlier : List (Equation 𝔽 V)) : Equation 𝔽 V → Prop
  /-- R1: from $F = G$ infer $G = F$. -/
  | r1 {F G : PreCircuit 𝔽 V} : (F, G) ∈ earlier → RuleStep earlier (G, F)
  /-- R2: from $F = G$ and $G = H$ infer $F = H$. -/
  | r2 {F G H : PreCircuit 𝔽 V} : (F, G) ∈ earlier → (G, H) ∈ earlier → RuleStep earlier (F, H)
  /-- R3: from $F_1 = G_1$ and $F_2 = G_2$ infer $F_1 + F_2 = G_1 + G_2$. -/
  | r3 {F₁ G₁ F₂ G₂ : PreCircuit 𝔽 V} : (F₁, G₁) ∈ earlier → (F₂, G₂) ∈ earlier →
      RuleStep earlier (F₁ + F₂, G₁ + G₂)
  /-- R4: from $F_1 = G_1$ and $F_2 = G_2$ infer $F_1 \cdot F_2 = G_1 \cdot G_2$. -/
  | r4 {F₁ G₁ F₂ G₂ : PreCircuit 𝔽 V} : (F₁, G₁) ∈ earlier → (F₂, G₂) ∈ earlier →
      RuleStep earlier (F₁ * F₂, G₁ * G₂)

/-- **Axioms C1 and C2.** The equations C1 $F_1 \oplus F_2 = F_1 + F_2$ and
C2 $F_1 \otimes F_2 = F_1 \cdot F_2$: the left side is any pre-circuit whose output gate adds,
respectively multiplies, the outputs of the possibly shared subcircuits $F_1$ and $F_2$
(a shared sum or product, as defined above), and the right side uses disjoint copies of $F_1$
and $F_2$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
inductive CircuitAxiom : Equation 𝔽 V → Prop
  /-- C1: $F_1 \oplus F_2 = F_1 + F_2$. -/
  | c1 {H F₁ F₂ : PreCircuit 𝔽 V} : H.IsJoin .plus F₁ F₂ → CircuitAxiom (H, F₁ + F₂)
  /-- C2: $F_1 \otimes F_2 = F_1 \cdot F_2$. -/
  | c2 {H F₁ F₂ : PreCircuit 𝔽 V} : H.IsJoin .times F₁ F₂ → CircuitAxiom (H, F₁ * F₂)

/-- **$\mathbb P_f(\mathbb F)$ proof.** For a semiring $\mathbb F$, a sequence of equations
$F_1 = G_1, \dots, F_k = G_k$ between formulas in which each equation is an instance of an axiom
among A1–A10 or is derived, by a rule among R1–R4, from equations occurring earlier in the
sequence.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
def IsPfProof [Semiring 𝔽] (π : List (Equation 𝔽 V)) : Prop :=
  (∀ e ∈ π, e.1.IsFormula ∧ e.2.IsFormula) ∧
    ∀ (earlier later : List (Equation 𝔽 V)) (e : Equation 𝔽 V), π = earlier ++ e :: later →
      RingAxiom e ∨ RuleStep earlier e

/-- **$\mathbb P_c(\mathbb F)$ proof.** For a semiring $\mathbb F$, a sequence of equations
$F_1 = G_1, \dots, F_k = G_k$ between circuits in which each equation is an instance of an axiom
among A1–A10, C1 and C2 or is derived, by a rule among R1–R4, from equations occurring earlier
in the sequence.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
def IsPcProof [Semiring 𝔽] (π : List (Equation 𝔽 V)) : Prop :=
  (∀ e ∈ π, e.1.IsCircuit ∧ e.2.IsCircuit) ∧
    ∀ (earlier later : List (Equation 𝔽 V)) (e : Equation 𝔽 V), π = earlier ++ e :: later →
      RingAxiom e ∨ CircuitAxiom e ∨ RuleStep earlier e

/-- **Size of a proof.** The total size of the formulas, respectively circuits, occurring in
the proof: $\sum_{i \le k} (|F_i| + |G_i|)$ for the equations $F_i = G_i$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
def proofSize (π : List (Equation 𝔽 V)) : ℕ :=
  (π.map fun e => e.1.size + e.2.size).sum

/-- **Number of lines of a proof.** The number $k$ of equations in the proof.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
def numLines (π : List (Equation 𝔽 V)) : ℕ :=
  π.length

/-- **Depth of a proof.** The largest depth of any circuit in the proof:
$\max_{i \le k} \max(\operatorname{depth} F_i, \operatorname{depth} G_i)$, and $0$ for the empty
proof.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
noncomputable def proofDepth (π : List (Equation 𝔽 V)) : ℕ :=
  (π.map fun e => max e.1.depth e.2.depth).foldr max 0

/-- **$\mathbb P_f(\mathbb F)$ proof of an equation.** For a semiring $\mathbb F$, a
$\mathbb P_f(\mathbb F)$ proof of $F = G$ is a $\mathbb P_f(\mathbb F)$ proof whose last equation
is $F = G$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 5). -/
def IsPfProofOf [Semiring 𝔽] (π : List (Equation 𝔽 V)) (F G : PreCircuit 𝔽 V) : Prop :=
  IsPfProof π ∧ π.getLast? = some (F, G)

/-- **Provability in $\mathbb P_f(\mathbb F)$.** For a semiring $\mathbb F$,
$\mathbb P_f(\mathbb F)$ proves $F = G$ when some $\mathbb P_f(\mathbb F)$ proof has last equation
$F = G$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
def PfProves [Semiring 𝔽] (F G : PreCircuit 𝔽 V) : Prop :=
  ∃ π : List (Equation 𝔽 V), IsPfProofOf π F G

/-- **$\mathbb P_c(\mathbb F)$ proof of an equation.** For a semiring $\mathbb F$, a
$\mathbb P_c(\mathbb F)$ proof of $F = G$ is a $\mathbb P_c(\mathbb F)$ proof whose last equation
is $F = G$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 6). -/
def IsPcProofOf [Semiring 𝔽] (π : List (Equation 𝔽 V)) (F G : PreCircuit 𝔽 V) : Prop :=
  IsPcProof π ∧ π.getLast? = some (F, G)

/-- **Provability in $\mathbb P_c(\mathbb F)$.** For a semiring $\mathbb F$,
$\mathbb P_c(\mathbb F)$ proves $F = G$ when some $\mathbb P_c(\mathbb F)$ proof has last equation
$F = G$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
def PcProves [Semiring 𝔽] (F G : PreCircuit 𝔽 V) : Prop :=
  ∃ π : List (Equation 𝔽 V), IsPcProofOf π F G

/-- **Extension axiom.** Given a list of earlier equations, an extension axiom is an equation
$z_i = F_i$ whose left side is the single-node formula labelled by the extension variable $z_i$,
where $z_i$ occurs neither in $F_i$ nor in any of the earlier equations.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
def ExtensionAxiom (earlier : List (Equation 𝔽 (V ⊕ ℕ))) (e : Equation 𝔽 (V ⊕ ℕ)) : Prop :=
  ∃ (i : ℕ) (Fᵢ : PreCircuit 𝔽 (V ⊕ ℕ)), e = (leaf (.var (.inr i)), Fᵢ) ∧
    ¬ Fᵢ.Mentions (.inr i) ∧ ∀ e' ∈ earlier, ¬ e'.1.Mentions (.inr i) ∧ ¬ e'.2.Mentions (.inr i)

/-- **Extended $\mathbb P_f(\mathbb F)$ proof.** For a semiring $\mathbb F$, a
$\mathbb P_f(\mathbb F)$ proof over the variables $V$ and the extension variables $z_i$
($i \in \mathbb N$) that may also use extension axioms: a sequence of equations
between formulas in which each equation is an instance of an axiom among A1–A10, is an
extension axiom $z_i = F_i$ with $z_i$ occurring neither in $F_i$ nor in any earlier equation,
or is derived from earlier equations by a rule among R1–R4; and whose last equation contains
no extension variable.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, definitions
of the systems). -/
def IsExtPfProof [Semiring 𝔽] (π : List (Equation 𝔽 (V ⊕ ℕ))) : Prop :=
  (∀ e ∈ π, e.1.IsFormula ∧ e.2.IsFormula) ∧
    (∀ (earlier later : List (Equation 𝔽 (V ⊕ ℕ))) (e : Equation 𝔽 (V ⊕ ℕ)),
      π = earlier ++ e :: later → RingAxiom e ∨ RuleStep earlier e ∨ ExtensionAxiom earlier e) ∧
    ∀ e ∈ π.getLast?, ∀ i : ℕ, ¬ e.1.Mentions (.inr i) ∧ ¬ e.2.Mentions (.inr i)

/-- **Extended $\mathbb P_f(\mathbb F)$ proof of an equation.** For a semiring $\mathbb F$ and
pre-circuits $F, G$ with variables in $V$, an extended $\mathbb P_f(\mathbb F)$ proof of $F = G$
is an extended $\mathbb P_f(\mathbb F)$ proof whose last equation is $F = G$, with the variables
of $F$ and $G$ read among the variables $V \oplus \mathbb N$: each variable $x \in V$ of $F$ and
$G$ is renamed to its copy in $V \oplus \mathbb N$, which is not an extension variable.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1, p. 6);
reading the variables of $V$ among the variables $V \oplus \mathbb N$ is derived here. -/
def IsExtPfProofOf [Semiring 𝔽] (π : List (Equation 𝔽 (V ⊕ ℕ))) (F G : PreCircuit 𝔽 V) :
    Prop :=
  IsExtPfProof π ∧ π.getLast? = some (F.relabel Sum.inl, G.relabel Sum.inl)

end

end Cslib.Logic.ArithmeticProofSystems
