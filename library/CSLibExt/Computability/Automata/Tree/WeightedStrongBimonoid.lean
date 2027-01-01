/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Tree.BottomUp
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Fintype.Pi

/-!
# Weighted tree automata over strong bimonoids

A weighted tree automaton over a strong bimonoid assigns to each tree a weight computed bottom-up
from transition weights. Strong bimonoids are like semirings but without distributivity, so the
initial algebra semantics and the run semantics of a weighted tree automaton can differ.

Trees over a ranked alphabet are the ground terms `L.Term Empty` of a first-order language `L`,
whose function symbols of arity `k` are the symbols of rank `k`; as for
`Cslib.Automata.BottomUpTreeAutomaton`, there are finitely many of them
(`Cslib.Unification.FirstOrderTerms.Symbol L` is finite).

## Main definitions

* `Cslib.Automata.StrongBimonoid`: strong bimonoids.
* `Cslib.Automata.StrongBimonoid.IsComputable`: computable strong bimonoids.
* `Cslib.Automata.WeightedTreeAutomaton`: weighted tree automata.
* `Cslib.Automata.WeightedTreeAutomaton.IsBottomUpDeterministic`: bottom-up deterministic weighted
  tree automata.
* `Cslib.Automata.WeightedTreeAutomaton.IsCrispDeterministic`: crisp-deterministic weighted tree
  automata.
* `Cslib.Automata.WeightedTreeAutomaton.vectorAlgebraOp`: the operations of the vector algebra.
* `Cslib.Automata.WeightedTreeAutomaton.vectorAlgebraHom`: the homomorphism from the term algebra
  to the vector algebra.
* `Cslib.Automata.WeightedTreeAutomaton.initialAlgebraSemantics`: the initial algebra semantics.
* `Cslib.Automata.WeightedTreeAutomaton.IEquivalent`: i-equivalence.
* `Cslib.Automata.WeightedTreeAutomaton.runSemantics`: the run semantics.
-/

public section

namespace Cslib.Automata

open FirstOrder
open Unification.FirstOrderTerms (Symbol)

universe u

/-- **Strong bimonoid.** A strong bimonoid is an algebra
$(B, \oplus, \otimes, \mathbb{0}, \mathbb{1})$ such that $(B, \oplus, \mathbb{0})$ is a commutative
monoid, $(B, \otimes, \mathbb{1})$ is a monoid, $\mathbb{0} \ne \mathbb{1}$, and
$b \otimes \mathbb{0} = \mathbb{0} \otimes b = \mathbb{0}$ for all $b \in B$. Here $\oplus$ is
written `+` and $\otimes$ is written `*`. Unlike a semiring, a strong bimonoid need not be
distributive.

Source: [Z. Fülöp, D. Kószó and H. Vogler, *Crisp-determinization of weighted tree automata over
strong bimonoids* (Section 2.3, numbered as in arXiv:1912.02660v3)][fulop2021crisp]
(not read; unverified). -/
class StrongBimonoid (B : Type u) extends AddCommMonoid B, MonoidWithZero B where
  /-- The constants $\mathbb{0}$ and $\mathbb{1}$ are distinct. -/
  zero_ne_one : (0 : B) ≠ 1

/-- **Computable strong bimonoid.** A strong bimonoid $B$ is computable if $B$ is a recursive set
and $\oplus$ and $\otimes$ are computable. Here $B$ comes with an encoding into the natural numbers,
`Primcodable B`, whose decoding is primitive recursive, and $\oplus$ and $\otimes$ are computable
in the sense of Mathlib's `Computable₂` for that encoding. A strong bimonoid presented by another
recursive coding is used through a recoding into such an encoding: `Primcodable` asks the decoding
of codes to be primitive recursive, which is stronger than recursive membership for a prescribed
coding.

Source: introduced here for a strong bimonoid given with the encoding `Primcodable B`;
[Z. Fülöp, D. Kószó and H. Vogler, *Crisp-determinization of weighted tree automata over strong
bimonoids* (Section 8, numbered as in arXiv:1912.02660v3)][fulop2021crisp] define it for a
recursive set $B$ (not read; unverified). -/
def StrongBimonoid.IsComputable (B : Type u) [StrongBimonoid B] [Primcodable B] : Prop :=
  Computable₂ (fun a b : B ↦ a + b) ∧ Computable₂ (fun a b : B ↦ a * b)

/-- **Weighted tree automaton.** Let $\Sigma$ be a ranked alphabet, here the function symbols of
a first-order language `L`, with $\Sigma^{(k)}$ its symbols of rank $k$, and let $T_\Sigma$ be the
set of trees over $\Sigma$, here the ground terms `L.Term Empty`. A $(\Sigma, B)$-weighted tree
automaton $\mathcal{A} = (Q, \delta, F)$ over a strong bimonoid $B$, where the ranked alphabet
$\Sigma$ is a finite set of symbols, has a finite nonempty set $Q$ of states, transition maps
$\delta_k \colon Q^k \times \Sigma^{(k)} \times Q \to B$, written `transition qs σ q` for the
child states `qs`, the symbol `σ` and the parent state `q`, and a root weight vector
$F \colon Q \to B$, written `rootWeight`. The fields use neither the laws of $B$, nor that the
symbols and the states are finitely many, nor that there is a state.

Source: [Z. Fülöp, D. Kószó and H. Vogler, *Crisp-determinization of weighted tree automata over
strong bimonoids* (Section 3.1, numbered as in arXiv:1912.02660v3)][fulop2021crisp]
(not read; unverified). -/
structure WeightedTreeAutomaton (L : Language) (B : Type*) (Q : Type*) [StrongBimonoid B]
    [Finite (Symbol L)] [Finite Q] [Nonempty Q] where
  /-- The transition weight $\delta_k(q_1 \cdots q_k, \sigma, q)$ of the child states
  $q_1, \dots, q_k$, the symbol $\sigma$ of rank $k$ and the parent state $q$. -/
  transition : ∀ {k : ℕ}, (Fin k → Q) → L.Functions k → Q → B
  /-- The root weight $F_q$ of each state $q$. -/
  rootWeight : Q → B

namespace WeightedTreeAutomaton

variable {L : Language} {B : Type*} {Q : Type*} [StrongBimonoid B] [Finite (Symbol L)] [Finite Q]
  [Nonempty Q]

/-- **Bottom-up deterministic weighted tree automaton.** A weighted tree automaton $\mathcal{A}$ is
bottom-up deterministic if for all $k$, $\sigma \in \Sigma^{(k)}$ and $q_1, \dots, q_k \in Q$ at
most one $q \in Q$ has $\delta_k(q_1 \cdots q_k, \sigma, q) \ne \mathbb{0}$. On the relation of
nonzero transition weights this is the determinism of an unweighted bottom-up tree automaton,
`Cslib.Automata.BottomUpTreeAutomaton.Deterministic`: at most one parent state for each symbol and
each tuple of child states.

Source: [Z. Fülöp, D. Kószó and H. Vogler, *Crisp-determinization of weighted tree automata over
strong bimonoids* (Section 3.1, numbered as in arXiv:1912.02660v3)][fulop2021crisp]
(not read; unverified). -/
def IsBottomUpDeterministic (A : WeightedTreeAutomaton L B Q) : Prop :=
  ∀ ⦃k : ℕ⦄ (qs : Fin k → Q) (σ : L.Functions k) ⦃q q' : Q⦄,
    A.transition qs σ q ≠ 0 → A.transition qs σ q' ≠ 0 → q = q'

/-- **Crisp-deterministic weighted tree automaton.** A weighted tree automaton $\mathcal{A}$ is
crisp-deterministic if it is bottom-up deterministic and moreover, for all $k$,
$\sigma \in \Sigma^{(k)}$ and $q_1, \dots, q_k \in Q$, exactly one $q \in Q$ has
$\delta_k(q_1 \cdots q_k, \sigma, q) = \mathbb{1}$ and all other values
$\delta_k(q_1 \cdots q_k, \sigma, q')$ are $\mathbb{0}$.

Source: [Z. Fülöp, D. Kószó and H. Vogler, *Crisp-determinization of weighted tree automata over
strong bimonoids* (Section 3.1, numbered as in arXiv:1912.02660v3)][fulop2021crisp]
(not read; unverified). -/
def IsCrispDeterministic (A : WeightedTreeAutomaton L B Q) : Prop :=
  A.IsBottomUpDeterministic ∧
    ∀ ⦃k : ℕ⦄ (qs : Fin k → Q) (σ : L.Functions k),
      ∃! q, A.transition qs σ q = 1 ∧ ∀ q', q' ≠ q → A.transition qs σ q' = 0

/-- **Vector algebra.** The vector algebra of a weighted tree automaton $\mathcal{A}$ over a strong
bimonoid $B$ with a finite set $Q$ of states has carrier $B^Q$, and each $\sigma \in \Sigma^{(k)}$
acts on $v_1, \dots, v_k \in B^Q$ by

$$\delta_{\mathcal{A}}(\sigma)(v_1, \dots, v_k)_q = \bigoplus_{q_1, \dots, q_k \in Q}
\Bigl(\bigotimes_{i=1}^{k} (v_i)_{q_i}\Bigr) \otimes \delta_k(q_1 \cdots q_k, \sigma, q),$$

the product over $i$ taken in the order $i = 1, \dots, k$.

Source: [Z. Fülöp, D. Kószó and H. Vogler, *Crisp-determinization of weighted tree automata over
strong bimonoids* (Section 3.1, numbered as in arXiv:1912.02660v3)][fulop2021crisp]
(not read; unverified). -/
def vectorAlgebraOp [Fintype Q] (A : WeightedTreeAutomaton L B Q) {k : ℕ}
    (σ : L.Functions k) (v : Fin k → Q → B) (q : Q) : B :=
  ∑ qs : Fin k → Q, (List.ofFn fun i ↦ v i (qs i)).prod * A.transition qs σ q

/-- **Homomorphism from the term algebra.** For a weighted tree automaton $\mathcal{A}$ over a
strong bimonoid $B$ with a finite set $Q$ of states, $h_{\mathcal{A}} \colon T_\Sigma \to B^Q$ is
the homomorphism from the term algebra to the vector algebra of $\mathcal{A}$:

$$h_{\mathcal{A}}(\sigma(\xi_1, \dots, \xi_k)) =
\delta_{\mathcal{A}}(\sigma)(h_{\mathcal{A}}(\xi_1), \dots, h_{\mathcal{A}}(\xi_k)),$$

defined by recursion on trees.

Source: [Z. Fülöp, D. Kószó and H. Vogler, *Crisp-determinization of weighted tree automata over
strong bimonoids* (Section 3.1, numbered as in arXiv:1912.02660v3)][fulop2021crisp]
(not read; unverified). -/
def vectorAlgebraHom [Fintype Q] (A : WeightedTreeAutomaton L B Q) :
    L.Term Empty → Q → B
  | .var x => nomatch x
  | .func σ ts => A.vectorAlgebraOp σ fun i ↦ A.vectorAlgebraHom (ts i)

/-- **Initial algebra semantics.** The initial algebra semantics of a weighted tree automaton
$\mathcal{A}$ over a strong bimonoid $B$ with a finite set $Q$ of states assigns to each tree
$\xi \in T_\Sigma$ the weight

$$[\![\mathcal{A}]\!]^{\mathrm{i}}(\xi) = \bigoplus_{q \in Q} h_{\mathcal{A}}(\xi)_q \otimes F_q.$$

Source: [Z. Fülöp, D. Kószó and H. Vogler, *Crisp-determinization of weighted tree automata over
strong bimonoids* (Section 3.1, numbered as in arXiv:1912.02660v3)][fulop2021crisp]
(not read; unverified). -/
def initialAlgebraSemantics [Fintype Q] (A : WeightedTreeAutomaton L B Q)
    (ξ : L.Term Empty) : B :=
  ∑ q, A.vectorAlgebraHom ξ q * A.rootWeight q

/-- **i-equivalence.** Two weighted tree automata over the same ranked alphabet and the same strong
bimonoid, each with a finite set of states, are i-equivalent if their initial algebra semantics
coincide.

Source: [Z. Fülöp, D. Kószó and H. Vogler, *Crisp-determinization of weighted tree automata over
strong bimonoids* (Section 3.1, numbered as in arXiv:1912.02660v3)][fulop2021crisp]
(not read; unverified). -/
def IEquivalent {Q' : Type*} [Finite Q'] [Nonempty Q'] [Fintype Q] [Fintype Q']
    (A : WeightedTreeAutomaton L B Q) (A' : WeightedTreeAutomaton L B Q') : Prop :=
  A.initialAlgebraSemantics = A'.initialAlgebraSemantics

/-- The weight of a run: at each node, the product of the weights of the runs on its children, in
order, followed by the transition weight at the node. -/
private def runWeight (A : WeightedTreeAutomaton L B Q) :
    (ξ : L.Term Empty) → (GroundTreePosition ξ → Q) → B
  | .var x, _ => nomatch x
  | .func σ ts, ρ =>
    (List.ofFn fun i ↦ A.runWeight (ts i) fun p ↦ ρ (.child i p)).prod *
      A.transition (fun i ↦ ρ (.child i .root)) σ (ρ .root)

/-- **Run semantics.** The run semantics $[\![\mathcal{A}]\!]^{\mathrm{r}}$ of a weighted tree
automaton $\mathcal{A}$ over a strong bimonoid $B$ sums, over all runs of $\mathcal{A}$ on a tree
$\xi$, the products of the transition weights along the run times the root weight. A run on $\xi$
labels every position of $\xi$ (`Cslib.Automata.GroundTreePosition`) with a state. The transition
weights of a run are multiplied bottom-up: at each node, the product of the weights of the runs on
its children, in order, is followed by the transition weight $\delta_k(q_1 \cdots q_k, \sigma, q)$
at the node, where $\sigma$ is its symbol, $q$ its label and $q_1, \dots, q_k$ the labels of its
children; the weight of the root's run is multiplied by the root weight $F_q$ of the root's label.
The sum is Mathlib's `finsum`, here over the finitely many runs, since $Q$ is finite. The order
of the products is fixed here.

Source: [Z. Fülöp, D. Kószó and H. Vogler, *Crisp-determinization of weighted tree automata over
strong bimonoids* (Section 3.1, numbered as in arXiv:1912.02660v3)][fulop2021crisp]
(not read; unverified). -/
noncomputable def runSemantics (A : WeightedTreeAutomaton L B Q)
    (ξ : L.Term Empty) : B :=
  ∑ᶠ ρ : GroundTreePosition ξ → Q, A.runWeight ξ ρ * A.rootWeight (ρ .root)

end WeightedTreeAutomaton

end Cslib.Automata
