/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.PlaceTransitionNet
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# State machines, marked graphs and free-choice nets

Three classes of Petri nets, cut out by the shape of their arcs, for a marked place/transition
net $N$ (`Cslib.MarkedPlaceTransitionNet`):

* `IsStateMachine`: every transition has exactly one input place and exactly one output place;
* `IsMarkedGraph`: every place has exactly one input transition and exactly one output
  transition;
* `IsFreeChoice`: every place has at most one output transition, or is the only input place of
  each of its output transitions.

A marked graph is drawn as a directed graph whose nodes are its transitions and whose arcs are
its places, with the tokens of a marking on the arcs. `IsDirectedCircuit` describes the directed
circuits of this drawing, and `circuitTokens` counts the tokens on a circuit.

The classes and the circuits only ask which arcs exist. The initial marking and the arc weights
play no role, so the definitions do not require the net to be ordinary.
-/

@[expose] public section

namespace Cslib.MarkedPlaceTransitionNet

open PlaceTransitionNet

variable {P T : Type*} [Fintype P] [Fintype T] (N : MarkedPlaceTransitionNet P T)

/-- **State machine.** A Petri net $N$ is a state machine when every transition has exactly one
input place and exactly one output place. The definition does not require $N$ to be ordinary.

Source: as defined on the repository page [State machines, marked graphs and free-choice nets](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/ComputerScience/concurrent-systems-and-protocols/petri-nets/subclasses-of-petri-nets.md), which credits T. Murata, *Petri nets: Properties, analysis and applications* (Section VI-A, items 1)–3)) (not read; unverified). -/
def IsStateMachine : Prop :=
  ∀ t : T, (∃! p : P, Sum.inl p ∈ N.preset (.inr t)) ∧ ∃! p : P, Sum.inl p ∈ N.postset (.inr t)

/-- **Marked graph.** A Petri net $N$ is a marked graph when every place has exactly one input
transition and exactly one output transition. The definition does not require $N$ to be
ordinary.

Source: as defined on the repository page [State machines, marked graphs and free-choice nets](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/ComputerScience/concurrent-systems-and-protocols/petri-nets/subclasses-of-petri-nets.md), which credits T. Murata, *Petri nets: Properties, analysis and applications* (Section VI-A, items 1)–3)) and J. Esparza and M. Nielsen, *Decidability issues for Petri nets – a survey* (Section 2) (not read; unverified). -/
def IsMarkedGraph : Prop :=
  ∀ p : P, (∃! t : T, Sum.inr t ∈ N.preset (.inl p)) ∧ ∃! t : T, Sum.inr t ∈ N.postset (.inl p)

/-- **Free-choice net.** A Petri net $N$ is a free-choice net when every arc from a place is
either the only arc leaving that place or the only arc entering its transition. Equivalently,
every place $p$ satisfies $|p^\bullet| \le 1$ or ${}^\bullet(p^\bullet) = \{p\}$: a place with
two or more output transitions is the only input place of each of them. The definition does
not require $N$ to be ordinary.

Source: as defined on the repository page [State machines, marked graphs and free-choice nets](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/ComputerScience/concurrent-systems-and-protocols/petri-nets/subclasses-of-petri-nets.md), which credits T. Murata, *Petri nets: Properties, analysis and applications* (Section VI-A, items 1)–3)) and J. Esparza and M. Nielsen, *Decidability issues for Petri nets – a survey* (Section 2) (not read; unverified). -/
def IsFreeChoice : Prop :=
  ∀ p : P, (N.postset (.inl p)).Subsingleton ∨ ⋃ y ∈ N.postset (.inl p), N.preset y = {.inl p}

/-- **Directed circuit.** A marked graph is drawn as a directed graph whose nodes are its
transitions and whose arcs are its places, the place $p$ running from its input transition to
its output transition. A directed circuit of this drawing, of length $k \ge 1$, visits distinct
transitions $t_0, \dots, t_{k-1}$ along the places $c_0, \dots, c_{k-1}$: the place $c_j$ is an
output place of $t_j$ and an input place of $t_{j+1}$, with indices taken modulo $k$. The
condition is read the same way in any net; in a marked graph it says that $c_j$ is the arc from
$t_j$ to $t_{j+1}$ in the drawing. The `Fin k` circuit encoding is introduced here.

Source: as defined on the repository page [State machines, marked graphs and free-choice nets](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/ComputerScience/concurrent-systems-and-protocols/petri-nets/subclasses-of-petri-nets.md), which credits T. Murata, *Petri nets: Properties, analysis and applications* (Section VI-B, on the drawing of marked graphs as marked directed graphs) (not read; unverified). -/
def IsDirectedCircuit {k : ℕ} [NeZero k] (t : Fin k → T) (c : Fin k → P) : Prop :=
  Function.Injective t ∧
    ∀ j, Sum.inr (t j) ∈ N.preset (.inl (c j)) ∧ Sum.inl (c j) ∈ N.preset (.inr (t (j + 1)))

omit [Fintype P] [Fintype T] in
/-- **Tokens on a circuit.** The number $M(C)$ of tokens that the marking $M$ puts on the
places $c_0, \dots, c_{k-1}$ of a circuit $C$, the arcs of the circuit in the drawing of a
marked graph (`IsDirectedCircuit`), summed over the indices $j$. The sum over the `Fin k`
indices of a circuit is introduced here.

Source: as defined on the repository page [State machines, marked graphs and free-choice nets](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/ComputerScience/concurrent-systems-and-protocols/petri-nets/subclasses-of-petri-nets.md), which credits T. Murata, *Petri nets: Properties, analysis and applications* (Section VI-B, on the drawing of marked graphs as marked directed graphs) (not read; unverified). -/
def circuitTokens {k : ℕ} (M : Marking P) (c : Fin k → P) : ℕ :=
  ∑ j, M (c j)

end Cslib.MarkedPlaceTransitionNet
