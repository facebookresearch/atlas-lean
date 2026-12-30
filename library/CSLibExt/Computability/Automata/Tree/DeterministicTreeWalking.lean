/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Tree.BottomUp
public import Mathlib.Logic.Relation
public import Mathlib.Order.Lattice.Nat

/-!
# Deterministic tree-walking automata

A deterministic tree-walking automaton reads a finite ranked tree by moving from node to node. In
each step it applies the transition map of the label of the current node to its state and to the
position of the node, the root or the number of the node among its siblings, and then accepts,
rejects, or passes to a new state and moves to the parent or to a child of the node.

Trees are the ground terms over the function symbols of a first-order language `L`, as for
bottom-up tree automata. A node is given by its address, the list of the child indices on the
path from the root, which start at `0`.

## Main definitions

* `maxArity L`: the largest arity of a function symbol of `L`.
* `TreeWalkingAction Q n`: accept, reject, move to the parent, or move to one of `n` children.
* `DeterministicTreeWalkingAutomaton L Q`: the automata, with an initial state and a transition
  map for each symbol.
* `DeterministicTreeWalkingAutomaton.subtreeAt`, `DeterministicTreeWalkingAutomaton.position`:
  the subtree at an address and the position of the node at an address.
* `DeterministicTreeWalkingAutomaton.Next`, `DeterministicTreeWalkingAutomaton.AcceptsAt`,
  `DeterministicTreeWalkingAutomaton.language`: one step of the run, an accepting configuration
  and the recognized tree language.

## References

* [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
  deterministic tree-walking automaton* (§2)][bojanczyk2017undecidable]
-/

public section

namespace Cslib.Automata

open FirstOrder
open Unification.FirstOrderTerms (Symbol)

/-- **Largest arity of a ranked alphabet.** The supremum $m$ of the arities of the function
symbols of `L` when these arities are bounded, and `0` otherwise (`sSup` in `ℕ`): the largest
arity of a symbol when `L` has finitely many function symbols and at least one, and `0` when it
has none.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (§2, maxarity, p. 3)][bojanczyk2017undecidable]. -/
noncomputable def maxArity (L : Language) : ℕ :=
  sSup (Set.range fun f : Symbol L => f.1)

/-- **Arities are at most the largest arity.** When `L` has finitely many function symbols, the
arity `n` of every function symbol of `L` is at most `maxArity L`.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (§2, maxarity, p. 3)][bojanczyk2017undecidable]. -/
theorem le_maxArity {L : Language} [Finite (Symbol L)] {n : ℕ} (f : L.Functions n) :
    n ≤ maxArity L :=
  le_csSup (Set.finite_range _).bddAbove ⟨⟨n, f⟩, rfl⟩

/-- **Action of a tree-walking automaton.** What a deterministic tree-walking automaton does at a
node with `n` children: accept the tree, reject it, or pass to a state of `Q` and move to the
parent of the node or to one of its `n` children. -/
inductive TreeWalkingAction (Q : Type*) (n : ℕ) where
  /-- Accept the tree. -/
  | accept
  /-- Reject the tree. -/
  | reject
  /-- Pass to the state `q` and move to the parent of the current node. -/
  | up (q : Q)
  /-- Pass to the state `q` and move to the child `i` of the current node (children are numbered
  from `0`). -/
  | down (q : Q) (i : Fin n)

/-- **Deterministic tree-walking automaton.** A deterministic tree-walking automaton over the
finite ranked alphabet $\Sigma$ of function symbols of `L` consists of a finite set `Q` of states,
an initial state $q_0$ and, for every symbol $a$ of arity $n$, a transition map
$\delta_a : Q \times \{\mathrm{root}, 1, \ldots, m\} \to
(Q \times \{\mathrm{parent}, 1, \ldots, n\}) \cup \{\mathrm{accept}, \mathrm{reject}\}$,
where $m$ is the largest arity of a symbol (`maxArity L`). Here the positions are `none` for the
root and `some i` for the child `i`, numbered from `0`, so that `some i` stands for $i + 1$; the
results are the `TreeWalkingAction`s.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (§2, deterministic tree-walking automata,
p. 3)][bojanczyk2017undecidable]. -/
structure DeterministicTreeWalkingAutomaton (L : Language) (Q : Type*) [Finite (Symbol L)]
    [Finite Q] where
  /-- The initial state $q_0$. -/
  init : Q
  /-- The transition map $\delta_a$ of each symbol `a` of arity `n`: from a state and the
  position of the current node, `none` for the root and `some i` for the child `i`, to an
  action. -/
  transition : ∀ {n : ℕ}, L.Functions n → Q → Option (Fin (maxArity L)) → TreeWalkingAction Q n

namespace DeterministicTreeWalkingAutomaton

variable {L : Language} {Q : Type*}

/-- **Subtree at an address.** The subtree of the ground term `t` at the address `p`, the list of
the child indices on the path from the root (numbered from `0`), or `none` when `p` is not the
address of a node of `t`.

Source: introduced here, for the nodes of the trees of [M. Bojańczyk, *It is undecidable if two
regular tree languages can be separated by a deterministic tree-walking automaton* (§2,
p. 2)][bojanczyk2017undecidable]. -/
def subtreeAt : L.Term Empty → List ℕ → Option (L.Term Empty)
  | t, [] => some t
  | .var x, _ :: _ => x.elim
  | .func (l := n) _ ts, i :: p => if h : i < n then subtreeAt (ts ⟨i, h⟩) p else none

/-- **Position of a node.** The position of the node at the address `p` that a transition map
reads: `none` (the root) when `p` is empty, and `some i` when the last index of `p` is `i`, the
node being the child `i` of its parent, provided that `i` is below `maxArity L`; `none` also
when it is not.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (§2, the child number of a node,
p. 3)][bojanczyk2017undecidable]. -/
noncomputable def position (p : List ℕ) : Option (Fin (maxArity L)) :=
  match p.getLast? with
  | none => none
  | some i => if h : i < maxArity L then some ⟨i, h⟩ else none

section Runs

variable [Finite (Symbol L)] [Finite Q]

/-- **One step of a run.** On the ground term `t`, the configuration $(q', p')$ follows the
configuration $(q, p)$ of a state and the address of a node, labeled by a symbol $a$, when the
transition map $\delta_a$ at $q$ and the position of the node either passes to $q'$ and moves to
the parent of the node, the node then not being the root, with $p'$ the address of the parent, or
passes to $q'$ and moves to the child `i`, with $p' = p\,i$.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (§2, configurations and runs,
p. 3)][bojanczyk2017undecidable]. -/
def Next (A : DeterministicTreeWalkingAutomaton L Q) (t : L.Term Empty) (c c' : Q × List ℕ) :
    Prop :=
  ∃ (n : ℕ) (a : L.Functions n) (ts : Fin n → L.Term Empty), subtreeAt t c.2 = some (.func a ts) ∧
    ((A.transition a c.1 (position c.2) = .up c'.1 ∧ c.2 ≠ [] ∧ c'.2 = c.2.dropLast) ∨
      ∃ i : Fin n, A.transition a c.1 (position c.2) = .down c'.1 i ∧ c'.2 = c.2 ++ [i.val])

/-- **Accepting configuration.** On the ground term `t`, the configuration $(q, p)$ accepts when
`p` is the address of a node, labeled by a symbol $a$, and the transition map $\delta_a$ at $q$ and
the position of the node is `accept`.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (§2, p. 3)][bojanczyk2017undecidable]. -/
def AcceptsAt (A : DeterministicTreeWalkingAutomaton L Q) (t : L.Term Empty) (c : Q × List ℕ) :
    Prop :=
  ∃ (n : ℕ) (a : L.Functions n) (ts : Fin n → L.Term Empty), subtreeAt t c.2 = some (.func a ts) ∧
    A.transition a c.1 (position c.2) = .accept

/-- **Recognized tree language.** The trees `t` that the automaton `A` accepts: its run, started
in the initial state $q_0$ at the root, reaches a configuration that accepts. A run that moves to
the parent of the root, rejects, or never accepts does not accept.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (§2, p. 3)][bojanczyk2017undecidable]. -/
def language (A : DeterministicTreeWalkingAutomaton L Q) : Set (L.Term Empty) :=
  {t | ∃ c, Relation.ReflTransGen (A.Next t) (A.init, []) c ∧ A.AcceptsAt t c}

end Runs

/-- **The subtree at the empty address.** The subtree of `t` at the empty address is `t`.

Source: introduced here. -/
theorem subtreeAt_nil (t : L.Term Empty) : subtreeAt t [] = some t := by
  rw [subtreeAt]

/-- **The subtree at a child's address.** The subtree of $a(t_0, \ldots, t_{n-1})$ at the address
$i\,p$ is the subtree of $t_i$ at `p` when $i < n$, and `none` otherwise.

Source: introduced here. -/
theorem subtreeAt_func_cons {n : ℕ} (a : L.Functions n) (ts : Fin n → L.Term Empty) (i : ℕ)
    (p : List ℕ) :
    subtreeAt (.func a ts) (i :: p) = if h : i < n then subtreeAt (ts ⟨i, h⟩) p else none := by
  rw [subtreeAt]

/-- **The position of the root.** The empty address is at the root.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (§2, p. 3)][bojanczyk2017undecidable]. -/
theorem position_nil : position (L := L) [] = none := by
  simp [position]

/-- **The position of a child.** The node at the address $p\,i$ with $i$ below `maxArity L` is the
child `i` of its parent.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (§2, p. 3)][bojanczyk2017undecidable]. -/
theorem position_append_singleton (p : List ℕ) {i : ℕ} (h : i < maxArity L) :
    position (L := L) (p ++ [i]) = some ⟨i, h⟩ := by
  simp [position, h]

section Runs

variable [Finite (Symbol L)] [Finite Q]

/-- **Unfolding one step of a run.** The definition of `Next`, unfolded.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (§2, p. 3)][bojanczyk2017undecidable]. -/
theorem next_iff (A : DeterministicTreeWalkingAutomaton L Q) (t : L.Term Empty)
    (c c' : Q × List ℕ) :
    A.Next t c c' ↔ ∃ (n : ℕ) (a : L.Functions n) (ts : Fin n → L.Term Empty),
      subtreeAt t c.2 = some (.func a ts) ∧
        ((A.transition a c.1 (position c.2) = .up c'.1 ∧ c.2 ≠ [] ∧ c'.2 = c.2.dropLast) ∨
          ∃ i : Fin n, A.transition a c.1 (position c.2) = .down c'.1 i ∧
            c'.2 = c.2 ++ [i.val]) :=
  Iff.rfl

/-- **Unfolding accepting configurations.** The definition of `AcceptsAt`, unfolded.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (§2, p. 3)][bojanczyk2017undecidable]. -/
theorem acceptsAt_iff (A : DeterministicTreeWalkingAutomaton L Q) (t : L.Term Empty)
    (c : Q × List ℕ) :
    A.AcceptsAt t c ↔ ∃ (n : ℕ) (a : L.Functions n) (ts : Fin n → L.Term Empty),
      subtreeAt t c.2 = some (.func a ts) ∧ A.transition a c.1 (position c.2) = .accept :=
  Iff.rfl

/-- **Unfolding the recognized language.** A tree `t` lies in the language of `A` exactly when a
configuration that accepts is reachable by steps of the run from the initial state $q_0$ at the
root.

Source: [M. Bojańczyk, *It is undecidable if two regular tree languages can be separated by a
deterministic tree-walking automaton* (§2, p. 3)][bojanczyk2017undecidable]. -/
theorem mem_language_iff (A : DeterministicTreeWalkingAutomaton L Q) (t : L.Term Empty) :
    t ∈ A.language ↔
      ∃ c, Relation.ReflTransGen (A.Next t) (A.init, []) c ∧ A.AcceptsAt t c :=
  Iff.rfl

end Runs

end DeterministicTreeWalkingAutomaton

end Cslib.Automata
