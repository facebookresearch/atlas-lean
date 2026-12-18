/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.UndirectedDepthFirstSearch
public import Mathlib.Data.Finset.Insert

/-!
# Tarjan's biconnectivity algorithm

Tarjan's biconnectivity algorithm for an undirected graph given by an adjacency structure
(Tarjan 1972, §3, the procedure BICONNECT): a depth-first search that also computes the values
$\mathrm{LOWPT}(v)$, keeps a stack of edges and, each time it returns from a tree arc $v \to w$
with $\mathrm{LOWPT}(w) \ge \mathrm{NUMBER}(v)$, pops a new component off the stack. The
procedure is written as a big-step relation between states, in the style of
`Cslib.Algorithms.Lean.UndirectedDepthFirstSearch`.

* `State`: the numbering (`0` for a vertex not yet numbered), the values `LOWPT`, the counter,
  the edge stack (its top first) and the list of components, in the order in which they are
  started.
* `State.closeComponent`: the step that starts a new component after the call for a tree arc
  `v → w`, pops the edges above it and adds them to the component.
* `Call` and `Scan`: the call `BICONNECT(v, u)` and the scan of an adjacency list inside it;
  `none` stands for the father `0` of a call made by the outer loop.
* `Loop`: the outer loop over the vertices, calling `BICONNECT(w, 0)` on each vertex `w` not yet
  numbered.
* `IsOutput G adj C`: `adj` is an adjacency structure of the simple graph `G`, and the algorithm
  run on `adj` outputs the list of components `C`.

The source calls each output component a biconnected component (§3, pp. 151–153)
(not read; unverified).

## References

* [R. E. Tarjan, *Depth-first search and linear graph algorithms*, SIAM Journal on Computing
  1(2) (1972), 146–160 (§2, Definition 1, p. 147; §3, the procedure BICONNECT,
  pp. 151–153)][tarjan1972depth] (not read; unverified)
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Biconnectivity

universe u

open UndirectedDepthFirstSearch

/-- **State of the biconnectivity algorithm.** Let $V$ be a set. A state of the biconnectivity
algorithm on $V$ consists of five components:
* a numbering $\mathrm{NUMBER}$, which assigns a natural number to each vertex, the value $0$
  standing for a vertex that has not been numbered;
* a function $\mathrm{LOWPT}$, which assigns a natural number to each vertex;
* a counter $i$, a natural number;
* a stack of edges, a finite list of ordered pairs of vertices whose first entry is the top of
  the stack;
* a list of components, each a finite set of ordered pairs of vertices, in the order in which
  they were started.

A state imposes no condition relating its components.

Source: derived here, after [R. E. Tarjan, *Depth-first search and linear graph algorithms*,
SIAM Journal on Computing 1(2) (1972), 146–160 (§3, the procedure BICONNECT,
pp. 151–153)][tarjan1972depth] (not read; unverified); the value $0$ for an unnumbered vertex and
the representation of the stack and of the components are this definition's conventions. -/
structure State (V : Type u) where
  /-- The numbering; `0` stands for a vertex not yet numbered. -/
  number : V → ℕ
  /-- The values `LOWPT`. -/
  lowpt : V → ℕ
  /-- The counter `i`. -/
  counter : ℕ
  /-- The edge stack, its top first. -/
  stack : List (V × V)
  /-- The components, in the order in which they were started. -/
  components : List (Finset (V × V))

/-- **Closing a component.** Let $V$ be a set with decidable equality, let $\sigma$ be a state of
the biconnectivity algorithm on $V$, with numbering $\mathrm{NUMBER}$, and let $v, w \in V$.
Closing a component at the tree arc $v \to w$ in $\sigma$ gives the state obtained from $\sigma$
as follows. Write the stack of $\sigma$, from its top, as $e_1, \dots, e_m$, and let $k$ be the
largest number with $k \le m$ such that $\mathrm{NUMBER}(x_j) \ge \mathrm{NUMBER}(w)$ for every
$j \le k$, where $e_j = (x_j, y_j)$. The edges $e_1, \dots, e_k$ are popped, and so is the next
entry $e_{k+1}$ if $k < m$; the new component is the set $\{e_1, \dots, e_k, (v, w)\}$, added at
the end of the list of components. The numbering, $\mathrm{LOWPT}$ and the counter are
unchanged.

That is, while the top edge $(x, y)$ of the stack has $\mathrm{NUMBER}(x) \ge \mathrm{NUMBER}(w)$,
the step pops it and adds it to the new component; it then pops one more entry and adds
$(v, w)$ to the new component.

Source: derived here, after [R. E. Tarjan, *Depth-first search and linear graph algorithms*,
SIAM Journal on Computing 1(2) (1972), 146–160 (§3, the procedure BICONNECT,
pp. 151–153)][tarjan1972depth] (not read; unverified). The source's last step pops $(v, w)$
from the stack and adds it to the component (§3, pp. 151–153) (not read; unverified); popping
the top entry, whatever it is, while adding $(v, w)$ is this definition's convention. -/
def State.closeComponent {V : Type u} [DecidableEq V] (σ : State V) (v w : V) : State V :=
  { σ with
    stack := (σ.stack.dropWhile fun e => σ.number w ≤ σ.number e.1).tail
    components := σ.components ++
      [insert (v, w) (σ.stack.takeWhile fun e => σ.number w ≤ σ.number e.1).toFinset] }

mutual

/-- **A call of the procedure BICONNECT.** Let $V$ be a set with decidable equality and let $A$
be a directed adjacency graph on $V$, with adjacency list $A(x)$ for each $x \in V$. Let $v \in V$,
let $u$, the father of $v$ in the call, be either a vertex of $V$ or the value $0$, which stands
for no vertex, and let $\sigma$ and $\tau$ be states of the biconnectivity algorithm on $V$. The
call $\mathrm{BICONNECT}(v, u)$ started in $\sigma$ returns in $\tau$ when the scan of the whole
list $A(v)$ by the call $\mathrm{BICONNECT}(v, u)$, started in the state obtained from $\sigma$ by
setting the counter, $\mathrm{NUMBER}(v)$ and $\mathrm{LOWPT}(v)$ all to $i + 1$, where $i$ is the
counter of $\sigma$, ends in $\tau$. The calls and the scans are the least relations closed under
this rule and the four rules of the scan.

Source: derived here, after [R. E. Tarjan, *Depth-first search and linear graph algorithms*,
SIAM Journal on Computing 1(2) (1972), 146–160 (§3, the procedure BICONNECT,
pp. 151–153)][tarjan1972depth] (not read; unverified). -/
inductive Call {V : Type u} [DecidableEq V] (adj : DirectedAdjacency V) :
    V → Option V → State V → State V → Prop
  | intro {v : V} {u : Option V} {σ τ : State V}
      (scan : Scan adj v u (adj.adjacency v)
        { σ with
          number := Function.update σ.number v (σ.counter + 1)
          lowpt := Function.update σ.lowpt v (σ.counter + 1)
          counter := σ.counter + 1 } τ) :
      Call adj v u σ τ

/-- **Scan of an adjacency list in a call of BICONNECT.** Let $V$ be a set with decidable
equality and let $A$ be a directed adjacency graph on $V$. Let $v \in V$, let $u$ be either a
vertex of $V$ or the value $0$, which stands for no vertex and counts as different from every
vertex, let $L$ be a finite list of vertices, and let $\sigma$ and $\tau$ be states of the
biconnectivity algorithm on $V$. The scan of $L$ by the call $\mathrm{BICONNECT}(v, u)$ started in
$\sigma$ ends in $\tau$ when this follows by finitely many applications of the following four
rules and of the rule for calls, in which $\mathrm{NUMBER}$ and $\mathrm{LOWPT}$ are read in the
state at hand.
* The scan of the empty list started in $\sigma$ ends in $\sigma$.
* If $L$ has first entry $w$ and remaining list $L'$, $\mathrm{NUMBER}(w) = 0$ in $\sigma$, the
  call $\mathrm{BICONNECT}(w, v)$ started in the state obtained from $\sigma$ by pushing $(v, w)$
  on the stack returns in a state $\rho$, $\rho'$ is the state obtained from $\rho$ by setting
  $\mathrm{LOWPT}(v)$ to $\min(\mathrm{LOWPT}(v), \mathrm{LOWPT}(w))$, $\rho''$ is the state
  obtained by closing a component (`State.closeComponent`) at the tree arc $v \to w$ in $\rho'$ if
  $\mathrm{LOWPT}(w) \ge \mathrm{NUMBER}(v)$ in $\rho'$ and is $\rho'$ otherwise, and the scan of
  $L'$ started in $\rho''$ ends in $\tau$, then the scan of $L$ started in $\sigma$ ends in $\tau$.
* If $L$ has first entry $w$ and remaining list $L'$, $\mathrm{NUMBER}(w) \ne 0$,
  $\mathrm{NUMBER}(w) < \mathrm{NUMBER}(v)$ and $w \ne u$ in $\sigma$, and the scan of $L'$
  started in the state obtained from $\sigma$ by pushing $(v, w)$ on the stack and setting
  $\mathrm{LOWPT}(v)$ to $\min(\mathrm{LOWPT}(v), \mathrm{NUMBER}(w))$ ends in $\tau$, then the
  scan of $L$ started in $\sigma$ ends in $\tau$.
* If $L$ has first entry $w$ and remaining list $L'$, $\mathrm{NUMBER}(w) \ne 0$ in $\sigma$, it
  is not the case that both $\mathrm{NUMBER}(w) < \mathrm{NUMBER}(v)$ and $w \ne u$, and the scan
  of $L'$ started in $\sigma$ ends in $\tau$, then the scan of $L$ started in $\sigma$ ends in
  $\tau$.

Source: derived here, after [R. E. Tarjan, *Depth-first search and linear graph algorithms*,
SIAM Journal on Computing 1(2) (1972), 146–160 (§3, the procedure BICONNECT,
pp. 151–153)][tarjan1972depth] (not read; unverified). -/
inductive Scan {V : Type u} [DecidableEq V] (adj : DirectedAdjacency V) :
    V → Option V → List V → State V → State V → Prop
  | nil {v : V} {u : Option V} {σ : State V} : Scan adj v u [] σ σ
  | tree {v : V} {u : Option V} {w : V} {rest : List V} {σ ρ τ : State V}
      (unnumbered : σ.number w = 0)
      (call : Call adj w (some v) { σ with stack := (v, w) :: σ.stack } ρ)
      (scan : Scan adj v u rest
        (let ρ' : State V :=
          { ρ with lowpt := Function.update ρ.lowpt v (min (ρ.lowpt v) (ρ.lowpt w)) }
         if ρ'.number v ≤ ρ'.lowpt w then ρ'.closeComponent v w else ρ') τ) :
      Scan adj v u (w :: rest) σ τ
  | frond {v : V} {u : Option V} {w : V} {rest : List V} {σ τ : State V}
      (numbered : σ.number w ≠ 0) (lower : σ.number w < σ.number v) (notFather : some w ≠ u)
      (scan : Scan adj v u rest
        { σ with
          stack := (v, w) :: σ.stack
          lowpt := Function.update σ.lowpt v (min (σ.lowpt v) (σ.number w)) } τ) :
      Scan adj v u (w :: rest) σ τ
  | skip {v : V} {u : Option V} {w : V} {rest : List V} {σ τ : State V}
      (numbered : σ.number w ≠ 0) (noFrond : ¬ (σ.number w < σ.number v ∧ some w ≠ u))
      (scan : Scan adj v u rest σ τ) :
      Scan adj v u (w :: rest) σ τ

end

/-- **The outer loop of the biconnectivity algorithm.** Let $V$ be a set with decidable equality,
let $A$ be a directed adjacency graph on $V$, let $L$ be a finite list of vertices, and let
$\sigma$ and $\tau$ be states of the biconnectivity algorithm on $V$. The loop over $L$ started in
$\sigma$ ends in $\tau$ when this follows by finitely many applications of the following three
rules, in which $\mathrm{NUMBER}$ is read in the state at hand.
* The loop over the empty list started in $\sigma$ ends in $\sigma$.
* If $L$ has first entry $w$ and remaining list $L'$, $\mathrm{NUMBER}(w) = 0$ in $\sigma$, the
  call $\mathrm{BICONNECT}(w, 0)$, with $0$ standing for no vertex, started in $\sigma$ returns in
  a state $\rho$, and the loop over $L'$ started in $\rho$ ends in $\tau$, then the loop over $L$
  started in $\sigma$ ends in $\tau$.
* If $L$ has first entry $w$ and remaining list $L'$, $\mathrm{NUMBER}(w) \ne 0$ in $\sigma$, and
  the loop over $L'$ started in $\sigma$ ends in $\tau$, then the loop over $L$ started in
  $\sigma$ ends in $\tau$.

Source: derived here, after [R. E. Tarjan, *Depth-first search and linear graph algorithms*,
SIAM Journal on Computing 1(2) (1972), 146–160 (§3, the procedure BICONNECT,
pp. 151–153)][tarjan1972depth] (not read; unverified). -/
inductive Loop {V : Type u} [DecidableEq V] (adj : DirectedAdjacency V) :
    List V → State V → State V → Prop
  | nil {σ : State V} : Loop adj [] σ σ
  | call {w : V} {rest : List V} {σ ρ τ : State V}
      (unnumbered : σ.number w = 0) (call : Call adj w none σ ρ) (loop : Loop adj rest ρ τ) :
      Loop adj (w :: rest) σ τ
  | skip {w : V} {rest : List V} {σ τ : State V}
      (numbered : σ.number w ≠ 0) (loop : Loop adj rest σ τ) :
      Loop adj (w :: rest) σ τ

/-- **Tarjan's biconnectivity algorithm.** Let $G$ be a simple graph on a set $V$ with decidable
equality: an undirected graph whose edges are unordered pairs of distinct vertices. Let $A$ be a
directed adjacency graph on $V$, made of a list of the vertices, each listed exactly once (so $V$
is finite), and an ordered adjacency list $A(v)$ for each vertex $v$, and let $C$ be a finite
list of finite sets of ordered pairs of vertices. Then the biconnectivity algorithm run on $G$
with the adjacency structure $A$ outputs $C$ when the following two conditions hold.

1. $A$ is an adjacency structure of $G$: no vertex occurs twice in any list $A(v)$, and $w$
   occurs in $A(v)$ exactly when $v$ and $w$ are adjacent in $G$, so that each edge is listed
   once in the list of each of its ends.
2. The algorithm, started with every vertex unnumbered, $\mathrm{LOWPT}(x) = 0$ for every vertex
   $x$, the counter $i = 0$, an empty edge stack and no components, takes the vertices $w$ in the
   order of the vertex list of $A$ and calls $\mathrm{BICONNECT}(w, 0)$ on each $w$ that is not
   yet numbered when it is reached, and the list of components of the final state is $C$.

The call $\mathrm{BICONNECT}(v, u)$, in which $u$ is the father of $v$ ($0$, no vertex, for a
call made by the outer loop), sets $\mathrm{NUMBER}(v) := i := i + 1$ and
$\mathrm{LOWPT}(v) := \mathrm{NUMBER}(v)$, then takes the vertices $w$ of $A(v)$ in order:
* if $w$ is not yet numbered, it pushes $(v, w)$ on the edge stack, calls
  $\mathrm{BICONNECT}(w, v)$ and sets
  $\mathrm{LOWPT}(v) := \min(\mathrm{LOWPT}(v), \mathrm{LOWPT}(w))$; then, if
  $\mathrm{LOWPT}(w) \ge \mathrm{NUMBER}(v)$, it starts a new component and, while the top edge
  $(u_1, u_2)$ of the stack has $\mathrm{NUMBER}(u_1) \ge \mathrm{NUMBER}(w)$, pops that edge and
  adds it to the component, and finally pops the top entry of the stack, if there is one, and
  adds $(v, w)$ to the component;
* otherwise, if $\mathrm{NUMBER}(w) < \mathrm{NUMBER}(v)$ and $w \ne u$, it pushes $(v, w)$ on the
  edge stack and sets $\mathrm{LOWPT}(v) := \min(\mathrm{LOWPT}(v), \mathrm{NUMBER}(w))$;
* otherwise it passes over $w$.

The components in $C$ are listed in the order in which they are started; the source calls each
of them a biconnected component (§3, pp. 151–153) (not read; unverified). In the source, the
biconnected components of a graph are the subgraphs spanned by the classes of edges that lie on
a common cycle, so that a bridge forms a component of its own and an isolated vertex lies in no
component (§3, Lemma 3, p. 150) (not read; unverified). The set $V$ may be empty, and $G$ may
have no edges.

This definition specifies the output of a run of the algorithm. It states neither that the
components output are the biconnected components of $G$ nor any bound on the running time, such
as the source's linear time and space bound (§3, Theorem 7, p. 153, and its proof, p. 154)
(not read; unverified).

Source: [R. E. Tarjan, *Depth-first search and linear graph algorithms*, SIAM Journal on Computing
1(2) (1972), 146–160 (§2, Definition 1, p. 147: adjacency structures; §3, the procedure
BICONNECT, pp. 151–153)][tarjan1972depth] (not read; unverified). The value $0$ for an unnumbered
vertex, the initial values of $\mathrm{LOWPT}$, the representation of the components as sets of
the ordered pairs pushed on the stack, and popping the top entry of the stack where the source
pops $(v, w)$ are this definition's conventions. -/
def IsOutput {V : Type u} [DecidableEq V] (G : SimpleGraph V) (adj : DirectedAdjacency V)
    (C : List (Finset (V × V))) : Prop :=
  IsAdjacencyStructure G adj ∧
    ∃ τ : State V,
      Loop adj adj.vertices
        { number := fun _ => 0, lowpt := fun _ => 0, counter := 0, stack := [],
          components := [] } τ ∧
      τ.components = C

end Cslib.Algorithms.Lean.Biconnectivity
