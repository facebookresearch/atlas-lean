/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Order.SymmDiff

/-!
# The pressing game on a two-colored graph

A `Position` records a graph and its coloring. A legal `Position.press?` isolates and whitens
a black pivot, flips its neighbors' colors, and complements edges between distinct neighbors.
`Position.Successful` recognizes lists that win by reaching an all-white edgeless position.
`solutionGraph` compares successful lists by the length of a common subsequence. These definitions
do not require a finite vertex type; the path connectivity theorem concerns finite paths.

## References

- [Bixby, Flint and Miklós, *Proving the pressing game conjecture on linear graphs*
  (Definition 3, the paragraph before Theorem 5, and Theorem 7, pp. 6–8)][bixby2013pressingv1].
- [Bixby, Flint and Miklós, *Proving the pressing game conjecture on linear graphs*
  (journal edition, Involve 9 (2016), 41–56)][bixby2016pressing].
-/

@[expose] public section

namespace PressingGame

/-- **Pressing-game position.** On a vertex type `V`, a position consists of a simple graph with
decidable adjacency and a Boolean coloring; `true` means black and `false` means white.

Source: [Bixby, Flint and Miklós, *Proving the pressing game conjecture on linear graphs*
(Definition 3, p. 6)][bixby2013pressingv1]. -/
structure Position (V : Type*) where
  /--
  **Underlying graph.** The undirected loopless graph on `V`.

  Source: [Bixby, Flint and Miklós, *Proving the pressing game conjecture on linear graphs*
  (Definition 3, p. 6)][bixby2013pressingv1]. -/
  graph : SimpleGraph V
  /--
  **Vertex color.** `black v = true` means black; `black v = false` means white.

  Source: [Bixby, Flint and Miklós, *Proving the pressing game conjecture on linear graphs*
  (Definition 3, p. 6)][bixby2013pressingv1]. -/
  black : V → Bool
  /-- **Adjacency decision.** A decision procedure for each `graph.Adj x y`, supplied here so a
  press can test adjacency. -/
  decAdj : DecidableRel graph.Adj := by infer_instance

/-- **Press at a vertex.** A press at a white vertex `v` returns `none`. At a black vertex it
returns a position on `V` in which `v` is isolated and white, every old neighbor of `v` flips
color, and adjacency is complemented between each pair of distinct old neighbors. All other colors
and adjacencies are unchanged.

Source: [Bixby, Flint and Miklós, *Proving the pressing game conjecture on linear graphs*
(Definition 3, p. 6)][bixby2013pressingv1]. -/
def Position.press? {V : Type*} [DecidableEq V] (s : Position V) (v : V) : Option (Position V) :=
  letI := s.decAdj
  if s.black v then
    let both (x y : V) := s.graph.Adj v x ∧ s.graph.Adj v y
    letI : DecidableRel both := fun x y ↦ inferInstanceAs (Decidable (_ ∧ _))
    let clique := SimpleGraph.fromRel both
    let rest := s.graph.deleteIncidenceSet v
    some {
      graph := symmDiff rest clique
      black := fun w ↦ if w = v then false else if s.graph.Adj v w then !s.black w else s.black w
      decAdj := by dsimp only [symmDiff, rest, clique]; infer_instance }
  else none

/-- **Successful pressing list.** A list `xs` succeeds from `s` exactly when each vertex is black
at its turn, and after those presses every vertex is white and no two vertices are adjacent.
The empty list tests the initial position.

Source: [Bixby, Flint and Miklós, *Proving the pressing game conjecture on linear graphs*
(§2, paragraph before Theorem 5, p. 7)][bixby2013pressingv1]. -/
def Position.Successful {V : Type*} [DecidableEq V] (s : Position V) (xs : List V) : Prop :=
  match xs.foldlM Position.press? s with
  | none => False
  | some t => (∀ v, t.black v = false) ∧ ∀ v w, ¬ t.graph.Adj v w

/-- **Solution graph.** The vertices are a position's successful pressing lists. Distinct lists
`x, y` are adjacent exactly when their lengths agree and there is a (not necessarily contiguous)
common sublist `zs` with `x.length ≤ zs.length + 2`.

Source: [Bixby, Flint and Miklós, *Proving the pressing game conjecture on linear graphs*
(§3, metagraph in Theorem 7, p. 8)][bixby2013pressingv1]. -/
def solutionGraph {V : Type*} [DecidableEq V] (s : Position V) :
    SimpleGraph {xs : List V // s.Successful xs} where
  Adj x y := x ≠ y ∧ x.val.length = y.val.length ∧
    ∃ zs : List V, zs.Sublist x.val ∧ zs.Sublist y.val ∧ x.val.length ≤ zs.length + 2
  symm := ⟨fun _ _ ⟨hne, hlen, zs, hx, hy, hz⟩ ↦
    ⟨hne.symm, hlen.symm, zs, hy, hx, hlen ▸ hz⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

end PressingGame
