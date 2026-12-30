/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DirectedSubgraphIsomorphismAcyclicTreeDefs
public import CSLibExt.Complexity.NPComplete.StrongConnectivityAugmentationDefs
public import MathlibExt.Combinatorics.Digraph.FiniteDAG

/-!
# Isomorphism of tree-sibling time-consistent phylogenetic networks

The label table also specifies the vertex set. Only the leaves have nonzero entries, so a
label-preserving isomorphism need not preserve any particular numbering of internal vertices.
-/

@[expose] public section

namespace Phylogenetics.TSTC

open MetaMathlibExt.BitstringEncoding (bitDecode)
open MetaMathlibExt.Complexity.NPComplete.DirectedSubgraphIsomorphismAcyclicTree (IsArcList)
open MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentation (arcDigraph)

/-- A network code consists of one natural number per vertex, in vertex order starting at
vertex zero, and a list of ordered pairs of vertex numbers giving the arcs. A zero in the
first list denotes an unlabelled vertex. -/
abbrev Code := List ℕ × List (ℕ × ℕ)

/-- A code represents a tree-sibling time-consistent network on labels $1,\ldots,s$ when its
arcs, without loops, repetitions or out-of-range endpoints, form a rooted DAG with exactly the
leaves labelled, injectively. Tree nodes (at most one parent) cannot have exactly one child.
Each other node is hybrid: its sole child is a tree node and it shares a parent with a tree
node. Natural-number times must exist that increase strictly along arcs into tree nodes and
stay constant along arcs into hybrids.

Source: [G. Cardona, M. Llabrés, F. Rosselló and G. Valiente, *The comparison of tree-sibling
time consistent phylogenetic networks is graph isomorphism-complete*
(Theorem 3) (not read; unverified)][cardona2014comparison]. -/
def Valid (s : ℕ) (N : Code) : Prop :=
  let G := arcDigraph N.1.length N.2
  letI : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable ((u.val, v.val) ∈ N.2))
  let tree := fun v => (G.parentsOf v).card ≤ 1
  IsArcList N.1.length N.2 ∧ G.IsAcyclic ∧ (∃ r, ∀ v, Relation.ReflTransGen G.Adj r v) ∧
    (∀ v, N.1.get v ≤ s ∧ (N.1.get v ≠ 0 ↔ v ∈ G.leaves)) ∧
    Set.InjOn N.1.get ↑G.leaves ∧
    (∀ v, tree v → ¬ ∃! w, G.Adj v w) ∧
    (∀ v, ¬ tree v → (∃ w, tree w ∧ ∀ z, G.Adj v z ↔ z = w) ∧
      ∃ p w, G.Adj p v ∧ G.Adj p w ∧ tree w) ∧
    ∃ τ : Fin N.1.length → ℕ, ∀ u v, G.Adj u v → if tree v then τ u < τ v else τ u = τ v

/-- A bijection of the vertices preserves and reflects arcs and matches all label entries,
including the zero entries. On valid networks this fixes the leaf labels. -/
def Isomorphic (N M : Code) : Prop :=
  ∃ e : (arcDigraph N.1.length N.2).Adj ≃r (arcDigraph M.1.length M.2).Adj,
    ∀ v, N.1.get v = M.1.get (e v)

open Classical in
/-- The decision problem for a fixed number `s` of available labels accepts exactly the
bitstrings decoding to a pair of valid, isomorphic tree-sibling time-consistent networks.
The two label tables need not have the same length for the pair to decode. -/
noncomputable def isomorphismDec (s : ℕ) : MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  fun x => match bitDecode (α := Code × Code) x with
    | some (N, M) => decide (Valid s N ∧ Valid s M ∧ Isomorphic N M)
    | none => false

end Phylogenetics.TSTC
