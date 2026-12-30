/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.PNat.Defs
public import MathlibExt.Combinatorics.Digraph.WalkCoverSafeSequences
public import MathlibExt.Combinatorics.Graph.ConsistentSubgraphs

/-!
# Short reconvergence in directed graphs

The target is the terminal-graph guarantee on the ATLAS page *Short-reconvergence partition
of a de Bruijn graph*, not a claim of maximality.
-/

namespace Digraph

universe u

/-- **Short reconvergence at termination.** Fix a positive integer $w$. In a directed graph
with loops allowed and no parallel edges, a vertex $a$ passes the outgoing test if there
is a vertex $b \ne a$ such that for each outgoing edge of $a$ there is a directed path from
$a$ to $b$ starting with that edge. Each path uses at most $w$ edges and repeats no vertex.
The test requires $b$ even when $a$ has no outgoing edges. The incoming test is the outgoing
test in the reversed graph. A deletion removes all edges in one direction at a vertex that
has edges in that direction but fails the corresponding test.

The ATLAS page *Short-reconvergence partition of a de Bruijn graph* asks for the following
conclusions when no deletion applies to $G$. In each direction, every vertex passes the test
or has no edges in that direction. In the digraph induced on a weakly connected component,
every vertex passes at least one of the two tests if and only if the component contains at
least two vertices.

Source: [Y. Peng, H. C. M. Leung, S. M. Yiu and F. Y. L. Chin, *Meta-IDBA: a de Novo
assembler for metagenomic data* (§2.2, greedy algorithm)][peng2011metaidba]
(not read; unverified). -/
public theorem_wanted shortReconvergence_of_terminal {V : Type u} (G : Digraph V) (w : ℕ+) :
    let passes {W : Type u} (D : Digraph W) (a : W) :=
      ∃ b, b ≠ a ∧ ∀ x, D.Adj a x → ∃ p : List W,
        D.IsPathBetween a b (a :: x :: p) ∧ p.length + 1 ≤ (w : ℕ)
    let deletesOut (D H : Digraph V) :=
      ∃ a, (∃ x, D.Adj a x) ∧ ¬ passes D a ∧ ∀ x y, H.Adj x y ↔ D.Adj x y ∧ x ≠ a
    (¬ ∃ H, deletesOut G H ∨ deletesOut G.reverse H.reverse) →
      (∀ a, (passes G a ∨ ∀ x, ¬ G.Adj a x) ∧ (passes G.reverse a ∨ ∀ x, ¬ G.Adj x a)) ∧
      ∀ C : G.toSimpleGraphInclusive.ConnectedComponent,
        let D : Digraph C.supp := ⟨fun a b ↦ G.Adj a b⟩
        (∀ a, passes D a ∨ passes D.reverse a) ↔ C.supp.Nontrivial

end Digraph
