/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.WLIdentification
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

namespace WantedExt.TheoryOfComputation.FractionalIsomorphismWanted

open CSLibExt.Computability.WLIdentification
open scoped BigOperators

/-- **Fractional isomorphism and the system $\mathrm{ISO}$.** Let $G$ and $H$ be finite simple
undirected graphs. The requirement that at least one graph have positive order restricts the
input pairs, not the construction. Graphs of different orders are not fractionally isomorphic.
For graphs of the same order, let $A$ and $B$ be their respective adjacency matrices, with
entry $1$ on an edge and $0$ otherwise, including on the diagonal. The graphs are fractionally
isomorphic if and only if there is a real matrix $X$, with rows indexed by $V(G)$ and columns
by $V(H)$, satisfying $X_{ab}\geq 0$ for every $a\in V(G)$ and $b\in V(H)$,
$\sum_{b\in V(H)}X_{ab}=1$ for every $a\in V(G)$,
$\sum_{a\in V(G)}X_{ab}=1$ for every $b\in V(H)$, and $AX=XB$.

Source: M. Grohe and M. Otto, *Pebble Games and Linear Equations*, Journal of Symbolic
Logic 80(3) (2015), 797–844; arXiv:1204.1990v3, §1, equation (1), and §4.1, Definition 4.1. -/
def_wanted fractionalIsomorphism (G H : Graph) (_hpos : 0 < G.order ∨ 0 < H.order) :
    {p : Prop // p ↔ G.order = H.order ∧
      ∃ X : Matrix (Fin G.order) (Fin H.order) ℝ,
        (∀ a b, 0 ≤ X a b) ∧
        (∀ a, (∑ b, X a b) = 1) ∧
        (∀ b, (∑ a, X a b) = 1) ∧
        G.graph.adjMatrix ℝ * X = X * H.graph.adjMatrix ℝ}

end WantedExt.TheoryOfComputation.FractionalIsomorphismWanted
