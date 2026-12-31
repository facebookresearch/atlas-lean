/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import MathlibExt.Combinatorics.SimpleGraph.CharpolyLowCoeffs

/-!
# Low-order coefficients of the characteristic polynomial

The first four coefficients of the characteristic polynomial of a graph are determined by its
numbers of edges and triangles, as Sachs's coefficient theorem gives them.
-/

@[expose] public section

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

/-- **Low-order coefficients of the characteristic polynomial.** Let $G$ be a finite simple graph
with $n$ vertices, $m$ edges, $t$ triangles (sets of three pairwise adjacent vertices) and
adjacency matrix $A$, and write $\det(xI - A) = \sum_{k=0}^{n} a_k x^{n-k}$ over the integers.
Then $a_0 = 1$; $a_1 = 0$ if $n \ge 1$; $a_2 = -m$ if $n \ge 2$; and $a_3 = -2t$ if $n \ge 3$.

Source: H. Sachs, [*Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem charakteristischen Polynom*, Publ. Math. Debrecen 11 (1964) 119–134 (§II.2, Satz 1′, (2), pp. 121–122)](https://publi.math.unideb.hu/paper/2926/download/10_5486_PMD_1964_11_1-4_15.pdf#page=3):
these are the cases $k \le 3$ of the formula $a_k = \sum_U (-1)^{c(U)} 2^{r(U)}$ there, the sum
running over the subgraphs $U$ with $k$ vertices whose components are edges and cycles, with
$c(U)$ components of which $r(U)$ are cycles; the four cases are not stated separately there. -/
public theorem sachs_coeff_low {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℤ).charpoly.coeff (Fintype.card V) = 1 ∧
      (1 ≤ Fintype.card V → (G.adjMatrix ℤ).charpoly.coeff (Fintype.card V - 1) = 0) ∧
      (2 ≤ Fintype.card V →
        (G.adjMatrix ℤ).charpoly.coeff (Fintype.card V - 2) = -(G.edgeFinset.card : ℤ)) ∧
      (3 ≤ Fintype.card V →
        (G.adjMatrix ℤ).charpoly.coeff (Fintype.card V - 3) =
          -2 * ((G.cliqueFinset 3).card : ℤ)) :=
  G.adjMatrix_charpoly_coeff_low

end WantedExt.Chemistry.SpectralMolecularGraphTheory
