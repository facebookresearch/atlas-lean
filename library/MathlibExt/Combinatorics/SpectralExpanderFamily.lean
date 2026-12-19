/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import MathlibExt.Combinatorics.RotationMap
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Spectral expanders and expander families

An `(n, d, λ)`-spectral expander is a connected `d`-regular graph on `n` vertices whose adjacency
matrix has second-largest eigenvalue at most `d (1 - λ)`, and a `(d, λ)`-expander family is a
sequence `(G_n)` of `(n, d, λ)`-spectral expanders with a description of `G_n` computable in time
polynomial in `n`. Here the graphs are the regular multigraphs given by rotation maps
(`MathlibExt.Combinatorics.RotationMap`), so loops and parallel edges are allowed.

* `RotationMap.IsNDLambdaSpectralExpander`: the `(n, d, λ)`-spectral expanders;
* `RotationMap.IsExpanderFamily`: the `(d, λ)`-expander families, with the rotation table of
  `G_n` as its description.

## References

* [E. Culf, K. Mastel, C. Paddock and T. Spirig, *The Quantum Smooth Label Cover Problem Is
  Undecidable* (Definition 19, p. 71:17)][culf2026quantum]
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RotationMap

open MetaMathlibExt MetaMathlibExt.ComplexityTheory

variable {V L : Type*}

/-- **$(n, d, \lambda)$-spectral expander.** Let $n$ and $d$ be natural numbers and $\lambda$ a
real number. Let $G$ be a rotation map on a finite vertex set $V$ with a finite label set $L$: a
$|L|$-regular multigraph, loops and parallel edges allowed, whose adjacency matrix $A$ has as
$(v, w)$ entry the number of labels $i$ such that the edge with label $i$ at $v$ leads to $w$ (so
a loop at $v$ counts once for each of its labels at $v$). Then $G$ is an
$(n, d, \lambda)$-spectral expander when $|V| = n$, $|L| = d$, the simple graph on $V$ that joins
two distinct vertices $v$ and $w$ when some edge at $v$ leads to $w$ is connected, and, when
$|V| \ge 2$, the second-largest eigenvalue of the symmetric real matrix $A$, its eigenvalues being
listed with multiplicity in decreasing order, is at most $d (1 - \lambda)$.

No condition is put on $\lambda$. A graph with no vertex is not connected, so no rotation map on
the empty set is a $(0, d, \lambda)$-spectral expander. On one vertex $A$ has no second
eigenvalue and the last condition is empty, so every rotation map on one vertex is a
$(1, |L|, \lambda)$-spectral expander for every $\lambda$. Multigraphs given by rotation maps, in
place of graphs, and the empty eigenvalue condition on one vertex are this definition's
conventions.

Sources: [E. Culf, K. Mastel, C. Paddock and T. Spirig, *The Quantum Smooth Label Cover Problem
Is Undecidable* (Definition 19, p. 71:17)][culf2026quantum], for the definition of an
$(n, d, \lambda)$-spectral expander, stated there for a graph $G = (V, E)$: $n$ vertices, degree
$d$, connectedness and the bound $d (1 - \lambda)$ on the second-largest eigenvalue of the
adjacency matrix. -/
def IsNDLambdaSpectralExpander [Fintype V] [DecidableEq V] [Fintype L] (G : RotationMap V L)
    (n d : ℕ) (lam : ℝ) : Prop :=
  Fintype.card V = n ∧ Fintype.card L = d ∧
    (SimpleGraph.fromRel fun v w => ∃ i : L, (G.rot (v, i)).1 = w).Connected ∧
    ∀ h : 1 < Fintype.card V,
      (Matrix.isHermitian_iff_isSymm.mpr G.adjMatrix_transpose).eigenvalues₀ ⟨1, h⟩ ≤
        d * (1 - lam)

/-- **$(d, \lambda)$-expander family.** Let $d$ be a natural number and $\lambda$ a real number. A
sequence $(G_n)_{n \in \mathbb{N}}$ of rotation maps, $G_n$ on the vertex set
$\{0, \dots, n - 1\}$ with the labels $\{0, \dots, d - 1\}$ (a $d$-regular multigraph on $n$
vertices, loops and parallel edges allowed), is a $(d, \lambda)$-expander family when

* $G_n$ is an $(n, d, \lambda)$-spectral expander for every $n \ge 1$, and
* a description of $G_n$ can be computed in time polynomial in $n$: the map sending $n$ to the
  rotation table of $G_n$ is computable in polynomial time by a multi-stack Turing machine, with
  the input $n$ written in unary ($n$ ones) and the output written in the canonical bitstring
  encoding of lists of pairs of natural numbers (natural numbers in binary).

The rotation table of $G_n$ is the list, over the vertices $v = 0, \dots, n - 1$ in increasing
order and, for each of them, the labels $i = 0, \dots, d - 1$ in increasing order, of the pair
$(w, j)$ of natural numbers such that the edge with label $i$ at $v$ leads to $w$ and carries the
label $j$ at $w$.

The first condition is asked for every $n \ge 1$ and not for $n = 0$, since no rotation map on
the empty set is connected. Reading the description of $G_n$ as its rotation table, with $n$
written in unary, is this definition's convention.

Sources: [E. Culf, K. Mastel, C. Paddock and T. Spirig, *The Quantum Smooth Label Cover Problem
Is Undecidable* (Definition 19, p. 71:17)][culf2026quantum], for the definition of a
$(d, \lambda)$-expander family: $G_n$ is an $(n, d, \lambda)$-spectral expander for each $n$, and
a description of $G_n$ can be generated in time polynomial in $n$. -/
def IsExpanderFamily (d : ℕ) (lam : ℝ) (G : (n : ℕ) → RotationMap (Fin n) (Fin d)) : Prop :=
  (∀ n, 1 ≤ n → (G n).IsNDLambdaSpectralExpander n d lam) ∧
    IsPolyTimeWithEncoding Computability.unaryEncodingNat
      (BitstringEncoding.toEncoding (α := List (ℕ × ℕ)))
      fun n => (List.finRange n).flatMap fun v => (List.finRange d).map fun i =>
        (((G n).rot (v, i)).1.val, ((G n).rot (v, i)).2.val)

end MathlibExt.Combinatorics.RotationMap
