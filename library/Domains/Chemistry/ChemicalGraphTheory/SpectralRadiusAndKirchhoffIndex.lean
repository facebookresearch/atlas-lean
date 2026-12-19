/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.EffectiveResistance
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Spectral radius and Kirchhoff index of a graph

The largest adjacency eigenvalue of a finite simple graph, and its Kirchhoff index, the sum of
the effective resistances between all pairs of vertices when every edge is a unit resistor.
-/

@[expose] public section

namespace Domains.Chemistry.ChemicalGraphTheory

/-- **Largest adjacency eigenvalue.** For a finite simple graph $G$ on the vertex set
$\{0, \dots, n - 1\}$, the largest eigenvalue $\lambda_1(G)$ of its real symmetric adjacency
matrix, taken as the supremum of the eigenvalues. For $n \ge 1$ it is their maximum; for
$n = 0$, where there are no eigenvalues, it is $0$.

Source: A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012; read in the
authors' version of 1 February 2011 (Section 3.1, p. 33). -/
noncomputable def largestAdjacencyEigenvalue {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ℝ :=
  ⨆ i : Fin n, (G.isHermitian_adjMatrix ℝ).eigenvalues i

/-- **Edges as unit resistors.** The edges of a simple graph $G$ on the vertex set
$\{0, \dots, n - 1\}$, each listed once as a pair $(u, v)$ of adjacent vertices with $u < v$.
With the two ends of each pair as its end points and weight $1$ on every edge, this is the
electrical network with a unit resistor on every edge of $G$.

Source: derived here. -/
abbrev UnitResistorEdge {n : ℕ} (G : SimpleGraph (Fin n)) : Type :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ G.Adj p.1 p.2}

/-- **Kirchhoff index.** For a simple graph $G$ on the vertex set $\{0, \dots, n - 1\}$ with a
unit resistor on every edge,

$$Kf(G) = \sum_{x < y} r(x, y),$$

the sum over unordered pairs of distinct vertices of the effective resistance $r(x, y)$ between
$x$ and $y$. Here $r(x, y)$ is the reciprocal of the effective conductance between $x$ and $y$,
the infimum of the Laplacian energy $p^{\mathsf T} L p$ over all potentials $p$ with $p(x) = 0$
and $p(y) = 1$, where $L$ is the Laplacian of $G$, with the convention that the reciprocal of
$0$ is $0$. In particular $r(x, y) = 0$ when $x$ and $y$ lie in different connected components
of $G$, where the effective conductance is $0$; for a disconnected graph, $Kf(G)$ is therefore
the sum of $r(x, y)$ over the pairs of distinct vertices in the same component.

Source: P. Milošević, E. Milovanović, M. Matejić and I. Milovanović, *On relations between Kirchhoff
index, Laplacian energy, Laplacian-energy-like invariant and degree deviation of graphs*, Filomat
34(3) (2020) 1025–1033, https://doi.org/10.2298/FIL2003025M (Section 1, p. 1026), which defines
$Kf(G)$ as the sum over $i < j$ of the resistance distances $r_{ij}$, the resistance between $i$ and
$j$ when every edge is a unit resistor, crediting the resistance distance to D. J. Klein and
M. Randić (1993). The description of $r(x, y)$ through the Laplacian energy and the convention for
vertices in different components are derived here. -/
noncomputable def resistanceKirchhoffIndex {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ℝ :=
  ∑ x : Fin n, ∑ y : Fin n,
    if x < y then
      EndpointMapMultigraph.effectiveResistance (fun e : UnitResistorEdge G ↦ e.1.1)
        (fun e : UnitResistorEdge G ↦ e.1.2) (fun _ ↦ 1) x y
    else 0

end Domains.Chemistry.ChemicalGraphTheory
