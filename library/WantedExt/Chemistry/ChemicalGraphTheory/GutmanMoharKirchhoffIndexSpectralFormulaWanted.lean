/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.ChemicalGraphTheory.SpectralRadiusAndKirchhoffIndex
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Gutman–Mohar Kirchhoff index spectral theorem

For a connected graph on $n$ vertices, the Kirchhoff index, the sum of the effective resistances
over all pairs of vertices with a unit resistor on every edge, equals $n$ times the sum of the
reciprocals of the nonzero Laplacian eigenvalues.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

/-- **Gutman–Mohar Kirchhoff index spectral theorem.** Let $G$ be a finite connected simple
graph on the vertex set $\{0, \dots, n - 1\}$, so that $n \ge 1$, with Laplacian $L = D - A$
(degree matrix minus adjacency matrix) and Laplacian eigenvalues $\mu_1, \dots, \mu_n$, listed
with multiplicity in no particular order. Then every $\mu_i$ is nonnegative, exactly one of them
is $0$, and, with a unit resistor on every edge, the Kirchhoff index
$Kf(G) = \sum_{x < y} r(x, y)$ satisfies

$$Kf(G) = n \sum_{\mu_i \ne 0} \frac{1}{\mu_i},$$

the sum running over the nonzero Laplacian eigenvalues. For $n = 1$ both sides are $0$.

Source: P. Milošević, E. Milovanović, M. Matejić and I. Milovanović, *On relations between Kirchhoff
index, Laplacian energy, Laplacian-energy-like invariant and degree deviation of graphs*, Filomat
34(3) (2020) 1025–1033, https://doi.org/10.2298/FIL2003025M (Section 1, pp. 1025–1026), which states
$Kf(G) = n \sum_{i=1}^{n-1} 1/\mu_i$ for a connected graph with Laplacian eigenvalues
$\mu_1 \ge \dots \ge \mu_{n-1} > \mu_n = 0$, crediting I. Gutman and B. Mohar (1996), for the
formula; A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012; read in the authors'
version of 1 February 2011 (Section 1.3, p. 3, for the Laplacian being positive semidefinite;
Proposition 1.3.7, p. 7, for the multiplicity of the eigenvalue $0$ being the number of connected
components). -/
public theorem_wanted resistanceKirchhoffIndex_eq_mul_sum_inv_laplacian_eigenvalues (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected) :
    let μ : Fin n → ℝ := (G.isHermitian_lapMatrix ℝ).eigenvalues
    (∀ i : Fin n, 0 ≤ μ i) ∧
      (Finset.univ.filter fun i : Fin n ↦ μ i = 0).card = 1 ∧
      resistanceKirchhoffIndex G = (n : ℝ) * ∑ i : Fin n, if μ i = 0 then 0 else 1 / μ i

end WantedExt.Chemistry.ChemicalGraphTheory
