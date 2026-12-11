/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-! # Adjacency eigenvalues and graph energy -/

@[expose] public section

namespace Domains.Chemistry.SpectralMolecularGraphTheory

open Matrix

/-- **Adjacency eigenvalues.** The eigenvalues $\lambda_v$ of the adjacency matrix of a finite
simple graph $G$, listed with multiplicity and indexed by the vertices of $G$. The indexing is the
one that the spectral theorem for real symmetric matrices returns; statements that use these
values depend only on their multiset.

Source: [X. Li, Y. Shi and I. Gutman, *Graph Energy*, Springer, 2012 (§1.1, p. 1)](https://doi.org/10.1007/978-1-4614-4220-2). -/
noncomputable def adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : V → ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues

/-- **Graph energy.** The energy $E(G) = \sum_v |\lambda_v|$ of a finite simple graph $G$: the sum
of the absolute values of its adjacency eigenvalues, counted with multiplicity. The graph with no
vertices has energy $0$.

Source: [X. Li, Y. Shi and I. Gutman, *Graph Energy*, Springer, 2012 (§1.1, Eq. (1.2), p. 2)](https://doi.org/10.1007/978-1-4614-4220-2). -/
noncomputable def graphEnergy {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  ∑ v, |adjEigenvalues G v|

end Domains.Chemistry.SpectralMolecularGraphTheory
