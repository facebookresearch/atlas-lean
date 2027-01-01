/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants
import MathlibExt.Combinatorics.SimpleGraph.McclellandGraphEnergy

/-!
# McClelland's bounds on graph energy

Upper and lower bounds on the energy of a graph in terms of its numbers of vertices and edges and
the determinant of its adjacency matrix, with their cases of equality.
-/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

/-- **McClelland's bounds on graph energy.** Let $G$ be a finite simple graph with $n$ vertices,
$m$ edges, adjacency matrix $A$ and energy $E(G)$. Then

$$\sqrt{2m + n(n - 1)\,|\det A|^{2/n}} \le E(G) \le \sqrt{2mn},$$

where $|\det A|^{2/n}$ is a real power, read as $1$ when $n = 0$, so that both bounds are $0$ for
the graph with no vertices. Equality holds in the upper bound if and only if $m = 0$ or every vertex
of $G$ has degree $1$ (so that $G$ is a perfect matching and $n$ is even), and in the lower bound
if and only if $n \le 2$, $m = 0$, or every vertex of $G$ has degree $1$.

Source: [A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, author's version of February 1, 2011 (§3.15, Exercise 8, p. 64)](https://www.win.tue.nl/~aeb/2WF02/spectra.pdf#page=74),
crediting B. J. McClelland (J. Chem. Phys. 54, 1971) and I. Gutman (*The energy of a graph:
old and new results*, 2001), for the two bounds; the cited source does not prove the cases of
equality. -/
public theorem mcclelland_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Real.sqrt (2 * (G.edgeFinset.card : ℝ) +
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
          |(G.adjMatrix ℝ).det| ^ ((2 : ℝ) / (Fintype.card V : ℝ))) ≤ graphEnergy G ∧
      graphEnergy G ≤ Real.sqrt (2 * (G.edgeFinset.card : ℝ) * (Fintype.card V : ℝ)) ∧
      (graphEnergy G = Real.sqrt (2 * (G.edgeFinset.card : ℝ) * (Fintype.card V : ℝ)) ↔
        G.edgeFinset.card = 0 ∨ G.IsRegularOfDegree 1) ∧
      (Real.sqrt (2 * (G.edgeFinset.card : ℝ) +
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
            |(G.adjMatrix ℝ).det| ^ ((2 : ℝ) / (Fintype.card V : ℝ))) = graphEnergy G ↔
        Fintype.card V ≤ 2 ∨ G.edgeFinset.card = 0 ∨ G.IsRegularOfDegree 1) :=
  G.mcclelland_energy_bounds

end WantedExt.Chemistry.SpectralMolecularGraphTheory
