/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants

/-!
# Gutman's tree energy extremality theorem

Among the trees on $n$ vertices, the star has the smallest and the path the largest energy.
-/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

/-- **Gutman's tree energy extremality theorem.** Let $n \ge 1$, let $K_{1,n-1}$ be the star on
$n$ vertices (the complete bipartite graph with parts of sizes $1$ and $n - 1$) and $P_n$ the path
on $n$ vertices, and write $E(\cdot)$ for graph energy. Then:

* $E(K_{1,n-1}) = 2\sqrt{n - 1}$ and $E(P_n) = \sum_{j=1}^{n} |2\cos(\pi j / (n + 1))|$;
* every tree $T$ on $n$ vertices satisfies $E(K_{1,n-1}) \le E(T) \le E(P_n)$;
* if $n \ge 4$, such a tree has $E(T) = E(K_{1,n-1})$ if and only if $T$ is isomorphic to
  $K_{1,n-1}$, and $E(T) = E(P_n)$ if and only if $T$ is isomorphic to $P_n$;
* if $n \le 3$, the star $K_{1,n-1}$ and the path $P_n$ are isomorphic.

Sources: I. Gutman, [*Acyclic systems with extremal Hückel π-electron energy*, Theor. Chim. Acta 45(2) (1977) 79–87 (abstract, p. 79; §1, p. 80)](https://doi.org/10.1007/bf00552542),
for the minimum at the star and the maximum at the path among all trees;
[A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, author's version of February 1, 2011 (§5.7, Exercise 3, p. 89)](https://www.win.tue.nl/~aeb/2WF02/spectra.pdf#page=99),
for the strict inequalities $E(K_{1,n-1}) < E(T) < E(P_n)$ for every other tree $T$ on $n$
vertices, which give the cases of equality; and
[A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, author's version of February 1, 2011 (§1.4.2, p. 8; §1.4.4, p. 9)](https://www.win.tue.nl/~aeb/2WF02/spectra.pdf#page=18),
for the spectrum $\pm\sqrt{n - 1}$, $0^{n-2}$ of the star and the spectrum
$2\cos(\pi j / (n + 1))$, $j = 1, \dots, n$, of the path; the cited sources do not prove the
closed forms for the two energies directly. -/
public theorem_wanted gutman_tree_energy_extremality (n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin (n - 1))).Adj]
    [DecidableRel (SimpleGraph.pathGraph n).Adj] :
    1 ≤ n →
      graphEnergy (completeBipartiteGraph (Fin 1) (Fin (n - 1))) =
          2 * Real.sqrt ((n : ℝ) - 1) ∧
        graphEnergy (SimpleGraph.pathGraph n) =
          ∑ j ∈ Finset.Icc 1 n, |2 * Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1))| ∧
        (∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
          T.IsTree → Fintype.card V = n →
            graphEnergy (completeBipartiteGraph (Fin 1) (Fin (n - 1))) ≤ graphEnergy T ∧
            graphEnergy T ≤ graphEnergy (SimpleGraph.pathGraph n) ∧
            (4 ≤ n →
              (graphEnergy T = graphEnergy (completeBipartiteGraph (Fin 1) (Fin (n - 1))) ↔
                Nonempty (T ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1)))) ∧
              (graphEnergy T = graphEnergy (SimpleGraph.pathGraph n) ↔
                Nonempty (T ≃g SimpleGraph.pathGraph n)))) ∧
        (n ≤ 3 →
          Nonempty (completeBipartiteGraph (Fin 1) (Fin (n - 1)) ≃g SimpleGraph.pathGraph n))

end WantedExt.Chemistry.SpectralMolecularGraphTheory
