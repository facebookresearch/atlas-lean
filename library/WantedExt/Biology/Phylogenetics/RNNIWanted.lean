/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.RNNI

/-! # Connectivity and zero-cost changes of ranking in the RNNI graph -/

public section

namespace Domains.Biology.Phylogenetics.RNNI

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.RankedGeneTree
open scoped NNReal ENNReal

/-- **Connectivity and shortest paths in RNNI.** On $n+1$ labelled leaves the graph of ranked
binary trees under consecutive rank swaps and nearest neighbour interchanges is connected.
For every rank price $\rho\ge 0$ and interchange price one, any two vertices are joined by a
simple path whose total cost attains the RNNI distance. This includes the unit-price graph
and allows the empty path from a vertex to itself.

Source: [L. Collienne and A. Gavryushkin, *Computing nearest neighbour interchange distances
between ranked phylogenetic trees*
(Definitions and background results)][collienne2021rnni] (not read; unverified). -/
theorem_wanted connected_and_exists_min_path (n : ℕ) :
    (graph n).Connected ∧ ∀ (ρ : ℝ≥0) (T R : RankedHistory (n + 1)),
      ∃ p : (graph n).Path T R, (p.val.weight (weight ρ) : ℝ≥0∞) = distance ρ T R

/-- **Free rank moves.** For two ranked binary trees on $n+1$ labelled leaves with the same
unranked topology (the same family of leaf clusters, without their order), the RNNI distance
is zero when rank swaps cost zero and nearest neighbour interchanges cost one.

Source: [L. Collienne and A. Gavryushkin, *Computing nearest neighbour interchange distances
between ranked phylogenetic trees*
(proof of Theorem 2)][collienne2021rnni] (not read; unverified). -/
theorem_wanted distance_zero_of_topology_eq {n : ℕ} (T R : RankedHistory (n + 1))
    (h : topology T = topology R) : distance 0 T R = 0

end Domains.Biology.Phylogenetics.RNNI
