/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.GraphonCounting
public import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.GraphonSampling
public import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.LimitTheorem

/-!
# Left convergence and cut-distance convergence (wanted)

The remaining statement compares convergence of all finite simple graph homomorphism densities
with convergence in cut distance for `[0, 1]`-valued graphons.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.GraphLimitsWanted

open MathlibExt.Combinatorics.SimpleGraph.GraphLimits
open MathlibExt.Combinatorics.FinitelyForcibleOptimumOWR4212Problem011Wanted (IsGraphon)
open Filter Topology

/-- **Left convergence is cut-distance convergence.** For graphons `Wₙ, W` with values in `[0, 1]`,
`t(F, Wₙ) → t(F, W)` for every simple graph `F` if and only if `δ_□(Wₙ, W) → 0`
(Borgs–Chayes–Lovász–Sós–Vesztergombi, *Convergent sequences of dense graphs I* (2008),
Theorem 3.8, final statement, with `I = [0, 1]`). -/
public theorem_wanted tendsto_graphonHomDensity_iff_tendsto_cutDistance
    {W : ℕ → ℝ → ℝ → ℝ} {W' : ℝ → ℝ → ℝ} (hW : ∀ n, IsGraphon (W n)) (hW' : IsGraphon W') :
    (∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
      Tendsto (fun n => graphonHomDensity F (W n)) atTop (𝓝 (graphonHomDensity F W'))) ↔
    Tendsto (fun n => cutDistance (W n) W') atTop (𝓝 0)

end MathlibExt.Combinatorics.SimpleGraph.GraphLimitsWanted
