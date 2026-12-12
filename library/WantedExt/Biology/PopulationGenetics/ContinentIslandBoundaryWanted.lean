/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.ContinentIsland.Dynamics

/-! # Nonlinear boundary assertions not settled by the spectrum alone -/

open Filter
open scoped Topology
open Domains.Biology.PopulationGenetics.ContinentIsland

@[expose] public section

namespace WantedExt.Biology.ContinentIslandBoundary

/-- At zero migration the island equilibrium attracts trajectories that initially have both
island alleles, provided recombination can form the double-island haplotype or it is already
present. This excludes the invariant repulsion face at zero recombination.

Source: Bürger and Akerman, [PMC3257863, §§3.1.1 and 3.4.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The additional disjunction makes the boundary qualification explicit: equal selection
and all mass on the two repulsion haplotypes can give a stationary counterexample. -/
theorem_wanted island_limit_no_migration (R : Rates) (hR : Admissible R) (hm : R.m = 0)
    {u : ℝ → State} (hu : IsTrajectory R u) (hp : 0 < u 0 0) (hq : 0 < u 0 1)
    (hseed : 0 < R.r ∨ 0 < gametes (u 0) (true, true)) :
    Tendsto u atTop (𝓝 island)

/-- A continental equilibrium with a strictly positive eigenvalue at an admissible rate
is unstable relative to the gamete simplex, not merely in an ambient linear space.

Source: Bürger and Akerman, [PMC3257863, §3.1.1, equations (3.3)–(3.4)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

This excludes threshold equalities, which are not decided by a zero eigenvalue. -/
theorem_wanted continent_unstable_below_threshold (R : Rates) (hR : Admissible R)
    (hm : R.m < max R.b (continentThreshold R)) : ¬ Stable R continent

/-- The first-locus equilibrium attracts its polymorphic one-locus edge but is unstable
relative to the full feasible space. Attraction is stated for starts with positive first
island allele frequency on the face with the second island allele absent.

Source: Bürger and Akerman, [PMC3257863, §3.1.2, equations (3.5)–(3.6)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
theorem_wanted firstEdge_dynamics (R : Rates) (hR : Admissible R)
    (hm : 0 < R.m) (hma : R.m < R.a) :
    (¬ Stable R (firstEdge R)) ∧
    ∀ u : ℝ → State, IsTrajectory R u → 0 < u 0 0 → u 0 1 = 0 →
      Tendsto u atTop (𝓝 (firstEdge R))

/-- The second-locus equilibrium attracts its own polymorphic edge. It is unstable in the
full feasible space when its larger transverse root is strictly positive, including at
zero recombination with equal selection and a zero smaller root. The instability clause
makes no assertion when the larger root is zero (in particular at `m=m_B` for positive
recombination).

Source: Bürger and Akerman, [PMC3257863, §3.1.2, equations (3.9)–(3.13)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
theorem_wanted secondEdge_dynamics (R : Rates) (hR : Admissible R)
    (hm : 0 < R.m) (hmb : R.m < R.b) :
    (0 < (secondRoots R).2 → ¬ Stable R (secondEdge R)) ∧
    ∀ u : ℝ → State, IsTrajectory R u → u 0 0 = 0 → 0 < u 0 1 →
      Tendsto u atTop (𝓝 (secondEdge R))

/-- Without recombination, every trajectory initially containing the double-island
haplotype converges to the coupling polymorphism when it exists. The double-island
haplotype condition cannot be replaced by presence of both island alleles separately.

Source: Bürger and Akerman, [PMC3257863, §3.4.4, equations (3.34)–(3.35)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
theorem_wanted couplingEdge_limit (R : Rates) (hR : Admissible R) (hr : R.r = 0)
    (hm : 0 < R.m) (hms : R.m < R.a + R.b) {u : ℝ → State} (hu : IsTrajectory R u)
    (hseed : 0 < gametes (u 0) (true, true)) : Tendsto u atTop (𝓝 (couplingEdge R))

end WantedExt.Biology.ContinentIslandBoundary
