/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.FounderMutationSFS
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Limit of the type-1 population in the two-type tumour model

Tung and Durrett's Theorem 1 concerns the two-type model of
`Domains.Biology.CancerGenomics.FounderMutationSFS`: type-0 cells idealised as `V₀ e^{λ₀ t}`
for a fixed `V₀ > 0`, type-1 mutations at the points of a Poisson process of intensity
`u₁ V₀ e^{λ₀ s}` (`mutationTime`), and type-1 families that are birth–death processes with birth
rate `1` and death rate `1 - λ₁` (`typeOneSize`), with `0 < λ₀ < λ₁ ≤ 1`, `α = λ₀ / λ₁` and
`λ₀`, `λ₁` written `l₀`, `l₁`.

The target `tendsto_typeOneSize` states that `e^{-λ₁ (t - s_{1/2})} Z₁*(t)` converges in
distribution to the sum `V̄₁` of the points of a Poisson process on `(0, ∞)` with
`ρ̄(x, ∞) = c_α V₀ x^{-α}`, encoded as `founderSum (c_α V₀) α` under `arrivalLaw`.

The expected founder count (Eq. (4)) is proved in
`Domains.Biology.CancerGenomics.FounderMutationSFSLintegralFounderCount`.
The constants, the algebra of Theorem 1, the scale invariance of the count, the integral form of
`SFS_{1A}` and the deterministic `1 / f` laws of Theorems 2 and 3 are proved in
`Domains.Biology.CancerGenomics.FounderMutationSFS`.

## References

* H.-R. Tung, R. Durrett, *Signatures of neutral evolution in exponentially growing tumors: A
  theoretical perspective*, PLoS Comput. Biol. 17 (2021) e1008701,
  <https://doi.org/10.1371/journal.pcbi.1008701>, PMCID PMC7904140: Limit theorems (Eq. (3),
  Theorem 1), Site frequency spectrum (Eq. (4)).
-/

@[expose] public section

open MeasureTheory Filter Real
open scoped Topology BoundedContinuousFunction

namespace WantedExt.Biology.CancerGenomics.FounderMutationSFSWanted

open Domains.Biology.CancerGenomics.FounderMutationSFS


end WantedExt.Biology.CancerGenomics.FounderMutationSFSWanted
