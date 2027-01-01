/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import MathlibExt.Analysis.Complex.Biholomorphic
public import MathlibExt.Analysis.Complex.HaymanProblem694SourceFormulationDefs

/-!
# Holomorphic covering maps and universal covers of plane domains

A holomorphic covering map between open subsets of `ℂ` is a surjective holomorphic map near whose
every point of the base the preimage splits into connected open sheets, each mapped
biholomorphically onto the neighbourhood. When the cover is a simply connected domain and the base
is a domain, it is a holomorphic universal cover of the base.
-/

@[expose] public section

namespace MathlibExt.Analysis.Complex.HolomorphicCoveringMap

open MetaMathlibExt MathlibExt.Analysis.HaymanProblem694SourceFormulationWanted

/-- **Holomorphic covering map.** Let $E, B \subseteq \mathbb{C}$ be open sets. A map
$p : E \to B$, given by `p : ℂ → ℂ`, is a holomorphic covering map if it is holomorphic on $E$
(`DifferentiableOn ℂ p E`) and surjective onto $B$ (`p '' E = B`), and every point $b \in B$ has
an open neighbourhood $D \subseteq B$ whose full preimage $E \cap p^{-1}(D)$ is the union of a
pairwise disjoint family of connected open sets, the sheets, each of which $p$ maps
biholomorphically onto $D$ (`MetaMathlibExt.IsBiholomorphicOn`, which includes that the sheet is
open).

Source: as defined on the repository page `graph/roadmap/Analysis/complex-analysis/`
`analytic-function-spaces/holomorphic-covering-maps/holomorphic-covering-map.md`, which credits
[Jiří Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§10.2.2,
Definition 10.2.7, p. 226)][lebl2026gcca] (not read; unverified). -/
def IsHolomorphicCoveringMap (p : ℂ → ℂ) (E B : Set ℂ) : Prop :=
  IsOpen E ∧ IsOpen B ∧ DifferentiableOn ℂ p E ∧ p '' E = B ∧
    ∀ b ∈ B, ∃ D : Set ℂ, IsOpen D ∧ b ∈ D ∧ D ⊆ B ∧
      ∃ sheets : Set (Set ℂ), sheets.PairwiseDisjoint id ∧ ⋃₀ sheets = E ∩ p ⁻¹' D ∧
        ∀ S ∈ sheets, IsConnected S ∧ IsBiholomorphicOn p S D

/-- **Holomorphic universal cover of a plane domain.** Let $E, B \subseteq \mathbb{C}$. A
holomorphic covering map $p : E \to B$ (`IsHolomorphicCoveringMap`) is a holomorphic universal
cover of $B$ when $E$ is a simply connected domain, an open connected set (`IsPlaneDomain`) that
is simply connected (`SimplyConnectedSpace`), and $B$ is a domain (`IsPlaneDomain`).

Source: as defined on the repository page `graph/roadmap/Analysis/complex-analysis/`
`analytic-function-spaces/holomorphic-covering-maps/holomorphic-covering-map.md`, which credits
[Jiří Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§10.2.3, paragraph
following Corollary 10.2.15, p. 229)][lebl2026gcca] (not read; unverified). -/
def IsHolomorphicUniversalCover (p : ℂ → ℂ) (E B : Set ℂ) : Prop :=
  IsHolomorphicCoveringMap p E B ∧ IsPlaneDomain E ∧ SimplyConnectedSpace E ∧ IsPlaneDomain B

end MathlibExt.Analysis.Complex.HolomorphicCoveringMap
