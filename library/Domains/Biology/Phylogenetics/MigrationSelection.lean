/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.CircularSplitWeights
public import Domains.Biology.Phylogenetics.PhylogeographicDiffusion

/-!
# Switching edges of a reversible migration generator

`migrationGenerator` masks the exchangeabilities of the discrete-trait chain before forming
its diagonal. `rateGraph_migrationGenerator_adj` identifies its edges. The strict positivity
hypothesis of `phylogeographicDiffusion` would exclude a missing edge, so we use the underlying
`gtrRate` and `rateGraph` directly.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.MigrationSelection

open Cslib.Bioinformatics.Phylogenetics.CircularSplits (TaxonPair distance)
open MathlibExt.Biology.Phylogenetics.SubstitutionModels (gtrRate)
open WantedExt.Biology.PhylogeographicDiffusionWanted (rateGraph)

variable {K : ℕ}

/-- The selected generator on `K` sites. Membership in `δ` switches on both directions of
an unordered pair. `distance` extends the masked pair values symmetrically, so the entry at
`a ≠ b` is `μ * (θ {a,b} * π b)` for a selected pair and zero otherwise. The diagonal is minus
the off-diagonal row sum. The magnitudes are unnormalized; `μ` is a scalar multiplier.

Source: [P. Lemey, A. Rambaut, A. J. Drummond and M. A. Suchard, *Bayesian phylogeography
finds its roots* (Methods, Bayesian stochastic search variable
selection)][lemey2009roots] (not read; unverified). -/
noncomputable def migrationGenerator (δ : Set (TaxonPair K)) (θ : TaxonPair K → ℝ)
    (π : Fin K → ℝ) (μ : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  μ • gtrRate π (distance (δ.indicator θ))

/-- For strictly positive magnitudes, site weights and multiplier, a pair is an edge of the
rate graph exactly when its indicator is on. This needs no normalization or connectivity. -/
theorem rateGraph_migrationGenerator_adj (δ : Set (TaxonPair K)) {θ : TaxonPair K → ℝ}
    {π : Fin K → ℝ} {μ : ℝ} (hθ : ∀ e, 0 < θ e) (hπ : ∀ a, 0 < π a) (hμ : 0 < μ)
    (e : TaxonPair K) :
    (rateGraph (migrationGenerator δ θ π μ)).Adj e.1.1 e.1.2 ↔ e ∈ δ := by
  obtain ⟨⟨a, b⟩, hab⟩ := e
  change a < b at hab
  by_cases h : (⟨(a, b), hab⟩ : TaxonPair K) ∈ δ
  · exact iff_of_true ⟨hab.ne, Or.inl (by
      simpa [migrationGenerator, gtrRate, distance, hab.ne, hab, h] using
        mul_pos hμ (mul_pos (hθ ⟨(a, b), hab⟩) (hπ b)))⟩ h
  · simp [rateGraph, migrationGenerator, gtrRate, distance, hab.ne, hab.ne', hab,
      not_lt.mpr hab.le, h]

end Domains.Biology.Phylogenetics.MigrationSelection
