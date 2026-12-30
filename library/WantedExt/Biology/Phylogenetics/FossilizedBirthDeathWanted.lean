/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TimeDependentFossilizedBirthDeath

/-! # Identifiability of time-dependent fossilized birth–death rates -/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FossilizedBirthDeath

open MeasureTheory Set

/-- **Identifiability of the time-dependent fossilized birth–death model.** Starting with
one lineage at fixed age `T > 0`, take nonnegative integrable speciation, extinction and
non-removing fossil sampling rates on `[0,T]`. Compare densities for every ranked tree, up to
Lebesgue null sets of event ages. Complete-tree densities determine all three rates a.e.

For reconstruction, let `ρ ∈ [0,1]` be the present sampling probability. Require the weighted
birth integral in `SamplingConditions` to be finite and either `ρ > 0` or a positive fossil
rate at zero with all rates continuous there from the right. The no-sample equation starting
at `1 - ρ` has a unique extended solution on `[0,T]`, taking values in `[0,1)` at positive ages.
If in both models the fossil rate is also positive a.e., the reconstructed-tree densities
conditioned on at least one sample determine the rates a.e. and `ρ` exactly. These trees
distinguish sampled ancestors from terminal fossils, even when no present tips are sampled.

Source: [K. Truman, T. G. Vaughan, A. Gavryushkin and A. S. Gavryushkina,
*The Fossilized Birth-Death Model Is Identifiable* (Proposition 1, Theorems 2 and 4,
Eqs. (1)–(4) and (10))][truman2025fossilized] (not read; unverified). -/
public theorem_wanted identifiable (T : ℝ) (hT : 0 < T) (p : Rates) (hp : p.Valid T) :
    (∀ q : Rates, q.Valid T →
      SameDensities T (p.completeDensity T) (q.completeDensity T) → p.AgreeAE q T) ∧
    (∀ ρ : ℝ, p.SamplingConditions T ρ →
      ∃ E : ℝ → ℝ, p.IsNoSampleSolution T ρ E ∧
        (∀ t ∈ Ioc 0 T, E t ∈ Ico 0 1) ∧
        ∀ F : ℝ → ℝ, p.IsNoSampleSolution T ρ F → EqOn F E (Icc 0 T)) ∧
    (∀ (q : Rates) (ρ σ : ℝ) (E F : ℝ → ℝ), q.Valid T →
      p.SamplingConditions T ρ → q.SamplingConditions T σ →
      (∀ᵐ t ∂volume.restrict (Icc 0 T), 0 < p.fossil t) →
      (∀ᵐ t ∂volume.restrict (Icc 0 T), 0 < q.fossil t) →
      p.IsNoSampleSolution T ρ E → q.IsNoSampleSolution T σ F →
      SameDensities T (p.reconstructedDensity T ρ E) (q.reconstructedDensity T σ F) →
      p.AgreeAE q T ∧ ρ = σ)

end Domains.Biology.Phylogenetics.FossilizedBirthDeath
