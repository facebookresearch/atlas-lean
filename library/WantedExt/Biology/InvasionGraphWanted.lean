/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.InvasionGraph
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-! # Invasion graph of an ecological community -/

@[expose] public section

namespace WantedExt.Biology.InvasionGraphWanted

open MeasureTheory Set Filter
open Domains.Biology.Dynamics.InvasionGraph
open MathlibExt.Dynamics.Ergodic
open scoped NNReal

/-- **Invasion graph of an ecological community.** For the ecological equations on
`K = [0, ∞)ⁿ × Y`, assume (A1), a solution semiflow, a compact global attractor (A2),
nonzero invasion rates for absent species on the extinction boundary (A3a), and agreement
of invasion signs for ergodic measures with the same species support (A3b).
For every ergodic measure, each resident species has zero invasion growth rate.
The invasion scheme is the common sign table on the proper realized subcommunities;
the empty community is a vertex. An edge `S → T` means `S ≠ T`, positive invasion signs
at `S` for every species in `T \ S`, and negative invasion signs at `T` for every species
in `S \ T`. A complete boundary trajectory from the face of `S` to the face of `T`
therefore gives such an edge.

The auxiliary space is `ℝᵈ`, with compact nonempty `Y`, and `n ≥ 1`, as in the source.
The per-capita rates are continuous. Assumption (A1) is local Lipschitz continuity of
the combined vector field; `hΦ` explicitly supplies its solution semiflow. The model,
faces, extinction set, species supports, integral growth rates, sign table, and graph
are reused from `Domains.Biology.Dynamics.InvasionGraph`. Its
smallest-full-measure-face characterization supplies the species-support context.

Source: J. Hofbauer and S. J. Schreiber, "Permanence via invasion graphs: incorporating
community assembly into modern coexistence theory", Journal of Mathematical Biology
85 (2022), 54, Section 2, Lemma 1, Remark 1 and Appendix A, Lemma 2,
https://doi.org/10.1007/s00285-022-01815-2. -/
public theorem_wanted invasion_graph (n d : ℕ) (hn : 0 < n)
    (m : EcologicalModel n (Fin d → ℝ)) (hY : m.Y.Nonempty) (hYcompact : IsCompact m.Y)
    (hA1 : LocallyLipschitzOn m.K m.field)
    (hf : ∀ i, Continuous fun z : m.K => m.f i z)
    (Φ : Flow ℝ≥0 m.K) (hΦ : m.IsSolutionSemiflow Φ)
    (Γ : Set m.K) (hA2 : m.HasCompactAttractor Φ Γ)
    (hA3a : m.InvasionRatesNonzero Φ Γ) (hA3b : m.InvasionSignsAgree Φ) :
    (∀ μ : Measure m.K, IsExtremeInvariant Φ μ →
      ∀ i ∈ m.speciesSupport μ, m.growthRate μ i = 0) ∧
    (∀ (μ : Measure m.K), IsExtremeInvariant Φ μ → ∀ i,
      m.invasionSign Φ i (m.speciesSupport μ) = SignType.sign (m.growthRate μ i)) ∧
    (∀ S : Finset (Fin n), S ∈ m.subcommunities Φ ↔
      S ≠ Finset.univ ∧ ∃ μ : Measure m.K,
        IsExtremeInvariant Φ μ ∧ μ (Γ ∩ m.extinctionSet) = 1 ∧ m.speciesSupport μ = S) ∧
    (∅ ∈ m.subcommunities Φ) ∧
    (∀ (S : m.subcommunities Φ) (i : Fin n),
      m.invasionScheme Φ S i = m.invasionSign Φ i S) ∧
    (∀ S T : m.subcommunities Φ, (m.invasionGraph Φ).Adj S T ↔
      (S : Finset (Fin n)) ≠ T ∧
        (∀ j ∈ (T : Finset (Fin n)) \ S, 0 < m.invasionScheme Φ S j) ∧
        ∀ i ∈ (S : Finset (Fin n)) \ T, m.invasionScheme Φ T i < 0) ∧
    (∀ (γ : ℝ → m.K),
      (∀ (s : ℝ) (t : ℝ≥0), γ (s + t) = Φ t (γ s)) →
      (∀ s, γ s ∈ Γ ∩ m.extinctionSet) →
      ∀ S T : Finset (Fin n),
        (∀ p, MapClusterPt p atBot γ → p ∈ m.face S) →
        (∀ p, MapClusterPt p atTop γ → p ∈ m.face T) → S ≠ T →
        ∃ (hS : S ∈ m.subcommunities Φ) (hT : T ∈ m.subcommunities Φ),
          (m.invasionGraph Φ).Adj ⟨S, hS⟩ ⟨T, hT⟩)

end WantedExt.Biology.InvasionGraphWanted
