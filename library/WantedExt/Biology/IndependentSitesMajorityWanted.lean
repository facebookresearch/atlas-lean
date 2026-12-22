/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.MultispeciesCoalescentSitePatterns
public import Mathlib.Probability.Independence.Basic

/-! # Independent-sites likelihood selects the majority site pattern -/

@[expose] public section

namespace WantedExt.Biology.IndependentSitesMajorityWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent.SitePatterns

local instance : MeasurableSpace SitePattern := ⊤

/-- Counts pooled over the loci. -/
def pooledCounts {m : ℕ} (x : Fin m → SitePattern → ℕ) (j : SitePattern) : ℕ :=
  ∑ i, x i j

/-- The cherry pattern has strictly more occurrences than either other cherry pattern. -/
def StrictMajority (x : SitePattern → ℕ) (S : RootedTriple) : Prop :=
  ∀ S', S' ≠ S → x S'.cherryPattern < x S.cherryPattern

/-- Choose the largest cherry-pattern count, resolving ties in the order `ab`, `bc`, `ca`. -/
def countEstimate (x : SitePattern → ℕ) : RootedTriple :=
  if x .yxx ≤ x .xxy ∧ x .xyx ≤ x .xxy then .ab
  else if x .xyx ≤ x .yxx then .bc else .ca

/-- Positive finite node ages on a resolved molecular-clock gene tree: cherry below root. -/
abbrev ClockAges := {t : ℝ × ℝ // 0 < t.2 ∧ t.2 < t.1}

/-- Concatenation likelihood under a single Jukes–Cantor molecular-clock gene tree. -/
noncomputable def concatenationLikelihood (x : SitePattern → ℕ) (G : RootedTriple)
    (t : ClockAges) : ℝ :=
  ∏ j, patternProb G t.1.1 t.1.2 j ^ x j

/-- An attained concatenation maximum over all three resolved clock trees and their ages. -/
def IsConcatenationEstimate (x : SitePattern → ℕ) (G : RootedTriple) (t : ClockAges) : Prop :=
  ∀ G' t', concatenationLikelihood x G' t' ≤ concatenationLikelihood x G t

/-- Every attained isml or concatenation estimate has the indicated topology. -/
def LikelihoodsSelect (x : SitePattern → ℕ) (S : RootedTriple) : Prop :=
  (∀ S' p', IsIsmlEstimate x S' p' → S' = S) ∧
    ∀ G t, IsConcatenationEstimate x G t → G = S

/-- Probability of an entire locus: sites are conditionally independent on one shared
gene tree and its node ages, which are integrated against the multispecies coalescent. -/
noncomputable def locusPatternProb (n : ℕ) (S : RootedTriple) (p : Params)
    (y : Fin n → SitePattern) : ℝ :=
  ∫ t : ℝ × ℝ, ∑ G, mscDensity S p G t * ∏ k, patternProb G t.1 t.2 (y k)

/-- Counts of each pattern in one locus. -/
def locusCounts {n : ℕ} (y : Fin n → SitePattern) (j : SitePattern) : ℕ :=
  (Finset.univ.filter fun k => y k = j).card

/-- Counts pooled over the first `m` loci of a sequence of observations. -/
def observedCounts {Ω : Type*} {n : ℕ} (X : ℕ → Ω → Fin n → SitePattern)
    (m : ℕ) (ω : Ω) (j : SitePattern) : ℕ :=
  ∑ i ∈ Finset.range m, locusCounts (X i ω) j

/-- For site-pattern counts at `m` loci of `n` sites each, independent-sites maximum
likelihood under the three-species multispecies coalescent, a molecular clock, and
Jukes–Cantor substitutions selects the strictly largest pooled cherry-pattern count.
For true tree `S`, its cherry pattern has greater marginal probability
than either other cherry pattern, and the other two probabilities agree. At every common
parameter value the majority topology has strictly greater isml likelihood; the same holds
for concatenation at every common pair of clock ages. Consequently all attained maxima of
both likelihoods have that topology, agreeing with the parameter-free count estimator.

`Params` requires finite `0 < τ₁ < τ₀` and positive finite ancestral population sizes
`θ₀, θ₁`, in expected substitutions per site (`θ = 4 N μ`, substitution rate `μ = 1`).
Concatenation ranges over finite `0 < t₁ < t₀`; no existence of a likelihood maximizer is
asserted. With a fixed positive number `n` of sites per locus, measurable independent loci
having the joint MSC–JC law `locusPatternProb`, the probability that the count estimator and
all attained likelihood estimates select the true tree tends to one as `m → ∞`.
Sites within a locus share their genealogy; independence is assumed only between loci.

Source: T. Zhu and Z. Yang, "Complexity of the simplest species tree problem",
Molecular Biology and Evolution 38 (2021), 3993–4009, Theorem 3 and the sections on
concatenation and isml, https://doi.org/10.1093/molbev/msab009. The source does not prove the
strict concatenation-likelihood inequality at every common pair of clock ages, nor the
convergence for the count estimator and the concatenation estimates; it states the consistency
of the isml species-tree estimate (Table 3, note). -/
public theorem_wanted isml_selects_majority_and_consistent (S : RootedTriple) (p : Params) :
    (∀ S' : RootedTriple, S' ≠ S →
      marginalPatternProb S p S'.cherryPattern < marginalPatternProb S p S.cherryPattern) ∧
    (∀ S' S'' : RootedTriple, S' ≠ S → S'' ≠ S →
      marginalPatternProb S p S'.cherryPattern = marginalPatternProb S p S''.cherryPattern) ∧
    (∀ (m n : ℕ) (x : Fin m → SitePattern → ℕ), (∀ i, ∑ j, x i j = n) →
      ∀ T : RootedTriple, StrictMajority (pooledCounts x) T →
        countEstimate (pooledCounts x) = T ∧
        (∀ (p' : Params) (T' : RootedTriple), T' ≠ T →
          ismlLikelihood (pooledCounts x) T' p' < ismlLikelihood (pooledCounts x) T p') ∧
        (∀ (t : ClockAges) (G : RootedTriple), G ≠ T →
          concatenationLikelihood (pooledCounts x) G t <
            concatenationLikelihood (pooledCounts x) T t) ∧
        LikelihoodsSelect (pooledCounts x) T) ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (n : ℕ), 0 < n → ∀ X : ℕ → Ω → Fin n → SitePattern,
      (∀ i, Measurable (X i)) → iIndepFun X ν →
      (∀ (i : ℕ) (y : Fin n → SitePattern),
        ν.real {ω | X i ω = y} = locusPatternProb n S p y) →
      Tendsto (fun m : ℕ => ν.real {ω |
        countEstimate (observedCounts X m ω) = S ∧
          LikelihoodsSelect (observedCounts X m ω) S}) atTop (𝓝 1)

end WantedExt.Biology.IndependentSitesMajorityWanted
