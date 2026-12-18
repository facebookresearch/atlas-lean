/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.SFSCompositeLikelihood

/-!
# Low-mutation class probabilities of the site frequency spectrum

Excoffier, Dupanloup, Huerta-Sánchez, Sousa and Foll, *Robust Demographic Inference from
Genomic and SNP Data* (2013), Methods, equation (1), state that the probability of derived
allele frequency `i` is the ratio `p_i = E(t_i) / E(T)` of the expected class-`i` branch length
to the expected total tree length (`expectedFraction`). At a positive mutation rate a site may
carry several mutations, so the statement here takes the low-mutation sense: for the
class-resolved Poisson mutation counts of a site (`siteCountLaw`), the probability of exactly one
mutation, on a branch of class `i`, is `(1 - P₀) p_i` to first order in the rate, where `P₀` is the
probability of no mutation.
-/

@[expose] public section

open MeasureTheory Filter Topology Asymptotics
open scoped NNReal
open Domains.Biology.PopulationGenetics.Coalescent.SFSCompositeLikelihood

namespace WantedExt.Biology.PopulationGenetics.Coalescent.SFSCompositeLikelihoodWanted

/-- **Low-mutation class probability of a polymorphic site.** Let `P` be a probability law of
genealogies, and let `t ω i ≥ 0` be measurable class lengths (for one population, the total
length of the branches of `ω` subtending exactly `i` sampled sequences), each with finite mean,
whose total $T$ has positive mean. At mutation rate $\mu \ge 0$, let a site's class-resolved
mutation counts have the law `siteCountLaw P t ht μ` (given the genealogy, independent Poisson
counts with means $\mu t_i$), let $P_0(\mu)$ be the probability that the site carries no mutation,
and let $q_i(\mu)$ be the probability that it carries exactly one mutation, on a branch of class
`i`. With $p_i = E(t_i) / E(T)$ (`expectedFraction`):

1. $q_i(\mu) - (1 - P_0(\mu))\,p_i = o(\mu)$ as $\mu \to 0$;
2. $q_i(\mu) / (1 - P_0(\mu)) \to p_i$ as $\mu \to 0$ through positive rates: given that the site
   carries a mutation, the conditional probability that it carries exactly one, on a branch of
   class `i`, tends to $p_i$.

Source: [L. Excoffier, I. Dupanloup, E. Huerta-Sánchez, V. C. Sousa and M. Foll, *Robust
Demographic Inference from Genomic and SNP Data* (Methods, Eq. (1), p. 10)][excoffier2013robust]
gives $p_i$ as the probability of derived allele frequency `i`. The source does not prove this
low-mutation statement. -/
theorem_wanted classProbability_lowMutation {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] (P : Measure Ω) [IsProbabilityMeasure P] (t : Ω → ι → ℝ≥0)
    (ht : Measurable t) (hint : ∀ i, Integrable (fun ω => (t ω i : ℝ)) P)
    (hT : 0 < ∫ ω, treeLength (fun i => (t ω i : ℝ)) ∂P) (i : ι) :
    (fun μ : ℝ≥0 => (siteCountLaw P t ht μ).real {Pi.single i 1} -
        (1 - (siteCountLaw P t ht μ).real {0}) * expectedFraction P (fun ω j => (t ω j : ℝ)) i)
      =o[𝓝 0] (fun μ : ℝ≥0 => (μ : ℝ)) ∧
    Tendsto (fun μ : ℝ≥0 => (siteCountLaw P t ht μ).real {Pi.single i 1} /
        (1 - (siteCountLaw P t ht μ).real {0}))
      (𝓝[>] 0) (𝓝 (expectedFraction P (fun ω j => (t ω j : ℝ)) i))

end WantedExt.Biology.PopulationGenetics.Coalescent.SFSCompositeLikelihoodWanted
