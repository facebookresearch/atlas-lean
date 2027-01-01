/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.SingleClassHBD
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Genotype law under inbreeding

At one locus the two emissions of the single-class homozygous-by-descent model describe
inheritance from one or two base genes. Only these emissions enter the law, not a model of
transitions along a chromosome.
-/

@[expose] public section

open ProbabilityTheory
open WantedExt.Biology.SingleClassHBDWanted (emission)

namespace Domains.Biology.PopulationGenetics

/-- The unordered genotype of an individual with inbreeding coefficient `F ∈ [0, 1]` relative
to a Hardy–Weinberg base with allele law `p`. The two copies are identical by descent with
probability `F`: in that case one draw from `p` supplies both alleles. Otherwise two distinct
base genes supply independent draws from `p`. There is no mutation or selection: alleles pass
unchanged and genotypes receive no fitness weighting.

Source: ATLAS, *Genotype frequencies of an inbred individual*, model at a single locus.
The page credits J. Felsenstein, *Theoretical Evolutionary Genetics* (GENOME 562, University
of Washington, December 2019), §V.2, equation (V-2), p. 219 (not read; unverified). -/
noncomputable def inbredGenotype {A : Type*} (p : PMF A) (F : unitInterval) : PMF (Sym2 A) :=
  (bernoulliMeasure true false F).toPMF.bind (emission p)

end Domains.Biology.PopulationGenetics
