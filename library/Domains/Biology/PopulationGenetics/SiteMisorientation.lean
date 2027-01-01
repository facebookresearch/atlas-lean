/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Misorientation of a segregating site

At a biallelic site of a sample, the ancestral state is assigned wrongly with some error
probability. A wrong assignment exchanges the ancestral and derived labels, so the site is recorded
with `n - j` derived copies instead of `j`.

## Main definitions

* `recordedCountLaw`: the law of the recorded derived count at a site.
* `Internal.SegregatingCount`, `Internal.misorientedCount`: the derived counts of a segregating
  site, and the count after the two labels are exchanged.
* `Internal.unfoldedSpectrum`: the number of sites of a finite family in each frequency class.

## References

* [K. Zeng, B. C. Jackson and H. J. Barton, *Methods for Estimating Demography and Detecting
  Between-Locus Differences in the Effective Population Size and Mutation Rate* (New Approach, The
  General Model without Divergence Data, last paragraph, and Dealing with Polarization Errors,
  paragraph introducing Eq. (1))][zeng2019demography] (not read; unverified).
* [P. Tataru, M. Mollion, S. Glémin and T. Bataillon, *Inference of Distribution of Fitness Effects
  and Proportion of Adaptive Substitutions from Polymorphism Data* (Method, Notations and
  assumptions, and the paragraph preceding Eq. (7))][tataru2017inference] (not read; unverified).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace Domains.Biology.PopulationGenetics.SiteMisorientation

variable {n : ℕ}

namespace Internal

-- The possible numbers of derived copies at a segregating site of `n` gene copies: `1 ≤ j < n`.
abbrev SegregatingCount (n : ℕ) : Type := Set.Ico 1 n

-- The derived count `n - j` after the ancestral and derived labels are exchanged.
def misorientedCount (j : SegregatingCount n) : SegregatingCount n :=
  ⟨n - j, by have := j.2; rw [Set.mem_Ico] at this ⊢; omega⟩

-- The number of sites of the finite family `ι` with derived count `i`; it is `0` unless
-- `1 ≤ i < n`.
def unfoldedSpectrum {ι : Type*} [Fintype ι] (j : ι → SegregatingCount n) (i : ℕ) : ℕ :=
  #{s | (j s : ℕ) = i}

end Internal

open Internal

/-- **Misorientation of a segregating site.** At a biallelic site in a sample of `n ≥ 2` gene
copies, let `j` be the number carrying the derived allele, with `1 ≤ j < n` (for `n ≤ 1` there is
no such `j`). Polarization assigns one of the two alleles the ancestral state, and the assignment
is wrong with probability `ε ∈ [0, 1]`. The recorded derived count is `j` if the assignment is
correct and `n - j` if it is wrong. This definition is the law of the recorded count on
`{1, …, n - 1}`: it gives mass `1 - ε` to `j` and mass `ε` to `n - j`, and mass `1` to `j` when
`n - j = j`.

For a finite family of segregating sites with true counts `j s`, `Internal.unfoldedSpectrum j i` is
the number of sites with `j s = i`: this is the true unfolded spectrum `ξ i`, for `1 ≤ i < n`. The
recorded spectrum is `Internal.unfoldedSpectrum` of the recorded counts. Nothing is assumed about
the joint law of the assignments at different sites.

Source: [K. Zeng, B. C. Jackson and H. J. Barton, *Methods for Estimating Demography and Detecting
Between-Locus Differences in the Effective Population Size and Mutation Rate* (New Approach, The
General Model without Divergence Data, last paragraph, and Dealing with Polarization Errors,
paragraph introducing Eq. (1))][zeng2019demography] (not read; unverified).

Source: [P. Tataru, M. Mollion, S. Glémin and T. Bataillon, *Inference of Distribution of Fitness
Effects and Proportion of Adaptive Substitutions from Polymorphism Data* (Method, Notations and
assumptions, and the paragraph preceding Eq. (7))][tataru2017inference] (not read; unverified). -/
noncomputable def recordedCountLaw (ε : unitInterval) (j : SegregatingCount n) :
    Measure (SegregatingCount n) :=
  bernoulliMeasure (misorientedCount j) j ε

/-- The law of the recorded derived count is a probability measure. -/
instance instIsProbabilityMeasureRecordedCountLaw (ε : unitInterval) (j : SegregatingCount n) :
    IsProbabilityMeasure (recordedCountLaw ε j) :=
  inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure (misorientedCount j) j ε))

end Domains.Biology.PopulationGenetics.SiteMisorientation
