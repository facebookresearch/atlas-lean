/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Domains.Biology.Epidemiology.IntrahostHeterozygosity
public import MathlibExt.Probability.Statistics.Bayesian.FinitePosterior

import Mathlib.Tactic.Ring

/-!
# Assay outcomes and the COIL posterior for complexity of infection

The complexity of infection (COI) of a blood sample is the number `c` of distinct haploid parasite
lineages it contains. A biallelic SNP assay on the sample returns one of three outcomes: reference
only, alternate only, or polymorphic (both alleles present). COIL computes, for each candidate
`c`, the probability of each outcome when the alternate allele has frequency `p`, folds in a
genotyping error matrix `E` (`E g h` the probability of observing `h` when the true outcome is
`g`), and combines the assays of a barcode with a prior `π` on `{1, …, Cmax}` by Bayes' formula.

This file holds the outcome type and the finite formulas. The probabilistic model that they
describe, and the statement that they are the conditional probabilities of that model, are in
`WantedExt.Biology.Epidemiology.ComplexityOfInfectionWanted`.

## Main definitions

* `Outcome`: the three outcomes of a biallelic assay.
* `trueOutcome c x`: the outcome of an assay on `c` lineages of which `x` carry the alternate
  allele.
* `outcomeProb p c`: the probabilities `(1 - p) ^ c`, `p ^ c` and `1 - (1 - p) ^ c - p ^ c` of
  the three outcomes.
* `observedOutcomeProb E p c h`: `∑ g, outcomeProb p c g * E g h`.
* `coilPosterior`: the posterior mass of `c` given the observed outcomes of a set of assays.

The polymorphic probability reuses
`Domains.Biology.Epidemiology.IntrahostHeterozygosity.unrelatedHeterozygosity`, and the posterior
is `MathlibExt.Probability.Statistics.Bayesian.finitePosterior` on the candidates
`{1, …, Cmax}`.

## References

* K. Galinsky, C. Valim, A. Salmier, B. de Thoisy, L. Musset, E. Legrand, A. Faust,
  M. L. Baniecki, D. Ndiaye, R. F. Daniels, D. L. Hartl et al., *COIL: a methodology for
  evaluating malarial complexity of infection using likelihood from single nucleotide
  polymorphism data*, Malaria Journal 14 (2015), 4, Methods.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.ComplexityOfInfection

open Domains.Biology.Epidemiology.IntrahostHeterozygosity (unrelatedHeterozygosity)
open MathlibExt.Probability.Statistics.Bayesian (finitePosterior finiteEvidence)

/-- The outcome of a biallelic SNP assay on a sample: only the reference allele is present
(`ref`), only the alternate allele is present (`alt`), or both are present (`poly`).

Source: K. Galinsky et al., *COIL: a methodology for evaluating malarial complexity of infection
using likelihood from single nucleotide polymorphism data*, Malaria Journal 14 (2015), 4
(Methods). -/
inductive Outcome
  | ref
  | alt
  | poly
  deriving DecidableEq

/-- There are finitely many assay outcomes: `ref`, `alt` and `poly`. -/
instance instFintypeOutcome : Fintype Outcome :=
  Fintype.ofList [.ref, .alt, .poly] fun x => by cases x <;> simp

/-- Every set of assay outcomes is an event. -/
instance instMeasurableSpaceOutcome : MeasurableSpace Outcome := ⊤

/-- The σ-algebra on assay outcomes is discrete: every set of outcomes is measurable. -/
instance instDiscreteMeasurableSpaceOutcome : DiscreteMeasurableSpace Outcome := ⟨fun _ => trivial⟩

/-- The true outcome of an assay on `c` lineages of which `x` carry the alternate allele:
`ref` when `x = 0`, `alt` when `x = c` and `x ≠ 0`, and `poly` otherwise. For `c ≥ 1` and
`x ≤ c`, this is reference only for `x = 0`, alternate only for `x = c` and polymorphic for
`0 < x < c`. -/
def trueOutcome (c x : ℕ) : Outcome :=
  if x = 0 then .ref else if x = c then .alt else .poly

/-- The probabilities of the three true outcomes of an assay on `c` lineages whose alleles are
independent draws with alternate-allele frequency `p`: `(1 - p) ^ c` for `ref`, `p ^ c` for `alt`,
and `1 - p ^ c - (1 - p) ^ c` (`unrelatedHeterozygosity c p`) for `poly`. These values are the
probabilities only for `c ≥ 1` and `0 ≤ p ≤ 1`; outside that range they are just the algebraic
expressions.

Source: K. Galinsky et al., *COIL: a methodology for evaluating malarial complexity of infection
using likelihood from single nucleotide polymorphism data*, Malaria Journal 14 (2015), 4
(Methods). -/
noncomputable def outcomeProb (p : ℝ) (c : ℕ) : Outcome → ℝ
  | .ref => (1 - p) ^ c
  | .alt => p ^ c
  | .poly => unrelatedHeterozygosity c p

/-- The polymorphic probability in the form `1 - (1 - p) ^ c - p ^ c`. -/
theorem outcomeProb_poly (p : ℝ) (c : ℕ) :
    outcomeProb p c .poly = 1 - (1 - p) ^ c - p ^ c := by
  simp only [outcomeProb, unrelatedHeterozygosity]
  ring

/-- The probability of observing outcome `h` on an assay with alternate-allele frequency `p` in a
sample of `c` lineages, when `E g h` is the probability of observing `h` given the true outcome
`g`: `∑ g, outcomeProb p c g * E g h`.

Source: K. Galinsky et al., *COIL: a methodology for evaluating malarial complexity of infection
using likelihood from single nucleotide polymorphism data*, Malaria Journal 14 (2015), 4
(Methods). -/
noncomputable def observedOutcomeProb (E : Outcome → Outcome → ℝ) (p : ℝ) (c : ℕ)
    (h : Outcome) : ℝ :=
  ∑ g, outcomeProb p c g * E g h

/-- The COIL posterior mass of the complexity of infection `c`, for a prior `π` on
`{1, …, Cmax}`, error matrix `E`, alternate-allele frequencies `p i` and observed outcomes `h i`
on the assays `i ∈ S` (the assays that did not fail). For `c ∈ {1, …, Cmax}` it is the Bayes
update `finitePosterior` of the prior `π` restricted to `{1, …, Cmax}` by the likelihood
`∏ i ∈ S, observedOutcomeProb E (p i) c (h i)`, that is
`π c * ∏ i ∈ S, observedOutcomeProb E (p i) c (h i)` divided by the sum of the same expression
over `c' ∈ {1, …, Cmax}` (`coilPosterior_apply`); by Lean's division convention it is `0` when
that sum is `0`. For `c` outside `{1, …, Cmax}` its value is `0`.

Source: K. Galinsky et al., *COIL: a methodology for evaluating malarial complexity of infection
using likelihood from single nucleotide polymorphism data*, Malaria Journal 14 (2015), 4
(Methods). -/
noncomputable def coilPosterior {ι : Type*} (π : ℕ → ℝ) (Cmax : ℕ) (E : Outcome → Outcome → ℝ)
    (p : ι → ℝ) (S : Finset ι) (h : ι → Outcome) (c : ℕ) : ℝ :=
  if hc : c ∈ Finset.Icc 1 Cmax then
    finitePosterior (fun c' : Finset.Icc 1 Cmax => π c')
      (fun c' => ∏ i ∈ S, observedOutcomeProb E (p i) c' (h i)) ⟨c, hc⟩
  else 0

/-- The COIL posterior as an explicit formula: for `c ∈ {1, …, Cmax}` it is
`π c * ∏ i ∈ S, observedOutcomeProb E (p i) c (h i)` divided by the sum of the same expression
over `c' ∈ {1, …, Cmax}`, and it is `0` otherwise. -/
theorem coilPosterior_apply {ι : Type*} (π : ℕ → ℝ) (Cmax : ℕ) (E : Outcome → Outcome → ℝ)
    (p : ι → ℝ) (S : Finset ι) (h : ι → Outcome) (c : ℕ) :
    coilPosterior π Cmax E p S h c =
      if c ∈ Finset.Icc 1 Cmax then
        (π c * ∏ i ∈ S, observedOutcomeProb E (p i) c (h i)) /
          ∑ c' ∈ Finset.Icc 1 Cmax, π c' * ∏ i ∈ S, observedOutcomeProb E (p i) c' (h i)
      else 0 := by
  by_cases hc : c ∈ Finset.Icc 1 Cmax
  · rw [coilPosterior, dite_eq_left hc, ite_eq_left hc, ← Finset.sum_coe_sort (Finset.Icc 1 Cmax)]
    rfl
  · rw [coilPosterior, dite_eq_right hc, ite_eq_right hc]

end Domains.Biology.Epidemiology.ComplexityOfInfection
