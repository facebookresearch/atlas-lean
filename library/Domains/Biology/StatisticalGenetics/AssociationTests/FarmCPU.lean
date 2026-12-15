/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MixedModel
import Mathlib.Data.Finset.Max

/-!
# FarmCPU fixed- and random-effect models

This file formalizes the source-supported core of FarmCPU (fixed and random model circulating
probability unification):

* a finite phenotype/genotype sample and the fixed-effect predictor with pseudo-QTN covariates;
* a fixed-effect moment model and a supplied marker-specific fit/test interface that does not assert
  fit existence or full column rank;
* substitution of the smallest available p-value for a pseudo-QTN's own coefficient across eligible
  marker-specific fits, with explicit missing and empty cases;
* the random-effect moment model `yᵢ = uᵢ + eᵢ`, `E[uᵢ] = 0` and
  `Cov(uᵢ, uⱼ) = 2 Kᵢⱼ σₐ²`, where a supplied procedure computes `K` from the whole sample and the
  pseudo-QTN set; it is not required to use only the genotypes of the pseudo-QTNs.

No Gaussian law for the genetic effect is assumed. The full FarmCPU heuristic—binning, pseudo-QTN
selection and pruning, REML optimization, stopping, complexity and statistical calibration—is not
formalized here.

## Main definitions

* `Sample`, `fixedEffectPredictor`, `FixedEffectMomentModel`: finite data and Equation (3).
* `FixedEffectFit`, `FixedEffectScan`: supplied eligible fits and coefficient tests.
* `FixedEffectScan.substitutedPValue`: the Step 3 minimum, returning `none` without a candidate.
* `RandomEffectMomentModel`: the expectation/covariance form of Equation (4).

## References

* [X. Liu, M. Huang, B. Fan, E. S. Buckler and Z. Zhang,
  *Iterative Usage of Fixed and Random Effect Models for Powerful and Efficient Genome-Wide
  Association Studies* (Materials and Methods, “FarmCPU method”, Equations (3)–(4) and
  Steps 2–3, p. 17)][liu2016farmcpu].
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Domains.Biology.StatisticalGenetics.FarmCPU

universe u v w

/-- A finite FarmCPU sample: one phenotype per individual and one genotype per individual-marker
pair.

The typeclass arguments make both the sample and marker index sets finite; no missing-data
convention is imposed.

Source: [Liu et al., *Iterative Usage of Fixed and Random Effect Models for Powerful and Efficient
Genome-Wide Association Studies* (Equation (3), p. 17)][liu2016farmcpu].
-/
structure Sample (Individual : Type u) (Marker : Type v) [Fintype Individual]
    [Fintype Marker] where
  /-- Observed phenotype for each individual. -/
  phenotype : Individual → ℝ
  /-- Genotype matrix, indexed by individual and marker. -/
  genotype : Matrix Individual Marker ℝ

/-- A supplied test of one fitted coefficient. `estimate` records the coefficient to which the test
applies, and `pValue_mem` records only the numeric p-value range. This interface does not assert
calibration or specify a testing procedure.

Source: derived here as a typed input interface for the association tests and p-values in
[Liu et al., *Iterative Usage of Fixed and Random Effect Models for Powerful and Efficient
Genome-Wide Association Studies* (Steps 2–3, p. 17)][liu2016farmcpu]. -/
structure CoefficientTest where
  /-- Fitted coefficient tested by this result. -/
  estimate : ℝ
  /-- Supplied p-value. -/
  pValue : ℝ
  /-- A p-value lies in the unit interval. -/
  pValue_mem : pValue ∈ Set.Icc (0 : ℝ) 1

variable {Individual : Type u} {Marker : Type v} [Fintype Individual] [Fintype Marker]
  [DecidableEq Marker]

/-- The fixed part of the FarmCPU fixed-effect model for one tested marker: the sum of the selected
pseudo-QTN genotype effects plus the tested-marker genotype effect.

The coefficient function is read only at `insert tested pseudoQTNs`. An eligible marker-specific
`FixedEffectFit` also requires `tested ∉ pseudoQTNs`, so the tested marker index is included only
once; different indices may have identical columns.

Source: [Liu et al., *Iterative Usage of Fixed and Random Effect Models for Powerful and Efficient
Genome-Wide Association Studies* (Equation (3), p. 17)][liu2016farmcpu]. -/
def fixedEffectPredictor (genotype : Matrix Individual Marker ℝ) (pseudoQTNs : Finset Marker)
    (tested : Marker) (coefficient : Marker → ℝ) (i : Individual) : ℝ :=
  (∑ q ∈ pseudoQTNs, genotype i q * coefficient q) +
    genotype i tested * coefficient tested

/-- The residual moment assumptions shared by the FarmCPU fixed- and random-effect models: each
individual residual is square-integrable, has mean zero and has the common variance
`residualVariance`. No distribution family or independence assumption is included.

Source: [Liu et al., *Iterative Usage of Fixed and Random Effect Models for Powerful and Efficient
Genome-Wide Association Studies* (Equations (3)–(4), p. 17)][liu2016farmcpu]. -/
structure ResidualMomentModel {Ω : Type w} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (residual : Ω → Individual → ℝ)
    (residualVariance : ℝ) : Prop where
  /-- The common residual variance is nonnegative. -/
  variance_nonneg : 0 ≤ residualVariance
  /-- Each residual coordinate has a second moment. -/
  memLp : ∀ i, MemLp (fun ω => residual ω i) 2 P
  /-- Each residual coordinate has mean zero. -/
  mean_zero : ∀ i, ∫ ω, residual ω i ∂P = 0
  /-- Each residual coordinate has the supplied common variance. -/
  variance_eq : ∀ i, Var[fun ω => residual ω i; P] = residualVariance

/-- The FarmCPU fixed-effect moment model for one eligible tested marker. The response is defined by
`FixedEffectMomentModel.response`; its residual has the source's zero mean and common variance.
The coefficients and residual law are supplied, so this structure does not assert existence or
uniqueness of a fit.

Source: [Liu et al., *Iterative Usage of Fixed and Random Effect Models for Powerful and Efficient
Genome-Wide Association Studies* (Equation (3) and Step 2, p. 17)][liu2016farmcpu]. -/
structure FixedEffectMomentModel {Ω : Type w} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (sample : Sample Individual Marker)
    (pseudoQTNs : Finset Marker) (tested : Marker) where
  /-- The tested marker is not already a pseudo QTN, matching the source's eligible Step 2 fits;
  Step 3 handles a pseudo QTN's unavailable self-test by substitution. -/
  tested_not_mem : tested ∉ pseudoQTNs
  /-- Coefficients; only the pseudo-QTN and tested-marker entries are used. -/
  coefficient : Marker → ℝ
  /-- Residual random variables, one coordinate per individual. -/
  residual : Ω → Individual → ℝ
  /-- Common residual variance. -/
  residualVariance : ℝ
  /-- The source's residual moment assumptions. -/
  residualMoments : ResidualMomentModel P residual residualVariance

/-- The FarmCPU fixed-effect response `yᵢ` from Equation (3).

Source: [Liu et al., *Iterative Usage of Fixed and Random Effect Models for Powerful and Efficient
Genome-Wide Association Studies* (Equation (3), p. 17)][liu2016farmcpu]. -/
def FixedEffectMomentModel.response {Ω : Type w} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {sample : Sample Individual Marker}
    {pseudoQTNs : Finset Marker} {tested : Marker}
    (model : FixedEffectMomentModel P sample pseudoQTNs tested) : Ω → Individual → ℝ :=
  fun ω i =>
    fixedEffectPredictor sample.genotype pseudoQTNs tested model.coefficient i + model.residual ω i

/-- One supplied, eligible marker-specific fit record for a finite sample. Its fitted coefficients
are bound to their coefficient tests by `coefficientTest_estimate`. Tests may be absent, and neither
full column rank nor existence, uniqueness, identifiability, an estimation method or p-value
calibration is asserted.

Source: [Liu et al., *Iterative Usage of Fixed and Random Effect Models for Powerful and Efficient
Genome-Wide Association Studies* (Equation (3) and Step 2, p. 17)][liu2016farmcpu]. -/
structure FixedEffectFit (sample : Sample Individual Marker) (pseudoQTNs : Finset Marker)
    (tested : Marker) where
  /-- Only markers outside the pseudo-QTN set are eligible for a Step 2 tested-marker fit. This
  condition does not assert full column rank or coefficient identifiability. -/
  tested_not_mem : tested ∉ pseudoQTNs
  /-- Supplied fitted coefficients; only the design entries are used. -/
  coefficient : Marker → ℝ
  /-- Supplied residuals for the observed finite sample. -/
  residual : Individual → ℝ
  /-- The observed response decomposes into the fitted fixed part and residual. -/
  fitted : ∀ i, sample.phenotype i =
    fixedEffectPredictor sample.genotype pseudoQTNs tested coefficient i + residual i
  /-- Optional tests for coefficients in this fit. -/
  coefficientTest : (q : ↥(insert tested pseudoQTNs)) → Option CoefficientTest
  /-- Every supplied test records the coefficient from this fit to which it applies. -/
  coefficientTest_estimate : ∀ q test, coefficientTest q = some test →
    test.estimate = coefficient q.1

/-- Supplied FarmCPU fixed-effect fits. A fit can only be requested for a marker outside the
pseudo-QTN set, and the result is optional to expose singular, missing or otherwise unavailable
fits rather than assuming they exist.

Source: [Liu et al., *Iterative Usage of Fixed and Random Effect Models for Powerful and Efficient
Genome-Wide Association Studies* (Steps 2–3, p. 17)][liu2016farmcpu]. -/
structure FixedEffectScan (sample : Sample Individual Marker) (pseudoQTNs : Finset Marker) where
  /-- Optional fit for each eligible tested marker. -/
  fit : (tested : Marker) → tested ∉ pseudoQTNs → Option (FixedEffectFit sample pseudoQTNs tested)

/-- The own-coefficient p-value for an eligible tested marker. A pseudo QTN has no self-fit and
returns `none`; an eligible marker also returns `none` if its fit or coefficient test is missing.

Source: derived here from the eligible Step 2 fits and the Step 3 unavailable-self-test case in
[Liu et al., *Iterative Usage of Fixed and Random Effect Models for Powerful and Efficient
Genome-Wide Association Studies* (Steps 2–3, p. 17)][liu2016farmcpu]. -/
def FixedEffectScan.markerPValue {sample : Sample Individual Marker}
    {pseudoQTNs : Finset Marker} (scan : FixedEffectScan sample pseudoQTNs)
    (tested : Marker) : Option ℝ :=
  if h : tested ∉ pseudoQTNs then
    (scan.fit tested h).bind fun fit =>
      (fit.coefficientTest ⟨tested, mem_insert_self tested pseudoQTNs⟩).map (·.pValue)
  else none

/-- The p-value of pseudo-QTN `q`'s own coefficient in the supplied fit that tests `tested`.
A marker already in the pseudo-QTN set has no marker-specific fit, while an eligible marker may
still have no fit or no test for `q`.

Source: [Liu et al., *Iterative Usage of Fixed and Random Effect Models for Powerful and Efficient
Genome-Wide Association Studies* (Step 3, p. 17)][liu2016farmcpu]. -/
def FixedEffectScan.pseudoQTNPValueAt {sample : Sample Individual Marker}
    {pseudoQTNs : Finset Marker} (scan : FixedEffectScan sample pseudoQTNs)
    (q : Marker) (hq : q ∈ pseudoQTNs) (tested : Marker) : Option ℝ :=
  if h : tested ∉ pseudoQTNs then
    (scan.fit tested h).bind fun fit =>
      (fit.coefficientTest ⟨q, mem_insert_of_mem hq⟩).map (·.pValue)
  else none

/-- The finite set of available p-values for pseudo-QTN `q`'s own coefficient across eligible
supplied marker-specific fits. Repeated values are collapsed, which does not change their
minimum.

Source: derived here as the finite candidate collection for
[Liu et al., *Iterative Usage of Fixed and Random Effect Models for Powerful and Efficient
Genome-Wide Association Studies* (Step 3,
p. 17)][liu2016farmcpu]. -/
noncomputable def FixedEffectScan.substitutionCandidates {sample : Sample Individual Marker}
    {pseudoQTNs : Finset Marker} (scan : FixedEffectScan sample pseudoQTNs)
    (q : Marker) (hq : q ∈ pseudoQTNs) : Finset ℝ := by
  classical
  exact (univ.val.filterMap fun tested => scan.pseudoQTNPValueAt q hq tested).toFinset

/-- FarmCPU pseudo-QTN substitution: the most significant (smallest) available p-value for `q`'s
own coefficient across eligible marker-specific fits. It returns `none` when no such test is
supplied. Equal minima give the same deterministic numeric result; no fit is chosen or claimed
unique.

Source: [Liu et al., *Iterative Usage of Fixed and Random Effect Models for Powerful and Efficient
Genome-Wide Association Studies* (Step 3, p. 17)][liu2016farmcpu]. -/
noncomputable def FixedEffectScan.substitutedPValue {sample : Sample Individual Marker}
    {pseudoQTNs : Finset Marker} (scan : FixedEffectScan sample pseudoQTNs)
    (q : Marker) (hq : q ∈ pseudoQTNs) : Option ℝ :=
  if h : (scan.substitutionCandidates q hq).Nonempty then
    some ((scan.substitutionCandidates q hq).min' h)
  else none

/-- A pseudo QTN has no own tested-marker p-value because its self-fit is ineligible.

Source: derived here from `FixedEffectScan.markerPValue`. -/
@[simp] theorem FixedEffectScan.markerPValue_eq_none_of_mem {sample : Sample Individual Marker}
    {pseudoQTNs : Finset Marker} (scan : FixedEffectScan sample pseudoQTNs)
    {tested : Marker} (h : tested ∈ pseudoQTNs) : scan.markerPValue tested = none := by
  simp [FixedEffectScan.markerPValue, h]

/-- Fits whose tested marker is a pseudo QTN do not contribute a substitution candidate.

Source: derived here from `FixedEffectScan.pseudoQTNPValueAt`. -/
@[simp] theorem FixedEffectScan.pseudoQTNPValueAt_eq_none_of_mem
    {sample : Sample Individual Marker} {pseudoQTNs : Finset Marker}
    (scan : FixedEffectScan sample pseudoQTNs) (q : Marker) (hq : q ∈ pseudoQTNs)
    {tested : Marker} (ht : tested ∈ pseudoQTNs) :
    scan.pseudoQTNPValueAt q hq tested = none := by
  simp [FixedEffectScan.pseudoQTNPValueAt, ht]

/-- A value is a substitution candidate exactly when it is supplied for `q` in some eligible
marker-specific fit.

Source: derived here from `FixedEffectScan.substitutionCandidates`. -/
@[simp] theorem FixedEffectScan.mem_substitutionCandidates_iff
    {sample : Sample Individual Marker} {pseudoQTNs : Finset Marker}
    (scan : FixedEffectScan sample pseudoQTNs) (q : Marker) (hq : q ∈ pseudoQTNs) (p : ℝ) :
    p ∈ scan.substitutionCandidates q hq ↔
      ∃ tested, scan.pseudoQTNPValueAt q hq tested = some p := by
  classical
  simp [FixedEffectScan.substitutionCandidates]

/-- Substitution returns `none` exactly when its finite candidate set is empty.

Source: derived here from `FixedEffectScan.substitutedPValue`. -/
@[simp] theorem FixedEffectScan.substitutedPValue_eq_none_iff
    {sample : Sample Individual Marker} {pseudoQTNs : Finset Marker}
    (scan : FixedEffectScan sample pseudoQTNs) (q : Marker) (hq : q ∈ pseudoQTNs) :
    scan.substitutedPValue q hq = none ↔ scan.substitutionCandidates q hq = ∅ := by
  classical
  simp [FixedEffectScan.substitutedPValue]

/-- Substitution returns `p` exactly when `p` is an available candidate no larger than every other
candidate. This characterizes deterministic ties without selecting a fit.

Source: derived here from `FixedEffectScan.substitutedPValue` and the finite-set minimum API. -/
theorem FixedEffectScan.substitutedPValue_eq_some_iff
    {sample : Sample Individual Marker} {pseudoQTNs : Finset Marker}
    (scan : FixedEffectScan sample pseudoQTNs) (q : Marker) (hq : q ∈ pseudoQTNs) (p : ℝ) :
    scan.substitutedPValue q hq = some p ↔
      p ∈ scan.substitutionCandidates q hq ∧
        ∀ r ∈ scan.substitutionCandidates q hq, p ≤ r := by
  classical
  constructor
  · intro hselected
    unfold FixedEffectScan.substitutedPValue at hselected
    split at hselected
    next hnonempty =>
      simp only [Option.some.injEq] at hselected
      subst p
      exact ⟨Finset.min'_mem _ hnonempty, fun r hr => Finset.min'_le _ r hr⟩
    next => simp at hselected
  · rintro ⟨hp, hleast⟩
    have hnonempty : (scan.substitutionCandidates q hq).Nonempty := ⟨p, hp⟩
    rw [FixedEffectScan.substitutedPValue, dite_eq_left hnonempty, Option.some.injEq]
    exact le_antisymm (Finset.min'_le _ p hp)
      (Finset.le_min' _ hnonempty p hleast)

omit [DecidableEq Marker] in
/-- The FarmCPU random-effect moment model. Its response is `uᵢ + eᵢ`; the total genetic effects
have mean zero and covariance `2 K σₐ²`, where `kinshipFrom sample pseudoQTNs` is the supplied
kinship matrix. The supplied procedure can use the whole sample as well as the candidate set; it
is not required to depend only on the selected genotype columns. The residual moments are those of
Equation (3).

This is deliberately a moment model: it assumes no Gaussian law and no independence between the
genetic effects and residuals, and therefore states no derived covariance for the whole response.
It also does not assert that a likelihood or REML fit exists.

Source: [Liu et al., *Iterative Usage of Fixed and Random Effect Models for Powerful and Efficient
Genome-Wide Association Studies* (Equation (4), p. 17)][liu2016farmcpu]. -/
structure RandomEffectMomentModel {Ω : Type w} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (sample : Sample Individual Marker)
    (kinshipFrom : Sample Individual Marker → Finset Marker → Matrix Individual Individual ℝ)
    (pseudoQTNs : Finset Marker) where
  /-- Total genetic-effect random variables. -/
  geneticEffect : Ω → Individual → ℝ
  /-- Residual random variables. -/
  residual : Ω → Individual → ℝ
  /-- Additive genetic variance `σₐ²`. -/
  geneticVariance : ℝ
  /-- Common residual variance `σₑ²`. -/
  residualVariance : ℝ
  /-- The genetic variance is nonnegative. -/
  geneticVariance_nonneg : 0 ≤ geneticVariance
  /-- Each total genetic-effect coordinate has a second moment. -/
  genetic_memLp : ∀ i, MemLp (fun ω => geneticEffect ω i) 2 P
  /-- Each total genetic-effect coordinate has mean zero. -/
  genetic_mean_zero : ∀ i, ∫ ω, geneticEffect ω i ∂P = 0
  /-- The total genetic-effect covariance is `2 K σₐ²`. -/
  genetic_covariance : ∀ i j,
    cov[fun ω => geneticEffect ω i, fun ω => geneticEffect ω j; P] =
      2 * kinshipFrom sample pseudoQTNs i j * geneticVariance
  /-- Residual zero-mean and common-variance assumptions. -/
  residualMoments : ResidualMomentModel P residual residualVariance

omit [DecidableEq Marker] in
/-- The FarmCPU random-effect response `yᵢ = uᵢ + eᵢ` from Equation (4).

Source: [Liu et al., *Iterative Usage of Fixed and Random Effect Models for Powerful and Efficient
Genome-Wide Association Studies* (Equation (4), p. 17)][liu2016farmcpu]. -/
def RandomEffectMomentModel.response {Ω : Type w} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {sample : Sample Individual Marker}
    {kinshipFrom : Sample Individual Marker → Finset Marker → Matrix Individual Individual ℝ}
    {pseudoQTNs : Finset Marker}
    (model : RandomEffectMomentModel P sample kinshipFrom pseudoQTNs) : Ω → Individual → ℝ :=
  fun ω i => model.geneticEffect ω i + model.residual ω i

omit [DecidableEq Marker] in
/-- The random-effect response is the total genetic effect plus the residual, exactly as in
Equation (4).

Source: [Liu et al., *Iterative Usage of Fixed and Random Effect Models for Powerful and Efficient
Genome-Wide Association Studies* (Equation (4), p. 17)][liu2016farmcpu]. -/
@[simp] theorem RandomEffectMomentModel.response_apply {Ω : Type w} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {sample : Sample Individual Marker}
    {kinshipFrom : Sample Individual Marker → Finset Marker → Matrix Individual Individual ℝ}
    {pseudoQTNs : Finset Marker}
    (model : RandomEffectMomentModel P sample kinshipFrom pseudoQTNs) (ω : Ω) (i : Individual) :
    model.response ω i = model.geneticEffect ω i + model.residual ω i :=
  rfl

end Domains.Biology.StatisticalGenetics.FarmCPU
