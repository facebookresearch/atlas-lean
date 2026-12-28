/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.LogitLinearMixedModel
public import Domains.Biology.StatisticalGenetics.Eigenstrat
public import MathlibExt.Probability.Statistics.GeneralizedLeastSquaresBridge
public import MathlibExt.Probability.Statistics.RestrictedLikelihood.Derivatives
public import MathlibExt.Probability.FiniteProbability
public import Mathlib.Data.Finset.Sort

/-!
# Testing a time trend at a single variant

`Transect.directionalSelectionTest` assembles the single-variant test of Akbari et al.
The same diploid sample supplies the clustered counts, dates, and leave-one-chromosome-out GRM.
A `VariantTest` certifies a fixed point of the binomial working-logit update and first-order
stationarity of the working restricted likelihood for the drift, subject to its MAF-specific
floor. When the residual contrasts contain no drift information, the certificate uses the floor
as an explicit tie-break. A single working regression is not a fitted test. These are conditions,
not an assertion of uniqueness, global optimality or convergence of a numerical algorithm.
`Transect.individualTrendShare` uses a separate fit on singleton clusters with the original
individual dates, as in Methods Eq. (2), not coefficients or repeated dates from the clustered fit.

`gwasTailEnrichment` gives the minor-allele-frequency-adjusted enrichment used for empirical
calibration. The reported scale 1.51 is an observation from this study, not a universal correction
or the square root of its observed median inflation of 4.75. No normal null law is assumed.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped NNReal
open MathlibExt.Probability.Statistics.GeneralizedLeastSquaresBridge (glsEstimator)
open MathlibExt.Biology.StatisticalGenetics.Eigenstrat (alleleFreq)
open MathlibExt.Probability.FiniteProbability (sampleVar)

namespace Domains.Biology.PopulationGenetics.LogitLinearMixedModel

/-- A time transect records diploid allele counts `0,1,2` at the quality-controlled autosomal
markers, their chromosome labels, an assignment of individuals to nonempty clusters, and cluster
dates at or before the present, in units of twice the generation interval.

Sources: Akbari et al., *Nature* 654 (2026), Methods, “Testing for selection while correcting for
population structure”, Eq. (1), and “Covariance structure for the GLMM”, Eqs. (3)–(4). -/
structure Transect (N M C : ℕ) where
  /-- Number of copies of the counted allele in individual `i` at marker `j`.

Sources: Akbari et al., Methods, Eq. (4). -/
  genotype : Fin N → Fin M → Fin 3
  /-- Chromosome label for the leave-one-chromosome-out construction.

Sources: Akbari et al., Methods, “Covariance structure for the GLMM”, after Eq. (4). -/
  chromosome : Fin M → ℕ
  /-- Cluster containing each individual.

Sources: Akbari et al., Methods, Eq. (3). -/
  cluster : Fin N → Fin C
  /-- Every sampled cluster contains at least one diploid individual.

Sources: Akbari et al., Methods, “Fitting the generalized linear mixed model (GLMM)”. -/
  occupied : ∀ m, 0 < clusterSize cluster m
  /-- Sampling dates in units of twice the generation interval; the present is zero.

Sources: Akbari et al., Methods, Eq. (1). -/
  date : Fin C → Set.Iic (0 : ℝ)
  /-- Original date of each individual, before grouping individuals into clusters.

Sources: Akbari et al., Methods, “Proportion of variance explained by directional selection”. -/
  individualDate : Fin N → Set.Iic (0 : ℝ)

namespace Transect

variable {N M C : ℕ} (d : Transect N M C)

/-- The frequency of allele `j` over the individuals: their mean diploid dosage divided by two.

Sources: Akbari et al., Methods, “Covariance structure for the GLMM”, Eq. (4). -/
noncomputable def sampleFrequency (j : Fin M) : ℝ :=
  alleleFreq (fun i k => ((d.genotype i k : ℕ) : ℝ)) j

/-- All polymorphic reference markers on chromosomes other than that of the tested marker `j`.

Sources: Akbari et al., Methods, “Covariance structure for the GLMM”, following Eq. (4). -/
noncomputable def referenceMarkers (j : Fin M) : Finset (Fin M) :=
  Finset.univ.filter fun k => d.chromosome k ≠ d.chromosome j ∧
    0 < d.sampleFrequency k ∧ d.sampleFrequency k < 1

/-- The cluster relationship matrix for testing `j`: average the individual GRM over cluster
pairs, computing its standardized genotype products only at `referenceMarkers j`. An empty
panel gives the zero matrix by the underlying GRM convention; the test rejects such input.

Sources: Akbari et al., Methods, “Covariance structure for the GLMM”, Eqs. (3)–(4). -/
noncomputable def locoRelationship (j : Fin M) : Matrix (Fin C) (Fin C) ℝ :=
  let e := (d.referenceMarkers j).orderEmbOfFin rfl
  clusterRelationship d.cluster (genotypeRelationship
    (fun i k => ((d.genotype i (e k) : ℕ) : ℝ)) (fun k => d.sampleFrequency (e k)))

/-- The leave-one-chromosome-out cluster matrix is positive semidefinite, including for an
empty reference panel. Each retained frequency lies strictly between zero and one.

Sources: Derived here from Akbari et al., Methods, Eqs. (3)–(4). -/
theorem locoRelationship_posSemidef (j : Fin M) : (d.locoRelationship j).PosSemidef := by
  apply posSemidef_clusterRelationship
  apply posSemidef_genotypeRelationship
  intro k
  have h := (d.referenceMarkers j).orderEmbOfFin_mem rfl k
  have hf := (Finset.mem_filter.mp h).2.2
  exact ⟨hf.1.le, hf.2.le⟩

/-- The observed allele count at `j` in cluster `m`, summed over its diploid individuals.

Sources: Akbari et al., Methods, “Fitting the generalized linear mixed model (GLMM)”. -/
def observedCount (j : Fin M) (m : Fin C) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => d.cluster i = m), (d.genotype i j : ℕ)

/-- Binomial working weight `2 nₘ pₘ(1−pₘ)` with `pₘ = sigmoid(ηₘ)` at the working logits.

Sources: Sun et al., *Bioinformatics* 35 (2019), §2 (binomial PQL pseudo-data); Akbari et al.,
Methods, “Fitting the generalized linear mixed model (GLMM)”. -/
noncomputable def workingWeight (η : Fin C → ℝ) (m : Fin C) : ℝ :=
  2 * (clusterSize d.cluster m : ℝ) * Real.sigmoid (η m) * (1 - Real.sigmoid (η m))

/-- Nonempty clusters and finite working logits give strictly positive binomial working weights.

Sources: Derived here from the binomial model in Akbari et al., Methods, Eq. (1). -/
theorem workingWeight_pos (η : Fin C → ℝ) (m : Fin C) : 0 < d.workingWeight η m := by
  have hn : 0 < (clusterSize d.cluster m : ℝ) := by exact_mod_cast d.occupied m
  exact mul_pos (mul_pos (mul_pos zero_lt_two hn) (Real.sigmoid_pos _))
    (sub_pos.mpr (Real.sigmoid_lt_one _))

/-- Working response `ηₘ + (Yₘ − 2 nₘ pₘ)/wₘ`: the observed binomial residual divided by the
logit derivative of its mean. The observed counts are those of the tested variant.

Sources: Sun et al., *Bioinformatics* 35 (2019), §2 (PQL pseudo-data); Akbari et al.,
Supplementary Information §8 (binomial PQLseqPy fit). -/
noncomputable def workingResponse (j : Fin M) (η : Fin C → ℝ) (m : Fin C) : ℝ :=
  η m + (d.observedCount j m - 2 * (clusterSize d.cluster m : ℝ) * Real.sigmoid (η m)) /
    d.workingWeight η m

/-- The working covariance `V = diag(1/wₘ) + σ² K` for the variant, with nonnegative drift
variance and the leave-one-chromosome-out cluster relationship matrix.

Sources: Akbari et al., Methods, Eq. (1) and Supplementary Information §8; Sun et al.,
*Bioinformatics* 35 (2019), §2 (working linear mixed model). -/
noncomputable def workingCovariance (j : Fin M) (η : Fin C → ℝ) (drift : ℝ≥0) :
    Matrix (Fin C) (Fin C) ℝ :=
  diagonal (fun m => (d.workingWeight η m)⁻¹) + (drift : ℝ) • d.locoRelationship j

/-- `V` is positive definite even when the relationship matrix is singular or drift is zero.

Sources: Derived here from Akbari et al., Methods, Eqs. (1), (3)–(4), and the PQL weights. -/
theorem workingCovariance_posDef (j : Fin M) (η : Fin C → ℝ) (drift : ℝ≥0) :
    (d.workingCovariance j η drift).PosDef :=
  (posDef_diagonal_iff.mpr fun m => inv_pos.mpr (d.workingWeight_pos η m)).add_posSemidef
    ((d.locoRelationship_posSemidef j).smul drift.property)

/-- The two columns of the fixed-effect design: the intercept followed by sampling date.

Sources: Akbari et al., Methods, “Testing for selection while correcting for population
structure”, Eq. (1). -/
noncomputable def timeDesign : Matrix (Fin C) (Fin 2) ℝ :=
  fun m => ![1, (d.date m : ℝ)]

/-- For two distinct dates, the intercept and slope are identifiable in the working regression:
the inverse information `(Xᵀ V⁻¹ X)⁻¹` has a strictly positive slope diagonal.

Sources: Derived here from the design in Akbari et al., Methods, Eq. (1), and GLS covariance. -/
theorem slopeVariance_pos {m n : Fin C} (ht : d.date m ≠ d.date n) (j : Fin M)
    (η : Fin C → ℝ) (drift : ℝ≥0) :
    0 < (d.timeDesignᵀ * (d.workingCovariance j η drift)⁻¹ * d.timeDesign)⁻¹ 1 1 := by
  have hinj : Function.Injective d.timeDesign.mulVec := by
    intro a b h
    have he (i : Fin C) : a 0 + (d.date i : ℝ) * a 1 = b 0 + (d.date i : ℝ) * b 1 := by
      simpa [timeDesign, mulVec, dotProduct, Fin.sum_univ_two] using congrFun h i
    have hd : (d.date m : ℝ) - d.date n ≠ 0 := sub_ne_zero.mpr fun e => ht (Subtype.ext e)
    have hprod : ((d.date m : ℝ) - d.date n) * (a 1 - b 1) = 0 := by
      linear_combination he m - he n
    have hs := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hd)
    funext k
    fin_cases k
    · simpa [hs] using he m
    · exact hs
  have hpd := (d.workingCovariance_posDef j η drift).inv.conjTranspose_mul_mul_same hinj
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpd
  exact hpd.inv.diag_pos

/-- Make each individual their own cluster, retaining the same genotypes and chromosome labels
and replacing cluster dates by the original dates of those individuals.

Sources: Akbari et al., Methods, “Proportion of variance explained by directional selection”. -/
def unclustered : Transect N M N where
  genotype := d.genotype
  chromosome := d.chromosome
  cluster := id
  occupied i := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  date := d.individualDate
  individualDate := d.individualDate

/-- One working GLS update `(Xᵀ V⁻¹ X)⁻¹ Xᵀ V⁻¹ u` of the intercept and slope, computed from
this variant's pseudo-data. An update alone is not evidence of convergence.

Sources: Sun et al., *Bioinformatics* 35 (2019), §2; Akbari et al., Supplementary Information §8. -/
noncomputable def workingCoefficients (j : Fin M) (η : Fin C → ℝ) (τ : ℝ≥0) : Fin 2 → ℝ :=
  glsEstimator d.timeDesign (d.workingCovariance j η τ) (d.workingResponse j η)

/-- Working variance of the slope, entry `(1,1)` (zero-based) of `(Xᵀ V⁻¹ X)⁻¹`. With a
singular information matrix the total matrix inverse is zero; no such fit is certified.

Sources: Akbari et al., “Test of selection on single variants”; Sun et al., §2 (working LMM). -/
noncomputable def slopeVariance (j : Fin M) (η : Fin C → ℝ) (τ : ℝ≥0) : ℝ :=
  (d.timeDesignᵀ * (d.workingCovariance j η τ)⁻¹ * d.timeDesign)⁻¹ 1 1

open MathlibExt.Probability.Statistics.LinearModel.AverageInformation (precision)

/-- Updated working logits `X b + τ K P u`, where `b` is the working GLS coefficient, `u` the
working response and `P = V⁻¹ − V⁻¹X(XᵀV⁻¹X)⁻¹XᵀV⁻¹` the residual precision. The second term
is the predicted random effect, not an additional fixed covariate.

Sources: Sun et al., §2, binomial PQL working model; Akbari et al., Methods, Eq. (1) and
Supplementary Information §8. -/
noncomputable def workingLogitUpdate (j : Fin M) (η : Fin C → ℝ) (τ : ℝ≥0) : Fin C → ℝ :=
  let P := precision d.timeDesign (d.workingCovariance j η τ)
  d.timeDesign *ᵥ d.workingCoefficients j η τ +
    ((τ : ℝ) • d.locoRelationship j) *ᵥ (P *ᵥ d.workingResponse j η)

/-- Restricted-likelihood score for the drift variance `τ` in the working LMM, holding the
pseudo-data and weights fixed: `(uᵀ P K P u − tr(P K))/2`. The covariance derivative is the
variant's leave-one-chromosome-out `K`. This is the unscaled covariance parameterization.

Sources: S. Zhu, “Computing log-likelihood and its derivatives for restricted maximum likelihood”,
§3.2, Theorem 2, Eq. (18) with unit residual scale; Sun et al., §2 (AI fitting step). -/
noncomputable def driftScore (j : Fin M) (η : Fin C → ℝ) (τ : ℝ≥0) : ℝ :=
  let P := precision d.timeDesign (d.workingCovariance j η τ)
  let K := d.locoRelationship j
  let u := d.workingResponse j η
  (u ⬝ᵥ (P * K * P) *ᵥ u - (P * K).trace) / 2

/-- A valid stationary binomial PQL fit for this variant: the marker is polymorphic, the LOCO
panel is nonempty, the drift is feasible, and the working slope variance is positive. The logits
must equal the fixed-plus-random working update. The working REML drift score is zero in the
interior and nonpositive at the lower bound (the only feasible direction there is upwards).
When `P K = 0`, the working score cannot distinguish drift values; our additional convention
selects the MAF-specific floor rather than letting an arbitrary drift change the reported Z.
No general uniqueness or global optimality is asserted.

Sources: Akbari et al., Methods, “Testing for selection while correcting for population
structure” and Supplementary Information §8; Sun et al., §2; Zhu, §3.2, Eq. (18). The tie-break
for an unidentified drift is a convention of this definition, not an empirical claim. -/
def IsStationaryFit (j : Fin M) (η : Fin C → ℝ) (τ : ℝ≥0) (floor : ℝ → ℝ≥0) : Prop :=
  let f := d.sampleFrequency j
  let maf := min f (1 - f)
  0 < maf ∧ (d.referenceMarkers j).Nonempty ∧ floor maf ≤ τ ∧ 0 < d.slopeVariance j η τ ∧
    d.workingLogitUpdate j η τ = η ∧ d.driftScore j η τ ≤ 0 ∧
      (floor maf < τ → d.driftScore j η τ = 0) ∧
      (precision d.timeDesign (d.workingCovariance j η τ) * d.locoRelationship j = 0 →
        τ = floor maf)

/-- If the residual precision annihilates the relationship matrix, every certified fit uses the
specified lower bound. In particular two such fits at the same marker cannot use different drifts.

Sources: Consequence of the flat-drift convention in `IsStationaryFit` and the drift floor in
Akbari et al., Methods, “Testing for selection while correcting for population structure”. -/
theorem IsStationaryFit.drift_eq_floor_of_flat {d : Transect N M C} {j : Fin M}
    {η : Fin C → ℝ} {τ : ℝ≥0} {floor : ℝ → ℝ≥0} (h : d.IsStationaryFit j η τ floor)
    (hflat : precision d.timeDesign (d.workingCovariance j η τ) * d.locoRelationship j = 0) :
    τ = floor (min (d.sampleFrequency j) (1 - d.sampleFrequency j)) :=
  h.2.2.2.2.2.2.2 hflat

end Transect

/-- A certified single-variant fit on a specified transect, variant and MAF-dependent drift floor.
The stored logits and drift satisfy both the working mixed-model fixed point and the constrained
drift score equation. Its law, Z and significance are computed from this fit, not stored freely.

Sources: Akbari et al., Methods, Eq. (1), “Test of selection on single variants” and Supplementary
Information §8; Sun et al., §2. -/
structure VariantTest {N M C : ℕ} (d : Transect N M C) (j : Fin M) (floor : ℝ → ℝ≥0) where
  /-- Fitted cluster logits, fixed under the binomial working update.

Sources: Sun et al., §2; Akbari et al., Methods, Eq. (1). -/
  logits : Fin C → ℝ
  /-- Variant-specific drift variance at a constrained stationary point.

Sources: Akbari et al., Methods, “Testing for selection while correcting for population
structure”. -/
  drift : ℝ≥0
  /-- The fit certificate for these logits and this drift on these data.

Sources: Akbari et al., Methods, Eq. (1) and Supplementary Information §8; Sun et al., §2. -/
  isFit : d.IsStationaryFit j logits drift floor

/-- Test the two-sided alternative `s ≠ 0` to neutrality using the clustered binomial logit
mixed model. Accept candidate logits and drift only if they satisfy `IsStationaryFit` at this
variant; return `none` for an inadmissible or nonstationary working iterate. The resulting
certified fit supplies the joint law, signed statistic `ŝ/SE` and empirical two-sided decision.

Sources: Akbari et al., *Nature* 654 (2026), Methods, Eqs. (1), (3)–(4), “Test of selection on
single variants” and Supplementary Information §§3, 8; Sun et al., *Bioinformatics* 35, §2. -/
noncomputable def Transect.directionalSelectionTest {N M C : ℕ} (d : Transect N M C)
    (j : Fin M) (η : Fin C → ℝ) (τ : ℝ≥0) (floor : ℝ → ℝ≥0) : Option (VariantTest d j floor) := by
  classical
  exact if h : d.IsStationaryFit j η τ floor then some ⟨η, τ, h⟩ else none

/-- A candidate produces a test result exactly when it satisfies the variant-specific feasibility,
logit fixed-point and constrained drift stationarity conditions, including the flat-drift tie-break.

Sources: Derived here from Akbari et al., Methods, Eq. (1), and the working PQL fit. -/
theorem Transect.test_isSome_iff {N M C : ℕ} (d : Transect N M C) (j : Fin M) (η : Fin C → ℝ)
    (τ : ℝ≥0) (floor : ℝ → ℝ≥0) :
    (d.directionalSelectionTest j η τ floor).isSome ↔ d.IsStationaryFit j η τ floor := by
  unfold directionalSelectionTest
  split <;> simp_all

/-- The empirical cutoff as a scalar rule: the absolute value of the nominal Z divided by 1.51
must strictly exceed 5.45. This predicate does not assume that Z came from any particular fit.

Sources: Akbari et al., “Test of selection on single variants”, Fig. 1a and Supplementary
Information §3. -/
def exceedsStudyCutoff (z : ℝ) : Prop := 5.45 < |z / 1.51|

namespace VariantTest

variable {N M C : ℕ} {d : Transect N M C} {j : Fin M} {floor : ℝ → ℝ≥0}

/-- The joint Gaussian-random-effect and conditional binomial-count law at the certified fit.

Sources: Akbari et al., Methods, “Testing for selection while correcting for population
structure”, Eq. (1), and “Fitting the generalized linear mixed model (GLMM)”. -/
noncomputable def law (r : VariantTest d j floor) :
    Measure (EuclideanSpace ℝ (Fin C) × (Fin C → ℕ)) :=
  let b := d.workingCoefficients j r.logits r.drift
  mixedModelLaw (clusterSize d.cluster) (fun m => d.date m) (d.locoRelationship j)
    (b 0) (b 1) r.drift

/-- The reported joint law at a certified fit has total mass one.

Sources: Derived here from Akbari et al., Methods, Eq. (1) and the binomial cluster model. -/
theorem isProbabilityMeasure_law (r : VariantTest d j floor) : IsProbabilityMeasure r.law :=
  isProbabilityMeasure_mixedModelLaw

/-- The signed nominal test statistic `Z = ŝ/SE(ŝ)`, computed from the certified working fit.

Sources: Akbari et al., “Test of selection on single variants”. -/
noncomputable def z (r : VariantTest d j floor) : ℝ :=
  d.workingCoefficients j r.logits r.drift 1 / √(d.slopeVariance j r.logits r.drift)

/-- The statistic vanishes exactly when the estimated slope vanishes, since its certified
standard error is positive. The true slope being zero need not force a zero estimated slope.

Sources: Derived here from Akbari et al., “Test of selection on single variants”. -/
theorem z_eq_zero_iff (r : VariantTest d j floor) :
    r.z = 0 ↔ d.workingCoefficients j r.logits r.drift 1 = 0 := by
  simp [z, div_eq_zero_iff, (Real.sqrt_pos.mpr r.isFit.2.2.2.1).ne']

/-- The study's empirical significance rule on a certified fit: `|Z/1.51| > 5.45`. These are
reported rounded calibration constants, not a universal normal-tail threshold.

Sources: Akbari et al., “Test of selection on single variants”, Fig. 1a and Supplementary
Information §3, “Statistical criterion for genome-wide significance”. -/
def significant (r : VariantTest d j floor) : Prop := exceedsStudyCutoff r.z

/-- At the published precision the two-sided decision is equivalent to `|Z| > 8.2295`.

Sources: Derived here from Akbari et al., “Test of selection on single variants”, Fig. 1a. -/
theorem significant_iff (r : VariantTest d j floor) : r.significant ↔ 8.2295 < |r.z| := by
  rw [significant, exceedsStudyCutoff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1.51),
    lt_div_iff₀ (by norm_num)]
  norm_num

end VariantTest

/-- The individual-level variance share in Eq. (2): `s² Var(t)/(s² Var(t) + τ)`, using the
original date of each individual and `s, τ` from the corresponding singleton-cluster fit on the
same genotypes and variant. A clustered fit cannot supply these coefficients. The finite date
variance divides by the number of individuals; the underlying variance share is zero at `0/0`.

Sources: Akbari et al., Methods, “Proportion of variance explained by directional selection”,
Eq. (2) and the paragraph specifying the full unrelated sample without clustering. -/
noncomputable def Transect.individualTrendShare {N M C : ℕ} (d : Transect N M C) {j : Fin M}
    {floor : ℝ → ℝ≥0} (r : VariantTest d.unclustered j floor) : ℝ :=
  varianceShare (d.unclustered.workingCoefficients j r.logits r.drift 1)
    (sampleVar fun i => (d.individualDate i : ℝ)) r.drift

/-- Empirical GWAS enrichment among the markers in a pruned panel with `|Zᵢ| ≥ c`. In any set
`S`, `R(S)` is the mean of `yᵢ/sigmoid(a+b fᵢ)`, where `yᵢ` is the independent GWAS-hit indicator
and `fᵢ` the minor allele frequency. Return `R(tail)/R(panel)`, or `none` when the tail is empty
or the panel has zero baseline. Indexing by absolute score orders the same tails as two-sided
nominal significance. The fitted MAF regression coefficients are inputs.

Sources: Akbari et al., Supplementary Information §3, “Statistical criterion for genome-wide
significance”, definitions of `R(t)` and `E(t)`; main text Fig. 1a. -/
noncomputable def gwasTailEnrichment {ι : Type*} (panel : Finset ι) (z maf : ι → ℝ)
    (hit : ι → Bool) (a b cutoff : ℝ) : Option ℝ :=
  let rate (s : Finset ι) := (∑ i ∈ s, if hit i then (Real.sigmoid (a + b * maf i))⁻¹ else 0) /
    (s.card : ℝ)
  let tail := panel.filter fun i => cutoff ≤ |z i|
  if tail.Nonempty ∧ 0 < rate panel then some (rate tail / rate panel) else none

end Domains.Biology.PopulationGenetics.LogitLinearMixedModel
