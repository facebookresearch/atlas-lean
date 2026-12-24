/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.GenomicSEM
public import Domains.Biology.StatisticalGenetics.StratifiedLDScore

/-!
# Stratified genomic SEM enrichment

Stratified genomic structural equation modelling keeps the loadings of a genome-wide factor
model and refits its factor and residual genetic variances within an annotation of the SNPs.
`varianceEnrichment` is the ratio of an annotation's variance share to its SNP share, and
`stratifiedGenomicSEMEnrichment` gives the factor and residual enrichments. Its inputs are
`M > 0` SNPs, an annotation `cat` with `M_A > 0` of them, genome-wide and annotation LD-score
inputs, a loading pattern with loadings `Λ` that vanish outside it, a factor-covariance map
`Φ` whose diagonal is the variance vector, genome-wide variances `φ, θ` that together with `Λ`
minimize the generalized weighted least-squares discrepancy, and annotation variances
`φ_A, θ_A` that minimize it with `Λ` held fixed. The enrichments are the componentwise ratios
`varianceEnrichment M M_A (φ_A f) (φ f)` and `varianceEnrichment M M_A (θ_A t) (θ t)`. For a
positive genome-wide variance, an enrichment equals one exactly when the annotation's variance
share equals its SNP share `M_A / M`, and exceeds one exactly when that variance share is
larger; `varianceEnrichment_eq_one_iff` and `one_lt_varianceEnrichment_iff` state these two
comparisons for all real `v_A` and `v` when `M > 0` and `M_A > 0`.
-/

@[expose] public section

namespace WantedExt.Biology.StratifiedGenomicSEMWanted

open Matrix WantedExt.Biology.GenomicSEMWanted
open MathlibExt.Probability.Statistics.Measurement
open MathlibExt.Biology.StatisticalGenetics.StratifiedLDScore

/-- Factor and residual genetic variances, in that order. -/
abbrev Variances (k q : ℕ) := (Fin q → ℝ) × (Fin k → ℝ)

/-- Annotation variance share divided by SNP share; real division is total. -/
noncomputable def varianceEnrichment (M M_A : ℕ) (v_A v : ℝ) : ℝ :=
  (v_A / v) / ((M_A : ℝ) / M)

end WantedExt.Biology.StratifiedGenomicSEMWanted

end

public section

namespace WantedExt.Biology.StratifiedGenomicSEMWanted

open Matrix WantedExt.Biology.GenomicSEMWanted
open MathlibExt.Probability.Statistics.Measurement
open MathlibExt.Biology.StatisticalGenetics.StratifiedLDScore

/-- **Variance enrichment equal to one.** For `M > 0` SNPs of which `M_A > 0` lie in an
annotation, and real numbers `v_A` and `v`, the variance enrichment
`varianceEnrichment M M_A v_A v` equals `1` exactly when the variance share `v_A / v` equals the
SNP share `M_A / M`.

Source: derived here. -/
theorem varianceEnrichment_eq_one_iff {M M_A : ℕ} (hM : 0 < M) (hM_A : 0 < M_A) (v_A v : ℝ) :
    varianceEnrichment M M_A v_A v = 1 ↔ v_A / v = (M_A : ℝ) / M :=
  div_eq_one_iff_eq (div_pos (Nat.cast_pos.mpr hM_A) (Nat.cast_pos.mpr hM)).ne'

/-- **Variance enrichment above one.** For `M > 0` SNPs of which `M_A > 0` lie in an
annotation, and real numbers `v_A` and `v`, the variance enrichment
`varianceEnrichment M M_A v_A v` exceeds `1` exactly when the variance share `v_A / v` exceeds
the SNP share `M_A / M`.

Source: derived here. -/
theorem one_lt_varianceEnrichment_iff {M M_A : ℕ} (hM : 0 < M) (hM_A : 0 < M_A) (v_A v : ℝ) :
    1 < varianceEnrichment M M_A v_A v ↔ (M_A : ℝ) / M < v_A / v :=
  one_lt_div (div_pos (Nat.cast_pos.mpr hM_A) (Nat.cast_pos.mpr hM))

-- Derived from varianceEnrichment_eq_one_iff and one_lt_varianceEnrichment_iff.
set_option linter.unusedVariables false in
/-- **Stratified enrichment of genetic factor variance.** The genome-wide LD-score input
`D` and annotation input `D_A` are on common trait scales. `LDSCInput` restricts this statement
to regular inverse-weighted fits with positive definite sampling covariance of `vech S`.
The SNP collection and the annotation selected by `cat j = true` are nonempty; binary
membership does not require different functional annotations to be disjoint.

`pattern` specifies the permitted trait-factor loadings. `hPattern` requires the supplied
genome-wide loadings `Λ` to vanish outside it, and `hGenomeFit` minimizes over loadings
satisfying these zero restrictions and over all factor and residual variance vectors.
`hAnnotationFit` supplies an annotation refit with this same `Λ`, varying only factor and
residual variances, again over all real variance vectors. Both fits use `factorModelCov`
and the generalized weighted least-squares `discrepancy`.
The fixed function `Φ` prescribes all factor covariances from the variance vector, with
`hDiagonal` identifying its diagonal. It leaves no additional free covariance parameters;
the page does not prescribe whether off-diagonal covariances or correlations are fixed.
No independent-factor assumption or general existence of minimizers is asserted.

All supplied variances are already expressed in the same factor and residual units in the
two fits; the page supplies no separate scaling formula. The requested factor and residual
enrichments are the variance-share/SNP-share ratios. For a positive genome-wide component
variance, enrichment equals one exactly when the shares agree, and exceeds one exactly
when the annotation variance share exceeds its SNP share. These are algebraic comparisons,
not a significance test. Zero genome-wide variance uses total division without that
interpretation.

The source states the enrichment as this ratio of ratios of the factor and residual
variance estimates, with null value 1, after fixing the loadings at their genome-wide
estimates and freely re-estimating the variances within each annotation. This statement
adds the loading pattern, the generalized weighted least-squares `discrepancy`, the
function `Φ`, the conditions on `D` and `D_A`, and the convention `x / 0 = 0`.

Source: A. D. Grotzinger, J. Werme, W. J. Peyrot et al., "Mapping the genetic landscape across
14 psychiatric disorders", Nature (2025), Methods, "Stratified genomic SEM",
https://doi.org/10.1038/s41586-025-09820-3. -/
@[nolint unusedArguments]
noncomputable def stratifiedGenomicSEMEnrichment
    (k q M : ℕ) (hM : 0 < M)
    (cat : Fin M → Bool) (hAnnotation : 0 < catSize cat true)
    (D D_A : LDSCInput k) (pattern : Finset (Fin k × Fin q))
    (Λ : Matrix (Fin k) (Fin q) ℝ)
    (hPattern : ∀ t f, (t, f) ∉ pattern → Λ t f = 0)
    (Φ : (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (hDiagonal : ∀ v f, Φ v f f = v f)
    (φ φ_A : Fin q → ℝ) (θ θ_A : Fin k → ℝ)
    (hGenomeFit : IsMinOn
      (fun p : Matrix (Fin k) (Fin q) ℝ × Variances k q =>
        discrepancy D (factorModelCov p.1 (Φ p.2.1) (diagonal p.2.2)))
      {p | ∀ t f, (t, f) ∉ pattern → p.1 t f = 0} (Λ, (φ, θ)))
    (hAnnotationFit : IsMinOn
      (fun v : Variances k q =>
        discrepancy D_A (factorModelCov Λ (Φ v.1) (diagonal v.2)))
      Set.univ (φ_A, θ_A)) :
    {E : (Fin q → ℝ) × (Fin k → ℝ) //
      (∀ f, E.1 f = varianceEnrichment M (catSize cat true) (φ_A f) (φ f)) ∧
      (∀ t, E.2 t = varianceEnrichment M (catSize cat true) (θ_A t) (θ t)) ∧
      (∀ f, 0 < φ f →
        (E.1 f = 1 ↔ φ_A f / φ f = (catSize cat true : ℝ) / M) ∧
        (1 < E.1 f ↔ (catSize cat true : ℝ) / M < φ_A f / φ f)) ∧
      (∀ t, 0 < θ t →
        (E.2 t = 1 ↔ θ_A t / θ t = (catSize cat true : ℝ) / M) ∧
        (1 < E.2 t ↔ (catSize cat true : ℝ) / M < θ_A t / θ t))} :=
  ⟨(fun f => varianceEnrichment M (catSize cat true) (φ_A f) (φ f),
      fun t => varianceEnrichment M (catSize cat true) (θ_A t) (θ t)),
    fun _ => rfl, fun _ => rfl,
    fun _ _ => ⟨varianceEnrichment_eq_one_iff hM hAnnotation _ _,
      one_lt_varianceEnrichment_iff hM hAnnotation _ _⟩,
    fun _ _ => ⟨varianceEnrichment_eq_one_iff hM hAnnotation _ _,
      one_lt_varianceEnrichment_iff hM hAnnotation _ _⟩⟩

end WantedExt.Biology.StratifiedGenomicSEMWanted
