/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.AssociationTests.PearsonLimit
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Individual-specific allele-frequency score test for Hardy–Weinberg equilibrium

RUTH allows both ancestry-dependent allele frequencies and uncertain genotypes. We first fix the
frequencies (in the test, fitted under the null) and differentiate in the inbreeding parameter.
When every marginal likelihood is positive, the negative derivative of the score is the
**observed** information, not its expectation.

The exact null moment identities concern **true, fixed** frequencies. With exact genotypes and
`0 < pᵢ < 1` for every individual, each contributes one unit of expected information, even when
the frequencies differ. At a common fitted frequency, Pearson's test uses expected information;
the observed-information statistic can differ on a finite sample. No limit law is asserted here.

Source: A. M. Kwong et al., “Robust, flexible, and scalable tests for Hardy–Weinberg equilibrium
across diverse ancestries”, Genetics 218 (2021), iyab044, Materials and methods,
https://doi.org/10.1093/genetics/iyab044.
-/

@[expose] public section

namespace StatisticalGenetics.IAFHWE

open MathlibExt.Biology.StatisticalGenetics.PearsonLimit MeasureTheory ProbabilityTheory

noncomputable section

/-- For a finite coordinate vector `x`, coefficients `β` and floor `ε`, return
`min (1 - ε) (max ε (∑ j, β j * x j))`. The statistical model takes `0 < ε ≤ 1/2`.
Sources: Kwong et al., Genetics 218 (2021), iyab044, “Accounting for population structure
with individual-specific allele frequencies”. -/
def clippedFrequency {k : ℕ} (ε : ℝ) (β x : Fin k → ℝ) : ℝ :=
  min (1 - ε) (max ε (∑ j, β j * x j))

/-- For `0 < ε ≤ 1/2`, any real coefficients and any finite ancestry vector give a frequency
strictly between zero and one.
Sources: Kwong et al., Genetics 218 (2021), iyab044, individual-specific frequency model;
derived from the clipping rule. -/
theorem clippedFrequency_mem_Ioo {k : ℕ} {ε : ℝ} (hε : 0 < ε) (hu : ε ≤ 1 / 2)
    (β x : Fin k → ℝ) : clippedFrequency ε β x ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold clippedFrequency
  exact ⟨lt_min (by linarith) (hε.trans_le (le_max_left ..)),
    (min_le_left ..).trans_lt (by linarith)⟩

/-- For reference, heterozygous and alternate likelihoods `L 0, L 1, L 2`, frequency `p`,
`q = 1 - p`, and inbreeding coefficient `θ`, the marginal likelihood is
`L₀(q² + θpq) + L₁(2pq(1 - θ)) + L₂(p² + θpq)`. The real polynomial is defined everywhere;
it is a mixture probability when its three genotype weights and conditional data laws are valid.
Sources: Kwong et al., Genetics 218 (2021), iyab044, individual-specific frequency model. -/
def likelihood (p : ℝ) (L : Fin 3 → ℝ) (θ : ℝ) : ℝ :=
  L 0 * (hweProb p 0 + θ * p * (1 - p)) + L 1 * (hweProb p 1 * (1 - θ)) +
    L 2 * (hweProb p 2 + θ * p * (1 - p))

/-- The individual's score at fixed frequency `p` and genotype likelihoods `L` is
`p(1-p)(L₀ - 2L₁ + L₂)` divided by their marginal likelihood at `θ`.
Division by zero returns zero in Lean; the log-likelihood interpretation requires positive mass.
Sources: Kwong et al., Genetics 218 (2021), iyab044, “RUTH score test”. -/
def individualScore (p : ℝ) (L : Fin 3 → ℝ) (θ : ℝ) : ℝ :=
  p * (1 - p) * (L 0 - 2 * L 1 + L 2) / likelihood p L θ

/-- For finitely many individuals with fixed frequencies `p` and genotype likelihoods `L`,
the log-likelihood at `θ` is the sum of the logs of their marginal likelihoods. Its statistical
interpretation requires independent individuals and positive marginal likelihoods.
Sources: Kwong et al., Genetics 218 (2021), iyab044, individual-specific frequency model. -/
def logLikelihood {ι : Type*} [Fintype ι] (p : ι → ℝ) (L : ι → Fin 3 → ℝ) (θ : ℝ) : ℝ :=
  ∑ i, Real.log (likelihood (p i) (L i) θ)

/-- The RUTH score at `θ` sums `individualScore (p i) (L i) θ` over finitely many individuals;
the frequencies are held fixed in taking the derivative.
Sources: Kwong et al., Genetics 218 (2021), iyab044, “RUTH score test”. -/
def score {ι : Type*} [Fintype ι] (p : ι → ℝ) (L : ι → Fin 3 → ℝ) (θ : ℝ) : ℝ :=
  ∑ i, individualScore (p i) (L i) θ

/-- For finitely many individuals with frequencies `p` and genotype likelihoods `L`, the
RUTH null score statistic is `(∑ᵢ uᵢ(0))² / ∑ᵢ uᵢ(0)²`, where `uᵢ` is `individualScore`.
In the ancestry model, supply `p i = clippedFrequency ε β (x i)` with `β` fitted under the null.
Interpreting the denominator as observed information requires every null marginal likelihood
`likelihood (p i) (L i) 0` to be positive. Zero information gives zero by Lean's division
convention, not a calibrated test.
Sources: Kwong et al., Genetics 218 (2021), iyab044, “RUTH score test”. -/
def scoreStatistic {ι : Type*} [Fintype ι] (p : ι → ℝ) (L : ι → Fin 3 → ℝ) : ℝ :=
  score p L 0 ^ 2 / ∑ i, individualScore (p i) (L i) 0 ^ 2

private theorem likelihood_hasDerivAt (p : ℝ) (L : Fin 3 → ℝ) (θ : ℝ) :
    HasDerivAt (likelihood p L) (p * (1 - p) * (L 0 - 2 * L 1 + L 2)) θ := by
  let a := p * (1 - p) * (L 0 - 2 * L 1 + L 2)
  have heq : likelihood p L = fun t => likelihood p L 0 + t * a := by
    funext t
    simp only [likelihood, hweProb_one, a]
    ring
  rw [heq]
  simpa [a] using ((hasDerivAt_id θ).mul_const a).const_add (likelihood p L 0)

/-- At fixed frequencies for a finite cohort, if every marginal likelihood is positive at `θ`,
the derivative in `θ` of the log-likelihood is the sum of the individual scores.
Sources: Kwong et al., Genetics 218 (2021), iyab044, “RUTH score test”. -/
theorem logLikelihood_hasDerivAt {ι : Type*} [Fintype ι] (p : ι → ℝ) (L : ι → Fin 3 → ℝ)
    {θ : ℝ} (h : ∀ i, 0 < likelihood (p i) (L i) θ) :
    HasDerivAt (logLikelihood p L) (score p L θ) θ :=
  HasDerivAt.fun_sum fun i _ => (likelihood_hasDerivAt (p i) (L i) θ).log (h i).ne'

/-- If the marginal likelihood at `θ` is nonzero, the individual score has derivative `-u(θ)²`
with the allele frequency and the three genotype likelihoods fixed.
Sources: Kwong et al., Genetics 218 (2021), iyab044, “RUTH score test”. -/
theorem individualScore_hasDerivAt (p : ℝ) (L : Fin 3 → ℝ) {θ : ℝ}
    (h : likelihood p L θ ≠ 0) :
    HasDerivAt (individualScore p L) (-(individualScore p L θ ^ 2)) θ := by
  let a := p * (1 - p) * (L 0 - 2 * L 1 + L 2)
  have hd := (hasDerivAt_const θ a).fun_div (likelihood_hasDerivAt p L θ) h
  change HasDerivAt (fun t => a / likelihood p L t) (-(a / likelihood p L θ) ^ 2) θ
  change HasDerivAt (fun t => a / likelihood p L t)
    ((0 * likelihood p L θ - a * a) / likelihood p L θ ^ 2) θ at hd
  simpa only [zero_mul, zero_sub, ← sq, neg_div, div_pow] using hd

/-- For a finite cohort with nonzero marginal likelihoods at `θ`, the negative derivative of
the total score is `∑ᵢ uᵢ(θ)²`. In particular, at zero this is the observed-information denominator.
Sources: Kwong et al., Genetics 218 (2021), iyab044, “RUTH score test”. -/
theorem neg_deriv_score {ι : Type*} [Fintype ι] (p : ι → ℝ) (L : ι → Fin 3 → ℝ) {θ : ℝ}
    (h : ∀ i, likelihood (p i) (L i) θ ≠ 0) :
    -deriv (score p L) θ = ∑ i, individualScore (p i) (L i) θ ^ 2 := by
  have hd : HasDerivAt (score p L) (∑ i, -(individualScore (p i) (L i) θ ^ 2)) θ :=
    HasDerivAt.fun_sum fun i _ => individualScore_hasDerivAt (p i) (L i) (h i)
  simp [hd.deriv]

/-- For a finite cohort with ancestry coordinates `x`, coefficients `β` held fixed, floor `ε`,
and positive null marginal likelihoods at the clipped frequencies `pᵢ`, the RUTH statistic equals
`ℓ′(0)² / (-U′(0))`. The coefficient vector may be supplied by a null fit; the differentiation
is in the inbreeding coefficient alone. If observed information vanishes both sides are zero
by totalized division. The equality does not require the floor to be strictly between zero and 1/2.
Sources: Kwong et al., Genetics 218 (2021), iyab044, individual-specific frequency model and
“RUTH score test”. -/
theorem scoreStatistic_clippedFrequency_eq_deriv {ι : Type*} [Fintype ι] {k : ℕ} (ε : ℝ)
    (β : Fin k → ℝ) (x : ι → Fin k → ℝ) (L : ι → Fin 3 → ℝ)
    (h : ∀ i, 0 < likelihood (clippedFrequency ε β (x i)) (L i) 0) :
    let p := fun i => clippedFrequency ε β (x i)
    scoreStatistic p L = deriv (logLikelihood p L) 0 ^ 2 / (-deriv (score p L) 0) := by
  dsimp only
  simp only [scoreStatistic, (logLikelihood_hasDerivAt _ L h).deriv,
    neg_deriv_score _ L (fun i => (h i).ne')]

/-- For a finite set of possible data `d`, let `L d g` be the conditional data likelihood given
`g`. If each genotype column sums to one and every null marginal `m d` is nonzero, then
`∑ d, m d * u d = 0`. For a frequency in `[0,1]` and nonnegative likelihoods this is the exact
null mean of the score on its support. The algebraic identity also holds for real weights.
Sources: Kwong et al., Genetics 218 (2021), iyab044, “RUTH score test”; identity derived here. -/
theorem sum_nullLikelihood_mul_score {D : Type*} [Fintype D] (p : ℝ) (L : D → Fin 3 → ℝ)
    (hL : ∀ g, ∑ d, L d g = 1) (hm : ∀ d, likelihood p (L d) 0 ≠ 0) :
    ∑ d, likelihood p (L d) 0 * individualScore p (L d) 0 = 0 := by
  unfold individualScore
  simp_rw [show ∀ d, likelihood p (L d) 0 *
      (p * (1 - p) * (L d 0 - 2 * L d 1 + L d 2) / likelihood p (L d) 0) =
      p * (1 - p) * (L d 0 - 2 * L d 1 + L d 2) from
    fun d => by field_simp [hm d]]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hL, hL, hL]
  ring

/-- With finitely many data values, normalized likelihood columns and nonzero null marginal
weights `m d`, the sum of squared deviations of the score from its weighted mean, weighted by
`m d`, equals `∑ d, [p(1-p)(L₀-2L₁+L₂)]² / m d`. For nonnegative likelihoods and `0 ≤ p ≤ 1`
this is the null variance, or expected information; it need not equal one with uncertain genotypes.
Sources: Kwong et al., Genetics 218 (2021), iyab044, “RUTH score test”; identity derived here. -/
theorem nullScore_variance {D : Type*} [Fintype D] (p : ℝ) (L : D → Fin 3 → ℝ)
    (hL : ∀ g, ∑ d, L d g = 1) (hm : ∀ d, likelihood p (L d) 0 ≠ 0) :
    ∑ d, likelihood p (L d) 0 * (individualScore p (L d) 0 -
      ∑ x, likelihood p (L x) 0 * individualScore p (L x) 0) ^ 2 =
      ∑ d, (p * (1 - p) * (L d 0 - 2 * L d 1 + L d 2)) ^ 2 / likelihood p (L d) 0 := by
  rw [sum_nullLikelihood_mul_score p L hL hm]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [sub_zero, individualScore, div_pow]
  field_simp [hm d]

private theorem product_moments {ι D : Type*} [Fintype ι] [Finite D] [MeasurableSpace D]
    [MeasurableSingletonClass D] (μ : ι → Measure D) [∀ i, IsProbabilityMeasure (μ i)]
    (u : ι → D → ℝ) (v : ι → ℝ) (hm : ∀ i, ∫ d, u i d ∂μ i = 0)
    (hv : ∀ i, ∫ d, (u i d) ^ 2 ∂μ i = v i) :
    (∫ ω, ∑ i, u i (ω i) ∂Measure.pi μ) = 0 ∧
      variance (fun ω => ∑ i, u i (ω i)) (Measure.pi μ) = ∑ i, v i := by
  classical
  constructor
  · rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
    simp only [integral_comp_eval Measurable.of_discrete.aestronglyMeasurable, hm,
      Finset.sum_const_zero]
  · have hfun : (fun ω : ι → D => ∑ i, u i (ω i)) = ∑ i, (fun ω : ι → D => u i (ω i)) := by
      funext ω
      simp only [Finset.sum_apply]
    rw [hfun, variance_sum_pi (μ := μ) (X := u) fun _ => MemLp.of_discrete]
    exact Finset.sum_congr rfl fun i _ =>
      (variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable (hm i)).trans (hv i)

/-- Suppose finitely many independent observations have a finite discrete data space. Each
of the three columns of each individual's likelihood table sums to one, and the individual's
null mixture weights `mᵢ(d)` are nonzero and equal the masses of their probability law `μᵢ`.
Then the total null score has mean zero and variance `∑ᵢ ∑d aᵢ(d)²/mᵢ(d)`, where
`aᵢ(d) = pᵢ(1-pᵢ)(Lᵢ(d,0)-2Lᵢ(d,1)+Lᵢ(d,2))`. Frequencies are fixed, not re-estimated from
these random data. For genotype probabilities the frequencies are in `[0,1]` and the conditional
likelihoods are nonnegative; the identity only needs the stated conditions on the weights.
Sources: Kwong et al., Genetics 218 (2021), iyab044, “RUTH score test”; derived here. -/
theorem nullScore_moments {ι D : Type*} [Fintype ι] [Fintype D] [MeasurableSpace D]
    [MeasurableSingletonClass D] (p : ι → ℝ) (L : ι → D → Fin 3 → ℝ) (μ : ι → Measure D)
    [∀ i, IsProbabilityMeasure (μ i)] (hL : ∀ i g, ∑ d, L i d g = 1)
    (hm : ∀ i d, likelihood (p i) (L i d) 0 ≠ 0)
    (hμ : ∀ i d, (μ i).real {d} = likelihood (p i) (L i d) 0) :
    (∫ ω, score p (fun i => L i (ω i)) 0 ∂Measure.pi μ) = 0 ∧
      variance (fun ω => score p (fun i => L i (ω i)) 0) (Measure.pi μ) =
        ∑ i, ∑ d, (p i * (1 - p i) * (L i d 0 - 2 * L i d 1 + L i d 2)) ^ 2 /
          likelihood (p i) (L i d) 0 := by
  apply product_moments μ (fun i d => individualScore (p i) (L i d) 0)
  · intro i
    rw [integral_fintype Integrable.of_finite]
    simpa only [hμ, smul_eq_mul] using sum_nullLikelihood_mul_score (p i) (L i) (hL i) (hm i)
  · intro i
    rw [integral_fintype Integrable.of_finite]
    simpa only [hμ, smul_eq_mul, sum_nullLikelihood_mul_score (p i) (L i) (hL i) (hm i), sub_zero]
      using nullScore_variance (p i) (L i) (hL i) (hm i)

/-- The likelihood vector for an error-free observed genotype `g ∈ {0,1,2}` is one at `g` and
zero at each other genotype.
Sources: Kwong et al., Genetics 218 (2021), iyab044, “Robust HWE testing with RUTH”;
the exact-call case of the conditional genotype likelihood. -/
def exactCall (g k : Fin 3) : ℝ := if k = g then 1 else 0

/-- For an exact call and `0 < p < 1`, the null score for genotypes `0,1,2` is respectively
`p/(1-p), -1, (1-p)/p`.
Sources: Kwong et al., Genetics 218 (2021), iyab044, “RUTH score test”; derived here. -/
theorem individualScore_exactCall {p : ℝ} (hp : 0 < p) (hq : p < 1) (g : Fin 3) :
    individualScore p (exactCall g) 0 = ![p / (1 - p), -1, (1 - p) / p] g := by
  have hq' : 1 - p ≠ 0 := (sub_pos.mpr hq).ne'
  fin_cases g <;> norm_num [individualScore, likelihood, exactCall, hweProb] <;>
    field_simp [hp.ne', hq']

private theorem exactCall_moments {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    (∑ g, hweProb p g * individualScore p (exactCall g) 0) = 0 ∧
      (∑ g, hweProb p g * individualScore p (exactCall g) 0 ^ 2) = 1 := by
  have hq' : 1 - p ≠ 0 := (sub_pos.mpr hq).ne'
  constructor <;> simp only [individualScore_exactCall hp hq, Fin.sum_univ_three, hweProb_zero,
    hweProb_one, hweProb_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] <;> field_simp [hp.ne', hq'] <;> ring

/-- For independent error-free genotypes of a finite cohort, with individual HWE laws `μ i`
assigning the three masses `((1-pᵢ)², 2pᵢ(1-pᵢ), pᵢ²)` at fixed `0 < pᵢ < 1`, the total null
score has mean zero and variance equal to the number of individuals (also for an empty cohort).
Sources: Kwong et al., Genetics 218 (2021), iyab044, “RUTH score test”; moments derived here. -/
theorem exactCall_score_moments {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) (μ : ι → Measure (Fin 3))
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i g, (μ i).real {g} = hweProb (p i) g) :
    (∫ ω, score p (fun i => exactCall (ω i)) 0 ∂Measure.pi μ) = 0 ∧
      variance (fun ω => score p (fun i => exactCall (ω i)) 0) (Measure.pi μ) = Fintype.card ι := by
  have h := product_moments μ (fun i g => individualScore (p i) (exactCall g) 0) (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  apply h
  · intro i
    rw [integral_fintype Integrable.of_finite]
    simpa only [hμ, smul_eq_mul] using (exactCall_moments (hp i).1 (hp i).2).1
  · intro i
    rw [integral_fintype Integrable.of_finite]
    simpa only [hμ, smul_eq_mul] using (exactCall_moments (hp i).1 (hp i).2).2

/-- For exact calls at a common `0 < p < 1`, group the individuals by genotype with counts `c`.
Writing `q=1-p`, the observed-information statistic is
`(c₀ p/q - c₁ + c₂ q/p)² / (c₀ (p/q)² + c₁ + c₂ (q/p)²)` (zero for an empty sample).
Sources: Kwong et al., Genetics 218 (2021), iyab044, “RUTH score test”; derived here. -/
theorem scoreStatistic_homogeneous {p : ℝ} (hp : 0 < p) (hq : p < 1) (c : Fin 3 → ℕ) :
    scoreStatistic (fun _ : (g : Fin 3) × Fin (c g) => p) (fun i => exactCall i.1) =
      (c 0 * (p / (1 - p)) - c 1 + c 2 * ((1 - p) / p)) ^ 2 /
        (c 0 * (p / (1 - p)) ^ 2 + c 1 + c 2 * ((1 - p) / p) ^ 2) := by
  simp [scoreStatistic, score, Fintype.sum_sigma, individualScore_exactCall hp hq,
    Fin.sum_univ_three, nsmul_eq_mul, sub_eq_add_neg]

/-- Let nonnegative genotype counts `c` sum to `N`, with both allele totals `2c₀+c₁` and
`c₁+2c₂` nonzero. At the fitted homogeneous allele frequency `p̂`, the exact-call score squared
and divided by **expected** information `N` equals the classical fitted Pearson HWE statistic.
This does not replace the observed denominator in `scoreStatistic`.
Sources: Kwong et al., Genetics 218 (2021), iyab044, “Unadjusted HWE tests” and “RUTH score test”;
the expected-information identity is derived here. -/
theorem homogeneous_expectedInformation_eq_pearson {N : ℕ} {c : Fin 3 → ℝ}
    (hc : ∀ g, 0 ≤ c g) (hN : ∑ g, c g = N) (h0 : 2 * c 0 + c 1 ≠ 0)
    (h2 : c 1 + 2 * c 2 ≠ 0) :
    let p := alleleFreqHat c
    (c 0 * (p / (1 - p)) - c 1 + c 2 * ((1 - p) / p)) ^ 2 / N = hweStat N c := by
  dsimp only
  rw [hweStat_eq_mul_inbreedingHat_sq hc hN, ← hN]
  simp only [alleleFreqHat, inbreedingHat, Fin.sum_univ_three]
  have ha := hc 0
  have hb := hc 1
  have hd := hc 2
  generalize c 0 = a at *
  generalize c 1 = b at *
  generalize c 2 = d at *
  have hS : a + b + d ≠ 0 := by
    by_contra hz
    apply h0
    linarith
  have hq : 1 - (b + 2 * d) / (2 * (a + b + d)) =
      (2 * a + b) / (2 * (a + b + d)) := by field_simp; ring
  rw [hq]
  simp only [div_div_div_cancel_right₀ (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hS)]
  generalize hA : 2 * a + b = A at h0 ⊢
  generalize hB : b + 2 * d = B at h2 ⊢
  have hu : a * (B / A) - b + d * (A / B) =
      (a + b + d) * ((4 * a * d - b ^ 2) / (A * B)) := by
    field_simp [h0, h2]
    rw [← hA, ← hB]
    ring
  rw [hu]
  exact (div_eq_iff hS).mpr (by ring)

end

end StatisticalGenetics.IAFHWE
