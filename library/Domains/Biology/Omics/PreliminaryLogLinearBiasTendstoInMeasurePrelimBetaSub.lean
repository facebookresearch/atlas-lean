/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.PreliminaryLogLinearBias
import MathlibExt.Probability.Moments.WeightedSumVariance
import MathlibExt.Probability.Statistics.SampleMeanSquaredDeviation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Basic.ENNReal.Real

/-!
# Consistency of the preliminary coefficient estimators

The number of samples $n$ grows while the taxa, the covariates and their coefficients stay fixed.
Proves `tendstoInMeasure_prelimBeta_sub`. Let `μ` be a probability measure and, for each sample size
`n`, let `X n` be a design matrix whose column `k₀` is all ones, with Gram matrix `(X n)ᵀ * X n`
invertible for all large `n` and every diagonal entry of its inverse tending to `0`. Fix a taxon `j`
whose errors `e n ω i j` are, for each `n`, independent across samples `i`, square-integrable and of
mean zero, with variance at most `C`. Then the preliminary estimator minus the centered coefficients
and the common shift tends to zero in probability.

Source: H. Lin and S. D. Peddada, “Multigroup analysis of compositions of microbiomes with
covariate adjustments and repeated measures”, *Nature Methods* 21 (2024), 83–91, Methods,
equations (8), (9) and (12). <https://doi.org/10.1038/s41592-023-02092-7>
-/

@[expose] public section

namespace WantedExt.Biology.Omics.PreliminaryLogLinearBiasWanted

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology BigOperators
open Domains.Biology.Omics.PreliminaryLogLinearBias MathlibExt.Probability.Statistics.LinearModel
open MathlibExt.Probability.FiniteProbability (sampleMean_eq_sum_div sum_sq_sub_sampleMean_le)

-- Helper: sum of squared OLS row equals Gram inverse diagonal, unconditionally.
private theorem sum_sq_olsMatrix_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (X : Matrix ι κ ℝ) (k : κ) :
    ∑ i, olsMatrix X k i ^ 2 = ((Xᵀ * X)⁻¹ k k) := by
  by_cases hX : IsUnit (Xᵀ * X)
  · have h := congrArg (fun M : Matrix κ κ ℝ => M k k) (olsMatrix_mul_transpose hX)
    simp only [Matrix.mul_apply, transpose_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have hdet : ¬ IsUnit (Xᵀ * X).det := by
      rwa [Matrix.isUnit_iff_isUnit_det] at hX
    have hinv : (Xᵀ * X)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hdet
    have hols : olsMatrix X = 0 := by
      rw [olsMatrix_eq, hinv, Matrix.zero_mul]
    simp only [hols, hinv, Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
private theorem prelimBeta_sub_eq {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype τ] (X : Matrix ι κ ℝ) (k₀ : κ) (hk₀ : ∀ i, X i k₀ = 1)
    (hX : IsUnit (Xᵀ * X)) (s : ι → ℝ) (c : τ → ℝ) (b : τ → κ → ℝ) (e : ι → τ → ℝ)
    (j : τ) :
    prelimBeta X (sampleCenter (logCount X s c b e)) j -
        (centeredCoef X k₀ b j + commonShift X (meanCenter s)) =
      olsMatrix X *ᵥ (fun i => sampleCenter e i j) := by
  have hy : ∀ i, sampleCenter (logCount X s c b e) i j =
      (X *ᵥ centeredCoef X k₀ b j) i + (meanCenter s i + sampleCenter e i j) := by
    intro i
    rw [sampleCenter_logCount X hk₀ s c b e i j]
    dsimp only [Matrix.mulVec]
    ring
  have hfun : (fun i => sampleCenter (logCount X s c b e) i j) =
      X *ᵥ centeredCoef X k₀ b j + (meanCenter s + fun i => sampleCenter e i j) := by
    funext i
    simp only [Pi.add_apply]
    rw [hy]
  rw [prelimBeta_eq_olsEstimator hX, hfun, olsEstimator_add hX, commonShift, mulVec_add]
  abel
-- Centered OLS error as a linear combination of the raw errors.
private theorem centered_ols_eq_sum {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (X : Matrix ι κ ℝ) (e : ι → τ → ℝ) (j : τ) (k : κ) :
    (olsMatrix X *ᵥ (fun i => sampleCenter e i j)) k =
      ∑ i, (olsMatrix X * centering ι) k i * e i j :=
  congrFun (mulVec_mulVec (fun i => e i j) (olsMatrix X) (centering ι)) k
-- Centering the rows of the OLS matrix does not increase their sums of squares.
private theorem sum_sq_olsMatrix_mul_centering_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℝ) (k : κ) :
    ∑ i, (olsMatrix X * centering ι) k i ^ 2 ≤ ((Xᵀ * X)⁻¹ k k) := by
  simp only [← sum_sq_olsMatrix_eq, mul_centering_apply, ← sampleMean_eq_sum_div]
  simpa only [sub_zero] using sum_sq_sub_sampleMean_le (olsMatrix X k) 0
-- Each coordinate of the centered OLS error is square-integrable.
private theorem memLp_centered_ols {κ τ : Type*} [Fintype κ] [DecidableEq κ]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : (n : ℕ) → Matrix (Fin n) κ ℝ) (e : (n : ℕ) → Ω → Fin n → τ → ℝ) (j : τ)
    (hL2 : ∀ n i, MemLp (fun ω => e n ω i j) 2 μ) (n : ℕ) (k : κ) :
    MemLp (fun ω => (olsMatrix (X n) *ᵥ (fun i => sampleCenter (e n ω) i j)) k) 2 μ := by
  simp only [centered_ols_eq_sum]
  exact memLp_finsetSum _ fun i _ => (hL2 n i).const_mul _
-- Each coordinate of the centered OLS error has mean zero.
private theorem integral_centered_ols {κ τ : Type*} [Fintype κ] [DecidableEq κ]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Matrix (Fin n) κ ℝ) (e : (n : ℕ) → Ω → Fin n → τ → ℝ) (j : τ)
    (hL2 : ∀ n i, MemLp (fun ω => e n ω i j) 2 μ)
    (hmean : ∀ n i, ∫ ω, e n ω i j ∂μ = 0) (n : ℕ) (k : κ) :
    ∫ ω, (olsMatrix (X n) *ᵥ (fun i => sampleCenter (e n ω) i j)) k ∂μ = 0 := by
  simp only [centered_ols_eq_sum]
  rw [integral_finsetSum _]
  · simp only [integral_const_mul, hmean, mul_zero, Finset.sum_const_zero]
  · intro i _
    exact ((hL2 n i).const_mul _).integrable (by norm_num)
-- Variance bound for each coordinate of the centered OLS error.
private theorem variance_centered_ols_le {κ τ : Type*} [Fintype κ] [DecidableEq κ]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Matrix (Fin n) κ ℝ) (e : (n : ℕ) → Ω → Fin n → τ → ℝ) (j : τ)
    (hindep : ∀ n, iIndepFun (fun i ω => e n ω i j) μ)
    (hL2 : ∀ n i, MemLp (fun ω => e n ω i j) 2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hvar : ∀ n i, variance (fun ω => e n ω i j) μ ≤ C) (n : ℕ) (k : κ) :
    variance (fun ω => (olsMatrix (X n) *ᵥ (fun i => sampleCenter (e n ω) i j)) k) μ ≤
      C * (((X n)ᵀ * X n)⁻¹ k k) := by
  simp only [centered_ols_eq_sum]
  rw [variance_sum_const_mul_of_pairwise_indepFun (hL2 n) fun _ _ h => (hindep n).indepFun h]
  calc ∑ i, (olsMatrix (X n) * centering (Fin n)) k i ^ 2 * variance (fun ω => e n ω i j) μ
      ≤ ∑ i, (olsMatrix (X n) * centering (Fin n)) k i ^ 2 * C :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hvar n i) (sq_nonneg _)
    _ = C * ∑ i, (olsMatrix (X n) * centering (Fin n)) k i ^ 2 := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ C * (((X n)ᵀ * X n)⁻¹ k k) :=
        mul_le_mul_of_nonneg_left (sum_sq_olsMatrix_mul_centering_le (X n) k) hC
/-- **Consistency of the preliminary coefficient estimators.** Let $\mu$ be a probability
measure. For each sample size $n$ let $X_n$ be an $n\times p$ design matrix whose column $k_0$ is
the intercept ($x_{n,ik_0}=1$), with $X_n^{\mathsf T}X_n$ invertible for all large $n$ and every
diagonal entry of $(X_n^{\mathsf T}X_n)^{-1}$ tending to $0$. Let the log observed counts be

$$o_{n,ij}=s_{n,i}+c_j+b_j^{\mathsf T}x_{n,i}+e_{n,ij},$$

with log sampling fractions $s_{n,i}$, fixed log efficiencies $c_j$ and fixed coefficients $b_j$.
Fix a taxon $j$ and suppose that for every $n$ the errors $e_{n,1j},\dots,e_{n,nj}$ are
independent and square-integrable, with $\mathbb E(e_{n,ij})=0$ and
$\operatorname{Var}(e_{n,ij})\le C$ for one constant $C$; errors of different taxa may be
dependent. Let $\beta_j^*$ be the preliminary estimator of taxon $j$ from the sample-centered log
counts, $\beta_{n,j}=b_j-(\bar x_n^{\mathsf T}b_j)e_{k_0}$ the centered coefficients, and
$\delta_n=(X_n^{\mathsf T}X_n)^{-1}X_n^{\mathsf T}(s_n-\bar s_n)$ the common shift. Then, as
$n\to\infty$ with the taxa fixed,

$$\beta_j^*-(\beta_{n,j}+\delta_n)\to0\quad\text{in probability}.$$

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (12); the source's
unstated regularity conditions are replaced by the explicit hypotheses of this statement. -/
public theorem tendstoInMeasure_prelimBeta_sub {κ τ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype τ] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Matrix (Fin n) κ ℝ) (k₀ : κ) (hk₀ : ∀ n i, X n i k₀ = 1)
    (hX : ∀ᶠ n in atTop, IsUnit ((X n)ᵀ * X n))
    (hgram : ∀ k, Tendsto (fun n => ((X n)ᵀ * X n)⁻¹ k k) atTop (𝓝 0))
    (s : (n : ℕ) → Fin n → ℝ) (c : τ → ℝ) (b : τ → κ → ℝ) (e : (n : ℕ) → Ω → Fin n → τ → ℝ)
    (j : τ) (hindep : ∀ n, iIndepFun (fun i ω => e n ω i j) μ)
    (hL2 : ∀ n i, MemLp (fun ω => e n ω i j) 2 μ) (hmean : ∀ n i, ∫ ω, e n ω i j ∂μ = 0)
    (C : ℝ) (hvar : ∀ n i, variance (fun ω => e n ω i j) μ ≤ C) :
    TendstoInMeasure μ
      (fun n ω => prelimBeta (X n) (sampleCenter (logCount (X n) (s n) c b (e n ω))) j -
        (centeredCoef (X n) k₀ b j + commonShift (X n) (meanCenter (s n))))
      atTop (fun _ => 0) := by
  by_cases hC : 0 ≤ C
  · -- Main case: nonnegative variance bound.
    have heq : ∀ᶠ n in atTop, ∀ ω,
        prelimBeta (X n) (sampleCenter (logCount (X n) (s n) c b (e n ω))) j -
            (centeredCoef (X n) k₀ b j + commonShift (X n) (meanCenter (s n))) =
          olsMatrix (X n) *ᵥ (fun i => sampleCenter (e n ω) i j) := by
      exact hX.mono fun n hn ω =>
        prelimBeta_sub_eq (X n) k₀ (hk₀ n) hn (s n) c b (e n ω) j
    have heq_ae : ∀ᶠ n in atTop,
        (fun ω => olsMatrix (X n) *ᵥ (fun i => sampleCenter (e n ω) i j)) =ᵐ[μ]
          (fun ω => prelimBeta (X n) (sampleCenter (logCount (X n) (s n) c b (e n ω))) j -
            (centeredCoef (X n) k₀ b j + commonShift (X n) (meanCenter (s n)))) := by
      exact heq.mono fun n hn => ae_of_all _ fun ω => (hn ω).symm
    refine TendstoInMeasure.congr' heq_ae (ae_of_all _ fun _ => rfl) ?_
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    simp only [sub_zero]
    -- Upper bound tends to zero.
    have htrace : Tendsto (fun n => ∑ k : κ, ((X n)ᵀ * X n)⁻¹ k k) atTop (𝓝 0) := by
      have h := tendsto_finsetSum Finset.univ (fun k _ => hgram k)
      simp only [Finset.sum_const_zero] at h
      exact h
    have hupper : Tendsto (fun n => (C * (∑ k : κ, ((X n)ᵀ * X n)⁻¹ k k)) / ε ^ 2) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun n => C * (∑ k : κ, ((X n)ᵀ * X n)⁻¹ k k)) atTop (𝓝 (C * 0)) :=
        htrace.const_mul C
      simp only [mul_zero] at h1
      simpa using h1.div_const (ε ^ 2)
    refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) hupper
    -- Union bound over coordinates.
    have hsub : {ω : Ω | ε ≤ ‖(olsMatrix (X n) *ᵥ (fun i => sampleCenter (e n ω) i j))‖} ⊆
        ⋃ k : κ, {ω : Ω | ε ≤ ‖(olsMatrix (X n) *ᵥ (fun i => sampleCenter (e n ω) i j)) k‖} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      by_contra hcon
      push Not at hcon
      have hlt : ‖(olsMatrix (X n) *ᵥ (fun i => sampleCenter (e n ω) i j))‖ < ε :=
        (pi_norm_lt_iff hε).mpr hcon
      linarith
    calc μ.real {ω : Ω | ε ≤ ‖(olsMatrix (X n) *ᵥ (fun i => sampleCenter (e n ω) i j))‖}
        ≤ μ.real (⋃ k : κ, {ω : Ω | ε ≤ ‖(olsMatrix (X n) *ᵥ
          (fun i => sampleCenter (e n ω) i j)) k‖}) := measureReal_mono hsub
      _ ≤ ∑ k : κ, μ.real {ω : Ω | ε ≤ ‖(olsMatrix (X n) *ᵥ
          (fun i => sampleCenter (e n ω) i j)) k‖} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ k : κ, variance (fun ω => (olsMatrix (X n) *ᵥ
          (fun i => sampleCenter (e n ω) i j)) k) μ / ε ^ 2 := by
        exact Finset.sum_le_sum fun k _ => by
          have hmem := memLp_centered_ols X e j hL2 n k
          have hmean0 := integral_centered_ols X e j hL2 hmean n k
          have hcheb := meas_ge_le_variance_div_sq hmem hε
          have hset : {ω : Ω | ε ≤ ‖(olsMatrix (X n) *ᵥ (fun i => sampleCenter (e n ω) i j)) k‖} =
              {ω : Ω | ε ≤ |(fun ω => (olsMatrix (X n) *ᵥ
                (fun i => sampleCenter (e n ω) i j)) k) ω -
                ∫ x, (fun ω => (olsMatrix (X n) *ᵥ
                  (fun i => sampleCenter (e n ω) i j)) k) x ∂μ|} := by
            congr 1
            ext ω
            simp only [hmean0, sub_zero, Real.norm_eq_abs]
          rw [hset]
          have hnonneg : 0 ≤ variance (fun ω => (olsMatrix (X n) *ᵥ
              (fun i => sampleCenter (e n ω) i j)) k) μ / ε ^ 2 := by
            apply div_nonneg (variance_nonneg _ _)
            exact sq_nonneg _
          exact ENNReal.toReal_le_of_le_ofReal hnonneg hcheb
      _ = (∑ k : κ, variance (fun ω => (olsMatrix (X n) *ᵥ
          (fun i => sampleCenter (e n ω) i j)) k) μ) / ε ^ 2 := by
        rw [Finset.sum_div]
      _ ≤ (C * (∑ k : κ, ((X n)ᵀ * X n)⁻¹ k k)) / ε ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg ε)
        calc (∑ k : κ, variance (fun ω => (olsMatrix (X n) *ᵥ
            (fun i => sampleCenter (e n ω) i j)) k) μ)
            ≤ ∑ k : κ, C * (((X n)ᵀ * X n)⁻¹ k k) :=
              Finset.sum_le_sum fun k _ => variance_centered_ols_le X e j hindep hL2 C hC hvar n k
          _ = C * (∑ k : κ, ((X n)ᵀ * X n)⁻¹ k k) := by rw [Finset.mul_sum]
  · -- Contradictory case: negative variance bound.
    push Not at hC
    have h1 := hvar 1 0
    have h2 := variance_nonneg (fun ω => e 1 ω 0 j) μ
    have hfalse : False := by linarith
    exact False.elim hfalse

end WantedExt.Biology.Omics.PreliminaryLogLinearBiasWanted
