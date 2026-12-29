/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.LinearModel.OLSConsistency
public import MathlibExt.Probability.Statistics.LinearModel.HeteroskedasticityRobust
public import MathlibExt.Probability.Statistics.MultivariateCLT
public import MathlibExt.Probability.Statistics.Slutsky
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import MathlibExt.Probability.Distributions.GaussianConditioning
import MathlibExt.Probability.Statistics.MultivariateCLTCovarianceMatrix

/-!
# Asymptotic normality of OLS with i.i.d. rows (Atlas ST05.T02)

Stacked on ST05.T01 (`OLSConsistency`): same random-design model, i.i.d.
rows `(xᵢ, uᵢ)`, observed responses `yᵢ = xᵢ ⬝ᵥ β + uᵢ`, moment exogeneity
`𝔼[x₀ u₀] = 0`, nonsingular population Gram `Q = 𝔼[x₀ x₀ᵀ]`, plus
square-integrability of the score `x₀ u₀`. Then
`√n (β̂ₙ - β) →ᵈ N(0, Q⁻¹ Ω Q⁻¹)` with `Ω = 𝔼[(x₀ u₀)(x₀ u₀)ᵀ]`
the sandwich (meat) matrix `popScoreCov`.

Proof route (the CLT and Slutsky are not reproved): the covariance-matrix CLT
`CDIS.tendstoInDistribution_multivariate_clt` gives
`√n • (n⁻¹ ∑ xᵢ uᵢ) →ᵈ N(0, Ω)`; ST05.T01 (`tendsto_sampleGram_ae`) gives
`Q̂ₙ → Q` a.s., hence `Q̂ₙ⁻¹ → Q⁻¹` in probability, entrywise in `k → k → ℝ`;
Slutsky (`TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const`
with `g (v, A) = A *ᵥ v`) sends `Q̂ₙ⁻¹ *ᵥ (√n • n⁻¹ ∑ xᵢ uᵢ)` to the image of `N(0, Ω)`
under `Q⁻¹`, which is `N(0, Q⁻¹ Ω Q⁻¹)` by
`MetaMathlibExt.map_toEuclideanLin_multivariateGaussian` (`Q` is symmetric). By
`olsSeqEstimator_eq` the discrepancy `√n (β̂ₙ - β) - Q̂ₙ⁻¹ *ᵥ (√n • n⁻¹ ∑ xᵢ uᵢ)` is `0`
whenever `Q̂ₙ` is a unit, and `P(Q̂ₙ not a unit) → 0`, so it tends to `0` in probability;
`tendstoInDistribution_of_tendstoInMeasure_sub` closes the argument.

`popScoreCov` abbreviates the population HC0 meat `hc0PopMeat` of `HeteroskedasticityRobust`
(`popScoreCov_eq_hc0PopMeat` is `rfl`), and `popScoreCov_sandwich_eq_hc0PopSandwich` identifies
the limit covariance with `hc0PopSandwich`, whose robust Wald theorem `tendsto_coverage_hc0Wald`
assumes asymptotic normality of a linear contrast (`hAN`); deriving that contrast form from this
theorem is not done here.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Finset

open scoped Function Topology

namespace MathlibExt.Probability.Statistics.LinearModel

/-- For a measure `μ`, the population score second-moment matrix `Ω a b = ∫ u₀² x₀ a x₀ b ∂μ`,
the meat of the sandwich covariance `Q⁻¹ Ω Q⁻¹`. When `μ` is a probability measure, the score
`x₀ u₀` is square-integrable and `𝔼[x₀ u₀] = 0`, it is the covariance matrix of the score.
The frozen ST05.T02 statement keeps this name; it is an
abbreviation for the population HC0 meat `hc0PopMeat`, `𝔼[u₀² x₀ x₀ᵀ]`, the same matrix written
with `u₀²` (`popScoreCov_apply` gives the score form of the entries). -/
noncomputable abbrev popScoreCov {k : Type*} [Fintype k] {Ω : Type*} [MeasurableSpace Ω]
    (X0 : Ω → (k → ℝ)) (U0 : Ω → ℝ) (μ : Measure Ω) : Matrix k k ℝ :=
  hc0PopMeat X0 U0 μ

/-- The entries of `popScoreCov` in score form: `Ω a b = 𝔼[(x₀ u₀) a * (x₀ u₀) b]`. -/
theorem popScoreCov_apply {k : Type*} [Fintype k] {Ω : Type*} [MeasurableSpace Ω]
    (X0 : Ω → (k → ℝ)) (U0 : Ω → ℝ) (μ : Measure Ω) (a b : k) :
    popScoreCov X0 U0 μ a b = ∫ ω, ((U0 ω) • X0 ω) a * ((U0 ω) • X0 ω) b ∂μ := by
  simp only [popScoreCov, hc0PopMeat, Matrix.of_apply]
  congr 1
  funext ω
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Proof steps -/

private lemma popScoreCov_posSemidef_and_clt {k : Type*} [Fintype k] [DecidableEq k]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun (i : ℕ) (ω : Ω) => (X i ω, U i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, U i ω)) (fun ω => (X 0 ω, U 0 ω)) μ μ)
    (hintScore : Integrable (fun ω => U 0 ω • X 0 ω) μ)
    (hmeanScore : ∫ ω, U 0 ω • X 0 ω ∂μ = 0)
    (hscore2 : MemLp (fun ω => U 0 ω • X 0 ω) 2 μ) :
    (popScoreCov (X 0) (U 0) μ).PosSemidef ∧
      TendstoInDistribution
        (fun (n : ℕ) ω => √(n : ℝ) •
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, WithLp.toLp 2 (U i ω • X i ω)))
        atTop (id : EuclideanSpace ℝ k → EuclideanSpace ℝ k) (fun _ => μ)
        (multivariateGaussian 0 (popScoreCov (X 0) (U 0) μ)) := by
  let S : ℕ → Ω → EuclideanSpace ℝ k := fun i ω => WithLp.toLp 2 (U i ω • X i ω)
  let L := (EuclideanSpace.equiv k ℝ).symm.toContinuousLinearMap
  have hS : MemLp (S 0) 2 μ := L.comp_memLp' hscore2
  have hmean : ∫ ω, S 0 ω ∂μ = 0 := by
    change (∫ ω, L (U 0 ω • X 0 ω) ∂μ) = 0
    rw [L.integral_comp_comm hintScore, hmeanScore, map_zero]
  -- The score has mean zero, so its second-moment matrix is its covariance matrix.
  have hcov : popScoreCov (X 0) (U 0) μ = CDIS.covMatrix (fun i ω => S 0 ω i) μ := by
    have hzero (i : k) : ∫ ω, S 0 ω i ∂μ = 0 := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hS.integrable one_le_two)
      rw [hmean, map_zero] at h
      exact h
    ext i j
    rw [popScoreCov_apply]
    simp only [CDIS.covMatrix, Matrix.of_apply, covariance, hzero, sub_zero]
    rfl
  rw [hcov]
  refine ⟨CDIS.covMatrix_posSemidef (CDIS.memLp_two_coord_comp hS), ?_⟩
  have hg : Measurable (fun p : (k → ℝ) × ℝ => WithLp.toLp 2 (p.2 • p.1)) := by fun_prop
  have hindep' : iIndepFun S μ :=
    hindep.comp (fun _ p => WithLp.toLp 2 (p.2 • p.1)) (fun _ => hg)
  have hident' : ∀ i, IdentDistrib (S i) (S 0) μ μ := fun i => (hident i).comp hg
  have hclt := CDIS.tendstoInDistribution_multivariate_clt (X := S) hS hindep' hident' HasLaw.id
  simpa only [hmean, smul_zero, sub_zero, smul_smul, ← div_eq_mul_inv, Real.sqrt_div_self]
    using hclt

/-- For identically distributed rows, the sample Gram matrix `n⁻¹ ∑ᵢ<n xᵢ xᵢᵀ` is
a.e.-measurable. -/
private lemma aemeasurable_sampleGram {k : Type*} [Fintype k] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ}
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, U i ω)) (fun ω => (X 0 ω, U 0 ω)) μ μ)
    (n : ℕ) :
    AEMeasurable (fun ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      Matrix.vecMulVec (X i ω) (X i ω)) μ := by
  have hX : ∀ i, AEMeasurable (X i) μ := fun i =>
    measurable_fst.comp_aemeasurable (hident i).aemeasurable_fst
  have hCoord : ∀ i a, AEMeasurable (fun ω => X i ω a) μ :=
    fun i a => (measurable_pi_apply a).comp_aemeasurable (hX i)
  have hProd : ∀ i a b,
      AEMeasurable (fun ω => X i ω a * X i ω b) μ :=
    fun i a b => (hCoord i a).mul (hCoord i b)
  have hSum : ∀ a b, AEMeasurable
      (fun ω => ∑ i ∈ Finset.range n, X i ω a * X i ω b) μ :=
    fun a b => Finset.aemeasurable_fun_sum (Finset.range n)
      fun i _ => hProd i a b
  have hEqGram : ∀ ω a b,
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω)) a b =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω a * X i ω b :=
    fun ω a b => by
      simp only [Matrix.smul_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
  have hEntry : ∀ a b, AEMeasurable
      (fun ω => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω)) a b) μ := fun a b => by
    have hEqFun :
        (fun ω => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          Matrix.vecMulVec (X i ω) (X i ω)) a b) =
        (fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          X i ω a * X i ω b) :=
      funext fun ω => hEqGram ω a b
    rw [hEqFun]
    exact aemeasurable_const.mul (hSum a b)
  exact aemeasurable_pi_iff.mpr fun a =>
    aemeasurable_pi_iff.mpr fun b => hEntry a b

private lemma aemeasurable_sampleGram_inv {k : Type*} [Fintype k] [DecidableEq k] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ}
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, U i ω)) (fun ω => (X 0 ω, U 0 ω)) μ μ)
    (n : ℕ) :
    AEMeasurable (fun ω => fun a b =>
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω))⁻¹ a b) μ := by
  have hGram := aemeasurable_sampleGram hident n
  have hDetMeas : Measurable (fun A : Matrix k k ℝ => A.det) := by
    fun_prop
  have hDet : AEMeasurable
      (fun ω => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω)).det) μ :=
    hDetMeas.comp_aemeasurable hGram
  have hDetInv : AEMeasurable
      (fun ω => (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω)).det)⁻¹) μ :=
    hDet.inv
  have hAdjMeas : Measurable (fun A : Matrix k k ℝ => A.adjugate) := by
    fun_prop
  have hAdj : AEMeasurable
      (fun ω => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω)).adjugate) μ :=
    hAdjMeas.comp_aemeasurable hGram
  have hAdjEntry : ∀ a b, AEMeasurable
      (fun ω => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω)).adjugate a b) μ :=
    fun a b => (measurable_pi_apply b).comp_aemeasurable
      ((measurable_pi_apply a).comp_aemeasurable hAdj)
  have hEqInv : ∀ ω a b,
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ a b =
        (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          Matrix.vecMulVec (X i ω) (X i ω)).det)⁻¹ *
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          Matrix.vecMulVec (X i ω) (X i ω)).adjugate a b :=
    fun ω a b => by
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,
        smul_eq_mul]
  have hInvEntry : ∀ a b, AEMeasurable
      (fun ω => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ a b) μ :=
    fun a b => by
      have hEqFun :
          (fun ω => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
            Matrix.vecMulVec (X i ω) (X i ω))⁻¹ a b) =
          (fun ω => (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
            Matrix.vecMulVec (X i ω) (X i ω)).det)⁻¹ *
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
            Matrix.vecMulVec (X i ω) (X i ω)).adjugate a b) :=
        funext fun ω => hEqInv ω a b
      rw [hEqFun]
      exact hDetInv.mul (hAdjEntry a b)
  exact aemeasurable_pi_iff.mpr fun a =>
    aemeasurable_pi_iff.mpr fun b => hInvEntry a b

/-- If the rows `(X i, U i)` are mutually independent and identically distributed, then the
regressors `X i` are pairwise independent and each `X i` has the same distribution as `X 0`. -/
private lemma pairwise_indep_identDistrib_regressors {k : Type*} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun (i : ℕ) (ω : Ω) => (X i ω, U i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, U i ω)) (fun ω => (X 0 ω, U 0 ω)) μ μ) :
    Pairwise ((· ⟂ᵢ[μ] ·) on X) ∧ ∀ i, IdentDistrib (X i) (X 0) μ μ :=
  ⟨fun _ _ hij => (hindep.comp (fun _ => Prod.fst) (fun _ => measurable_fst)).indepFun hij,
    fun i => (hident i).comp measurable_fst⟩

private lemma tendstoInMeasure_sampleGram_inv {k : Type*} [Fintype k] [DecidableEq k]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun (i : ℕ) (ω : Ω) => (X i ω, U i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, U i ω)) (fun ω => (X 0 ω, U 0 ω)) μ μ)
    (hintGram : ∀ a b, Integrable (fun ω => X 0 ω a * X 0 ω b) μ)
    (hQ : IsUnit (popGram (X 0) μ)) :
    TendstoInMeasure μ (fun (n : ℕ) ω => fun a b =>
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω))⁻¹ a b)
      atTop (fun _ => fun a b => (popGram (X 0) μ)⁻¹ a b) := by
  obtain ⟨hPair, hidentX⟩ := pairwise_indep_identDistrib_regressors hindep hident
  have hAeInv : ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹)
      atTop (𝓝 (popGram (X 0) μ)⁻¹) := by
    simpa only [olsSampleGram] using tendsto_olsSampleGram_inv_ae hPair hidentX hintGram hQ
  have hMeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω => fun a b => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ a b) μ :=
    fun n => (aemeasurable_sampleGram_inv hident n).aestronglyMeasurable
  have hAeInvFun : ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => fun a b => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ a b)
      atTop (𝓝 (fun a b => (popGram (X 0) μ)⁻¹ a b)) := by
    filter_upwards [hAeInv] with ω hω
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hω a) b
  exact tendstoInMeasure_of_tendsto_ae hMeas hAeInvFun

private lemma tendsto_measure_not_isUnit_sampleGram {k : Type*} [Fintype k] [DecidableEq k]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun (i : ℕ) (ω : Ω) => (X i ω, U i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, U i ω)) (fun ω => (X 0 ω, U 0 ω)) μ μ)
    (hintGram : ∀ a b, Integrable (fun ω => X 0 ω a * X 0 ω b) μ)
    (hQ : IsUnit (popGram (X 0) μ)) :
    Tendsto (fun n : ℕ => μ {ω | ¬IsUnit
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω))}) atTop (𝓝 0) := by
  obtain ⟨hPair, hidentX⟩ := pairwise_indep_identDistrib_regressors hindep hident
  have hAe := tendsto_sampleGram_ae hPair hidentX hintGram
  have hDetNe : (popGram (X 0) μ).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hQ)
  have hDet : Continuous fun A : Matrix k k ℝ => A.det := continuous_id.matrix_det
  have hAeDet : ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω)).det)
      atTop (𝓝 (popGram (X 0) μ).det) :=
    hAe.mono fun ω hω => (hDet.tendsto _).comp hω
  have hMeasDet : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω)).det) μ := fun n => by
    have hDetMeas : Measurable (fun A : Matrix k k ℝ => A.det) := by fun_prop
    exact (hDetMeas.comp_aemeasurable (aemeasurable_sampleGram hident n)).aestronglyMeasurable
  have hInMeasDet : TendstoInMeasure μ
      (fun (n : ℕ) ω => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω)).det)
      atTop (fun _ => (popGram (X 0) μ).det) :=
    tendstoInMeasure_of_tendsto_ae hMeasDet hAeDet
  have hEpsNe : edist (0 : ℝ) (popGram (X 0) μ).det ≠ 0 := by
    intro hZero
    rw [edist_eq_zero] at hZero
    exact hDetNe hZero.symm
  have hEpsPos : 0 < edist (0 : ℝ) (popGram (X 0) μ).det :=
    lt_of_le_of_ne zero_le (Ne.symm hEpsNe)
  have hTop : Tendsto
      (fun n : ℕ => μ {ω | edist (0 : ℝ) (popGram (X 0) μ).det ≤
        edist (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          Matrix.vecMulVec (X i ω) (X i ω)).det)
          (popGram (X 0) μ).det}) atTop (𝓝 0) :=
    hInMeasDet _ hEpsPos
  have hSubUnit : ∀ n : ℕ,
      {ω | ¬IsUnit ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))} ⊆
      {ω | (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω)).det) = 0} := by
    intro n ω h
    simp only [Set.mem_ofPred_eq] at h ⊢
    by_contra hNe
    exact h ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hNe))
  have hSubDet : ∀ n : ℕ,
      {ω | (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω)).det) = 0} ⊆
      {ω | edist (0 : ℝ) (popGram (X 0) μ).det ≤
        edist (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          Matrix.vecMulVec (X i ω) (X i ω)).det)
          (popGram (X 0) μ).det} := by
    intro n ω h
    simp only [Set.mem_ofPred_eq] at h ⊢
    rw [h]
  have hLe : ∀ n : ℕ, μ {ω | ¬IsUnit ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      Matrix.vecMulVec (X i ω) (X i ω))} ≤
      μ {ω | edist (0 : ℝ) (popGram (X 0) μ).det ≤
        edist (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          Matrix.vecMulVec (X i ω) (X i ω)).det)
          (popGram (X 0) μ).det} :=
    fun n => le_trans (measure_mono (hSubUnit n)) (measure_mono (hSubDet n))
  have hZero : Tendsto (fun _ : ℕ => (0 : ENNReal)) atTop (𝓝 0) := tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hZero hTop (fun n => zero_le)
    hLe

private lemma sqrt_smul_olsSeqEstimator_sub {k : Type*} [Fintype k] [DecidableEq k] {Ω : Type*}
    {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ} (β : k → ℝ) (n : ℕ) (ω : Ω)
    (h : IsUnit ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω))) :
    √(n : ℝ) • (olsSeqEstimator X (fun i ω => X i ω ⬝ᵥ β + U i ω) n ω - β) =
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *ᵥ
        (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, U i ω • X i ω)) := by
  rw [olsSeqEstimator_eq]
  have hVec : ∀ x : k → ℝ,
      (Matrix.vecMulVec x x) *ᵥ β = (x ⬝ᵥ β) • x := fun x => by
    ext a
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Matrix.vecMulVec_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hSumVec : (∑ i ∈ Finset.range n, (X i ω ⬝ᵥ β) • X i ω) =
      (∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω)) *ᵥ β := by
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (hVec _).symm
  have hSmulVec : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        (X i ω ⬝ᵥ β) • X i ω) =
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω)) *ᵥ β := by
    rw [hSumVec, Matrix.smul_mulVec]
  have hSplit : (∑ i ∈ Finset.range n, (X i ω ⬝ᵥ β + U i ω) • X i ω) =
      (∑ i ∈ Finset.range n, (X i ω ⬝ᵥ β) • X i ω) +
        (∑ i ∈ Finset.range n, U i ω • X i ω) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact add_smul _ _ _
  have hDet : IsUnit (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      Matrix.vecMulVec (X i ω) (X i ω))).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp h
  have hMul : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω)) = 1 :=
    Matrix.nonsing_inv_mul _ hDet
  have hInvMul : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *ᵥ
      (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω)) *ᵥ β) = β := by
    calc ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
            Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *ᵥ
            (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
              Matrix.vecMulVec (X i ω) (X i ω)) *ᵥ β)
          = (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
              Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *
            ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
              Matrix.vecMulVec (X i ω) (X i ω))) *ᵥ β :=
            Matrix.mulVec_mulVec _ _ _
        _ = (1 : Matrix k k ℝ) *ᵥ β := by rw [hMul]
        _ = β := Matrix.one_mulVec _
  have hOlsEq : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *ᵥ
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        (X i ω ⬝ᵥ β + U i ω) • X i ω) =
      β + ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, U i ω • X i ω) := by
    rw [hSplit, smul_add, Matrix.mulVec_add]
    have hFirst : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *ᵥ
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
            (X i ω ⬝ᵥ β) • X i ω) = β := by
      rw [hSmulVec]
      exact hInvMul
    rw [hFirst]
  have hSub : (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          (X i ω ⬝ᵥ β + U i ω) • X i ω) - β) =
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, U i ω • X i ω) := by
    rw [hOlsEq, add_sub_cancel_left]
  rw [hSub]
  exact (Matrix.mulVec_smul _ _ _).symm

private lemma s5b_eq_on_unit {k : Type*} [Fintype k] [DecidableEq k]
    {Ω : Type*} {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ}
    (β : k → ℝ) (n : ℕ) (ω : Ω)
    (hU : IsUnit ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      Matrix.vecMulVec (X i ω) (X i ω))) :
    WithLp.toLp 2 (√(n : ℝ) • (olsSeqEstimator X
        (fun i ω => X i ω ⬝ᵥ β + U i ω) n ω - β)) =
      WithLp.toLp 2 (Matrix.of (fun a b => ((n : ℝ)⁻¹ •
        ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω))⁻¹ a b) *ᵥ
        WithLp.ofLp (√(n : ℝ) • ((n : ℝ)⁻¹ •
          ∑ i ∈ Finset.range n, WithLp.toLp 2 (U i ω • X i ω)))) := by
  have hSqrt := sqrt_smul_olsSeqEstimator_sub (U := U) β n ω hU
  have hOf : WithLp.ofLp (√(n : ℝ) • ((n : ℝ)⁻¹ •
      ∑ i ∈ Finset.range n, WithLp.toLp 2 (U i ω • X i ω))) =
      √(n : ℝ) • ((n : ℝ)⁻¹ •
        ∑ i ∈ Finset.range n, U i ω • X i ω) := by
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum]
  have hMat : Matrix.of (fun a b => ((n : ℝ)⁻¹ •
      ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω))⁻¹ a b) =
      ((n : ℝ)⁻¹ •
        ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω))⁻¹ := rfl
  rw [hSqrt, hMat, hOf]

private lemma tendstoInMeasure_ols_sub_approx {k : Type*} [Fintype k] [DecidableEq k]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ} (β : k → ℝ)
    (hindep : iIndepFun (fun (i : ℕ) (ω : Ω) => (X i ω, U i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, U i ω)) (fun ω => (X 0 ω, U 0 ω)) μ μ)
    (hintGram : ∀ a b, Integrable (fun ω => X 0 ω a * X 0 ω b) μ)
    (hQ : IsUnit (popGram (X 0) μ)) :
    TendstoInMeasure μ
      ((fun (n : ℕ) ω => WithLp.toLp 2 ((√(n : ℝ)) •
          (olsSeqEstimator X (fun i ω => X i ω ⬝ᵥ β + U i ω) n ω - β))) -
        (fun (n : ℕ) ω => WithLp.toLp 2 (Matrix.of (fun a b =>
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω))⁻¹ a b) *ᵥ
          WithLp.ofLp (√(n : ℝ) •
            ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, WithLp.toLp 2 (U i ω • X i ω))))))
      atTop 0 := by
  have hNotUnit := tendsto_measure_not_isUnit_sampleGram
    hindep hident hintGram hQ
  set qhat : ℕ → Ω → Matrix k k ℝ := fun n ω =>
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      Matrix.vecMulVec (X i ω) (X i ω) with hqhat
  set fseq : ℕ → Ω → WithLp 2 (k → ℝ) := fun n ω =>
    WithLp.toLp 2 (√(n : ℝ) • (olsSeqEstimator X
      (fun i ω => X i ω ⬝ᵥ β + U i ω) n ω - β)) with hfseq
  set gseq : ℕ → Ω → WithLp 2 (k → ℝ) := fun n ω =>
    WithLp.toLp 2 (Matrix.of (fun a b => (qhat n ω)⁻¹ a b) *ᵥ
      WithLp.ofLp (√(n : ℝ) • ((n : ℝ)⁻¹ •
        ∑ i ∈ Finset.range n, WithLp.toLp 2 (U i ω • X i ω)))) with hgseq
  intro ε hε
  have hSub : ∀ n : ℕ, {ω | ε ≤ edist ((fseq - gseq) n ω) 0} ⊆
      {ω | ¬IsUnit (qhat n ω)} := by
    intro n ω hmem
    simp only [Set.mem_ofPred_eq] at hmem ⊢
    intro hU
    have hU' : IsUnit ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω)) := by
      simpa [hqhat] using hU
    have hFG : fseq n ω = gseq n ω := by
      simp only [hfseq, hgseq, hqhat]
      exact s5b_eq_on_unit β n ω hU'
    have hZero : (fseq - gseq) n ω = 0 := by
      simp only [Pi.sub_apply, hFG, sub_self]
    rw [hZero, edist_self] at hmem
    exact (not_le_of_gt hε) hmem
  have hLe : (fun n : ℕ => μ {ω | ε ≤ edist ((fseq - gseq) n ω) 0}) ≤
      (fun n : ℕ => μ {ω | ¬IsUnit (qhat n ω)}) :=
    fun n => measure_mono (hSub n)
  have hZero : Tendsto (fun _ : ℕ => (0 : ENNReal)) atTop (𝓝 0) :=
    tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hZero hNotUnit
    (fun n => bot_le) hLe

private lemma aemeasurable_sqrt_smul_olsSeqEstimator_sub {k : Type*} [Fintype k] [DecidableEq k]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ}
    (β : k → ℝ)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, U i ω)) (fun ω => (X 0 ω, U 0 ω)) μ μ)
    (n : ℕ) :
    AEMeasurable (fun ω => WithLp.toLp 2 ((√(n : ℝ)) •
      (olsSeqEstimator X (fun i ω => X i ω ⬝ᵥ β + U i ω) n ω - β))) μ := by
  have hInv : AEMeasurable (fun ω => fun a b =>
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ a b) μ :=
    aemeasurable_sampleGram_inv hident n
  have hInvEntry : ∀ a b, AEMeasurable
      (fun ω => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ a b) μ :=
    fun a b => (measurable_pi_apply b).comp_aemeasurable
      ((measurable_pi_apply a).comp_aemeasurable hInv)
  have hX : ∀ i, AEMeasurable (X i) μ := fun i =>
    measurable_fst.comp_aemeasurable (hident i).aemeasurable_fst
  have hU : ∀ i, AEMeasurable (fun ω => U i ω) μ := fun i =>
    measurable_snd.comp_aemeasurable (hident i).aemeasurable_fst
  have hXCoord : ∀ i a, AEMeasurable (fun ω => X i ω a) μ :=
    fun i a => (measurable_pi_apply a).comp_aemeasurable (hX i)
  have hDot : ∀ i, AEMeasurable (fun ω => X i ω ⬝ᵥ β) μ := fun i => by
    have hEq : (fun ω => X i ω ⬝ᵥ β) = (fun ω => ∑ a, X i ω a * β a) := rfl
    rw [hEq]
    exact Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
      (hXCoord i a).mul aemeasurable_const
  have hY : ∀ i, AEMeasurable (fun ω => X i ω ⬝ᵥ β + U i ω) μ :=
    fun i => (hDot i).add (hU i)
  have hYX : ∀ i a, AEMeasurable
      (fun ω => (X i ω ⬝ᵥ β + U i ω) * X i ω a) μ :=
    fun i a => (hY i).mul (hXCoord i a)
  have hSumYX : ∀ a, AEMeasurable
      (fun ω => ∑ i ∈ Finset.range n, (X i ω ⬝ᵥ β + U i ω) * X i ω a) μ :=
    fun a => Finset.aemeasurable_fun_sum (Finset.range n) fun i _ => hYX i a
  have hScoreEntry : ∀ a, AEMeasurable
      (fun ω => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        (X i ω ⬝ᵥ β + U i ω) • X i ω) a) μ := fun a => by
    have hEqFun :
        (fun ω => ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          (X i ω ⬝ᵥ β + U i ω) • X i ω) a) =
        (fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          (X i ω ⬝ᵥ β + U i ω) * X i ω a) := by
      funext ω
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [hEqFun]
    exact aemeasurable_const.mul (hSumYX a)
  have hOlsEntry : ∀ a, AEMeasurable
      (fun ω => (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          (X i ω ⬝ᵥ β + U i ω) • X i ω)) a) μ := fun a => by
    have hEq : (fun ω => (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          (X i ω ⬝ᵥ β + U i ω) • X i ω)) a) =
        (fun ω => ∑ b, (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          Matrix.vecMulVec (X i ω) (X i ω))⁻¹ a b) *
          (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
            (X i ω ⬝ᵥ β + U i ω) • X i ω) b)) := rfl
    rw [hEq]
    exact Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
      (hInvEntry a b).mul (hScoreEntry b)
  have hSubEntry : ∀ a, AEMeasurable
      (fun ω => ((((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          (X i ω ⬝ᵥ β + U i ω) • X i ω)) - β) a) μ := fun a => by
    have hEq : (fun ω => ((((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          (X i ω ⬝ᵥ β + U i ω) • X i ω)) - β) a) =
        (fun ω => (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *ᵥ
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
            (X i ω ⬝ᵥ β + U i ω) • X i ω)) a - β a) := rfl
    rw [hEq]
    exact (hOlsEntry a).sub aemeasurable_const
  have hSmulEntry : ∀ a, AEMeasurable
      (fun ω => (√(n : ℝ) • ((((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          (X i ω ⬝ᵥ β + U i ω) • X i ω)) - β)) a) μ := fun a => by
    have hEq : (fun ω => (√(n : ℝ) • ((((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          (X i ω ⬝ᵥ β + U i ω) • X i ω)) - β)) a) =
        (fun ω => √(n : ℝ) * (((((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *ᵥ
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
            (X i ω ⬝ᵥ β + U i ω) • X i ω)) - β) a)) := rfl
    rw [hEq]
    exact aemeasurable_const.mul (hSubEntry a)
  have hInner : AEMeasurable (fun ω => √(n : ℝ) • ((((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *ᵥ
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        (X i ω ⬝ᵥ β + U i ω) • X i ω)) - β)) μ :=
    aemeasurable_pi_iff.mpr hSmulEntry
  have hEqFun : (fun ω => WithLp.toLp 2 ((√(n : ℝ)) •
      (olsSeqEstimator X (fun i ω => X i ω ⬝ᵥ β + U i ω) n ω - β))) =
      (fun ω => WithLp.toLp 2 (√(n : ℝ) • ((((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ *ᵥ
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          (X i ω ⬝ᵥ β + U i ω) • X i ω)) - β))) := by
    funext ω
    rw [olsSeqEstimator_eq]
  rw [hEqFun]
  have hCont : Continuous (WithLp.toLp 2 : (k → ℝ) → WithLp 2 (k → ℝ)) := by fun_prop
  exact hCont.measurable.comp_aemeasurable hInner

private lemma map_mulVec_inv_multivariateGaussian {k : Type*} [Fintype k] [DecidableEq k]
    {Q M : Matrix k k ℝ} (hQ : Qᵀ = Q) (hM : M.PosSemidef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ k) M).map
        (fun v => WithLp.toLp 2 (Q⁻¹ *ᵥ WithLp.ofLp v)) =
      multivariateGaussian 0 (Q⁻¹ * M * Q⁻¹) := by
  have hFun : (fun v => WithLp.toLp 2 (Q⁻¹ *ᵥ WithLp.ofLp v)) =
      ⇑(toEuclideanLin (Q⁻¹)) := rfl
  have hT : (Q⁻¹)ᵀ = Q⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hQ]
  have hZero : toEuclideanLin (Q⁻¹) (0 : EuclideanSpace ℝ k) = 0 :=
    map_zero _
  rw [hFun]
  have hMap := MetaMathlibExt.map_toEuclideanLin_multivariateGaussian
    (Q⁻¹) (0 : EuclideanSpace ℝ k) hM
  rw [hZero, hT] at hMap
  exact hMap

/-- The population Gram matrix `popGram X0 μ` is symmetric. -/
private lemma popGram_transpose {k : Type*} [Fintype k] {Ω : Type*} [MeasurableSpace Ω]
    (X0 : Ω → (k → ℝ)) (μ : Measure Ω) : (popGram X0 μ)ᵀ = popGram X0 μ := by
  ext a b
  simp only [popGram, Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  funext ω
  ring

/-- **Asymptotic normality of OLS**: under the ST05.T01 hypotheses plus
square-integrability of the score, the OLS sequence computed from the
observed responses `yᵢ = xᵢ ⬝ᵥ β + uᵢ` satisfies: `√n (β̂ₙ - β)` converges in
distribution to `N(0, Q⁻¹ Ω Q⁻¹)`. -/
theorem tendstoInDistribution_sqrt_mul_olsSeqEstimator_sub
    {k : Type*} [Fintype k] [DecidableEq k]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ} (β : k → ℝ)
    (hindep : iIndepFun (fun (i : ℕ) (ω : Ω) => (X i ω, U i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, U i ω))
      (fun ω => (X 0 ω, U 0 ω)) μ μ)
    (hintGram : ∀ a b, Integrable (fun ω => X 0 ω a * X 0 ω b) μ)
    (hintScore : Integrable (fun ω => (U 0 ω) • X 0 ω) μ)
    (hmeanScore : ∫ ω, (U 0 ω) • X 0 ω ∂μ = 0)
    (hscore2 : MemLp (fun ω => (U 0 ω) • X 0 ω) 2 μ)
    (hQ : IsUnit (popGram (X 0) μ)) :
    TendstoInDistribution
      (fun (n : ℕ) ω => WithLp.toLp 2 ((√(n : ℝ)) •
        (olsSeqEstimator X (fun i ω => X i ω ⬝ᵥ β + U i ω) n ω - β)))
      atTop (id : EuclideanSpace ℝ k → EuclideanSpace ℝ k) (fun _ => μ)
      (multivariateGaussian (0 : EuclideanSpace ℝ k)
        ((popGram (X 0) μ)⁻¹ * (popScoreCov (X 0) (U 0) μ) * (popGram (X 0) μ)⁻¹)) := by
  have hg : Continuous (fun p : EuclideanSpace ℝ k × (k → k → ℝ) =>
      WithLp.toLp 2 (Matrix.of p.2 *ᵥ WithLp.ofLp p.1)) := by
    fun_prop
  obtain ⟨hM, hXZ⟩ := popScoreCov_posSemidef_and_clt hindep hident hintScore hmeanScore hscore2
  have hYtend := tendstoInMeasure_sampleGram_inv
    hindep hident hintGram hQ
  have hYmeas : ∀ (n : ℕ), AEMeasurable (fun ω => fun a b =>
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω) (X i ω))⁻¹ a b) μ :=
    fun (n : ℕ) => aemeasurable_sampleGram_inv hident n
  have hApprox :=
    MeasureTheory.TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const
      hg hXZ hYtend hYmeas
  have hMapEq := map_mulVec_inv_multivariateGaussian (popGram_transpose (X 0) μ) hM
  have hLaw1 : HasLaw
      (fun ω : EuclideanSpace ℝ k =>
        WithLp.toLp 2 ((popGram (X 0) μ)⁻¹ *ᵥ WithLp.ofLp ω))
      (multivariateGaussian (0 : EuclideanSpace ℝ k)
        ((popGram (X 0) μ)⁻¹ * (popScoreCov (X 0) (U 0) μ) *
          (popGram (X 0) μ)⁻¹))
      (multivariateGaussian 0 (popScoreCov (X 0) (U 0) μ)) :=
    ⟨by fun_prop, hMapEq⟩
  have hLaw2 : HasLaw
      (id : EuclideanSpace ℝ k → EuclideanSpace ℝ k)
      (multivariateGaussian (0 : EuclideanSpace ℝ k)
        ((popGram (X 0) μ)⁻¹ * (popScoreCov (X 0) (U 0) μ) *
          (popGram (X 0) μ)⁻¹))
      (multivariateGaussian (0 : EuclideanSpace ℝ k)
        ((popGram (X 0) μ)⁻¹ * (popScoreCov (X 0) (U 0) μ) *
          (popGram (X 0) μ)⁻¹)) :=
    HasLaw.id
  have hS := MeasureTheory.TendstoInDistribution.congr_hasLaw
    hApprox hLaw1 hLaw2
  have hSub := tendstoInMeasure_ols_sub_approx
    β hindep hident hintGram hQ
  have hMeas : ∀ (n : ℕ), AEMeasurable (fun ω =>
      WithLp.toLp 2 ((√(n : ℝ)) •
        (olsSeqEstimator X (fun i ω => X i ω ⬝ᵥ β + U i ω) n ω - β))) μ :=
    fun (n : ℕ) => aemeasurable_sqrt_smul_olsSeqEstimator_sub β hident n
  exact MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub _ _ hS hSub hMeas

/-! ### Relation to the HC0 sandwich of `HeteroskedasticityRobust` -/

/-- `popScoreCov` is the population HC0 meat `hc0PopMeat`, by definition. -/
theorem popScoreCov_eq_hc0PopMeat {k : Type*} [Fintype k] {Ω : Type*} [MeasurableSpace Ω]
    (X0 : Ω → (k → ℝ)) (U0 : Ω → ℝ) (μ : Measure Ω) :
    popScoreCov X0 U0 μ = hc0PopMeat X0 U0 μ :=
  rfl

/-- For any `X0`, `U0` and `μ`, the matrix `Q⁻¹ Ω Q⁻¹`, with `Q = popGram X0 μ` and
`Ω = popScoreCov X0 U0 μ`, is the population HC0 sandwich `hc0PopSandwich`. -/
theorem popScoreCov_sandwich_eq_hc0PopSandwich {k : Type*} [Fintype k] [DecidableEq k]
    {Ω : Type*} [MeasurableSpace Ω] (X0 : Ω → (k → ℝ)) (U0 : Ω → ℝ) (μ : Measure Ω) :
    (popGram X0 μ)⁻¹ * popScoreCov X0 U0 μ * (popGram X0 μ)⁻¹ = hc0PopSandwich X0 U0 μ := by
  rw [hc0PopSandwich, popScoreCov_eq_hc0PopMeat, Matrix.transpose_nonsing_inv, popGram_transpose]

end MathlibExt.Probability.Statistics.LinearModel
