/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.LeastSquares
public import MathlibExt.Probability.Statistics.LinearModel.OLSConsistency
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import MathlibExt.Probability.Statistics.MultivariateCLT
import MathlibExt.Probability.Statistics.Slutsky

/-!
# Asymptotic independence of ridge screening and interaction tests

`tendstoInDistribution_ridgeScreening_interaction` gives the Gaussian limits of the
ridge screening error and its joint law with an individual interaction test.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Finset
open MathlibExt.Probability.Statistics.LinearModel
open Cslib.MachineLearning.LeastSquares (ridgeEstimate)
open scoped NNReal Topology

namespace WantedExt.Biology.RidgeScreeningInteractionWanted

/-- Joint screening design: treatment first, followed by all biomarkers. -/
def screeningDesign {Ω : Type*} {m : ℕ} (T : Ω → ℝ) (X : Ω → Fin m → ℝ)
    (ω : Ω) : Fin (m + 1) → ℝ :=
  Fin.cons (T ω) (X ω)

/-- Individual testing design: biomarker, treatment, and their interaction. -/
def interactionDesign {Ω : Type*} {m : ℕ} (T : Ω → ℝ) (X : Ω → Fin m → ℝ)
    (j : Fin m) (ω : Ω) : Fin 3 → ℝ :=
  ![X ω j, T ω, X ω j * T ω]

/-- For a design $D$ (a map from outcomes to $\mathbb{R}^p$), a response $Y$, a parameter
$\theta \in \mathbb{R}^p$, a penalty sequence $\mathrm{lam}$, a sample size $n$ and a sample
$\mathrm{sample}$ of $n$ outcomes, the scaled error is $\sqrt{n}\,(\hat{\theta} - \theta)$, where
$\hat{\theta} = \operatorname{ridgeEstimate}(D_n, Y \circ \mathrm{sample}, 2\,\mathrm{lam}(n))$
is the normal-equation estimate for the criterion
$(1/2) \sum_i (Y(\mathrm{sample}(i)) - (D_n \theta')_i)^2 + \mathrm{lam}(n) \sum_k (\theta'_k)^2$
(zero when the normal equations are singular), for the design $D_n$ with rows
$D(\mathrm{sample}(i))$. -/
noncomputable def scaledError {Ω : Type*} {p : ℕ} (D : Ω → Fin p → ℝ)
    (Y : Ω → ℝ) (θ : Fin p → ℝ) (lam : ℕ → ℝ) (n : ℕ) (sample : Fin n → Ω) :
    Fin p → ℝ :=
  Real.sqrt n • (Cslib.MachineLearning.LeastSquares.ridgeEstimate (fun i => D (sample i))
    (Y ∘ sample) (2 * lam n) - θ)

section Moments

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma integral_mul_condExp {s : MeasurableSpace Ω} (hs : s ≤ mΩ)
    {f g c : Ω → ℝ} (hf : Measurable[s] f) (hg : Integrable g μ)
    (hfg : Integrable (fun ω => f ω * g ω) μ) (hc : μ[g | s] =ᵐ[μ] c) :
    (∫ ω, f ω * g ω ∂μ) = ∫ ω, f ω * c ω ∂μ := by
  change (∫ ω, (f * g) ω ∂μ) = _
  rw [← integral_condExp hs (f := f * g)]
  apply integral_congr_ae
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hfg hg, hc]
    with ω hω h'ω
  exact hω.trans (congrArg (f ω * ·) h'ω)

private lemma memLp_mul_of_condExp_sq {s : MeasurableSpace Ω} (hs : s ≤ mΩ)
    {f g : Ω → ℝ} {c : ℝ} (hf : Measurable[s] f) (hf₂ : MemLp f 2 μ)
    (hg₂ : MemLp g 2 μ) (hc : 0 ≤ c)
    (hcond : μ[fun ω => g ω ^ 2 | s] =ᵐ[μ] fun _ => c) :
    MemLp (fun ω => f ω * g ω) 2 μ := by
  have hg : Integrable (fun ω => g ω ^ 2) μ :=
    (memLp_two_iff_integrable_sq hg₂.aestronglyMeasurable).mp hg₂
  have hf' : Measurable[mΩ] f := hf.mono hs le_rfl
  -- The residual-square density reduces to a constant on the design sigma-algebra.
  have htrim : (μ.withDensity (fun ω => ENNReal.ofReal (g ω ^ 2))).trim hs =
      ENNReal.ofReal c • μ.trim hs := by
    ext A hA
    rw [trim_measurableSet_eq hs hA, smul_apply, trim_measurableSet_eq hs hA,
      withDensity_apply _ (hs A hA), ← ofReal_integral_eq_lintegral_ofReal
        hg.integrableOn (ae_of_all _ fun _ => sq_nonneg _),
      ← setIntegral_condExp hs hg hA, integral_congr_ae (ae_restrict_of_ae hcond)]
    rw [setIntegral_const, smul_eq_mul, mul_comm (μ.real A), ENNReal.ofReal_mul hc,
      ofReal_measureReal (measure_ne_top μ A), smul_eq_mul]
  refine (memLp_two_iff_integrable_sq (hf'.aestronglyMeasurable.mul
    hg₂.aestronglyMeasurable)).mpr ⟨(hf'.aestronglyMeasurable.mul
      hg₂.aestronglyMeasurable).pow 2, ?_⟩
  have hweight : Measurable[s] (fun ω => ENNReal.ofReal (f ω ^ 2)) :=
    (hf.pow_const 2).ennreal_ofReal
  change (∫⁻ ω, ‖(f ω * g ω) ^ 2‖ₑ ∂μ) < ⊤
  calc
    (∫⁻ ω, ‖(f ω * g ω) ^ 2‖ₑ ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) * ENNReal.ofReal (f ω ^ 2) ∂μ := by
      congr with ω
      rw [Real.eNorm_eq_ofReal (sq_nonneg _), mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    _ = ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂(μ.withDensity (fun ω => ENNReal.ofReal (g ω ^ 2))) :=
      (lintegral_withDensity_eq_lintegral_mul₀ hg.aemeasurable.ennreal_ofReal
        (hweight.mono (ma' := mΩ) hs le_rfl).aemeasurable).symm
    _ = ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ := by
      rw [← lintegral_trim hs hweight, htrim, lintegral_smul_measure, lintegral_trim hs hweight,
        smul_eq_mul]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_iff_integrable_sq hf₂.aestronglyMeasurable).mp hf₂)
        (ae_of_all _ fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_lt_top)

omit [IsProbabilityMeasure μ] in
private lemma memLp_dot {p : ℕ} {D : Ω → Fin p → ℝ} (hD : ∀ k, MemLp (D · k) 2 μ)
    (θ : Fin p → ℝ) : MemLp (fun ω => D ω ⬝ᵥ θ) 2 μ := by
  exact memLp_finsetSum _ fun k _ => (hD k).mul_const (θ k)

omit [IsProbabilityMeasure μ] in
private lemma memLp_mulVec {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    {D : Ω → Fin q → ℝ} (hD : ∀ k, MemLp (D · k) 2 μ) (i : Fin p) :
    MemLp (fun ω => (A *ᵥ D ω) i) 2 μ := by
  simpa only [Matrix.mulVec, dotProduct_comm (A i)] using memLp_dot hD (A i)

omit [IsProbabilityMeasure μ] in
private lemma integral_design_mul {p : ℕ} {D : Ω → Fin p → ℝ}
    (hD : ∀ k, MemLp (D · k) 2 μ) {f : Ω → ℝ} (hf : MemLp f 2 μ)
    (A : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    (∫ ω, (A *ᵥ D ω) i * f ω ∂μ) = (A *ᵥ (fun k => ∫ ω, D ω k * f ω ∂μ)) i := by
  simp only [Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Finset.sum_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    simp only [mul_assoc, integral_const_mul]
  · intro k _
    simpa only [mul_assoc] using (show Integrable (fun ω => A i k * (D ω k * f ω)) μ from
      ((hD k).integrable_mul hf).const_mul (A i k))

omit [IsProbabilityMeasure μ] in
private lemma integral_dual_design {p : ℕ} {D : Ω → Fin p → ℝ}
    (hD : ∀ k, MemLp (D · k) 2 μ) (hQ : (popGram D μ).det ≠ 0) (k l : Fin p) :
    (∫ ω, ((popGram D μ)⁻¹ *ᵥ D ω) k * ((popGram D μ)⁻¹ *ᵥ D ω) l ∂μ) =
      (popGram D μ)⁻¹ k l := by
  let Q := popGram D μ
  have hcol : ∀ a : Fin p,
      (∫ ω, D ω a * (Q⁻¹ *ᵥ D ω) l ∂μ) = (1 : Matrix (Fin p) (Fin p) ℝ) l a := by
    intro a
    simp_rw [mul_comm (D _ a)]
    rw [integral_design_mul hD (hD a)]
    exact congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M l a)
      (nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hQ))
  rw [integral_design_mul hD (memLp_mulVec Q⁻¹ hD l)]
  change (Q⁻¹ *ᵥ _) k = Q⁻¹ k l
  simp_rw [hcol]
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

private lemma score_moments {p : ℕ} {D : Ω → Fin p → ℝ}
    (hD : Measurable D) (hD₂ : ∀ k, MemLp (D · k) 2 μ)
    {u : Ω → ℝ} (hu : MemLp u 2 μ) {v : ℝ} (hv : 0 ≤ v)
    (hmean : μ[u | MeasurableSpace.comap D inferInstance] =ᵐ[μ] 0)
    (hvar : μ[fun ω => u ω ^ 2 | MeasurableSpace.comap D inferInstance] =ᵐ[μ] fun _ => v)
    (hQ : (popGram D μ).det ≠ 0) :
    let S : Ω → Fin p → ℝ := fun ω => u ω • ((popGram D μ)⁻¹ *ᵥ D ω)
    (∀ k, MemLp (S · k) 2 μ) ∧ (∀ k, (∫ ω, S ω k ∂μ) = 0) ∧
      ∀ k l, cov[(S · k), (S · l); μ] = v * (popGram D μ)⁻¹ k l := by
  let F : Ω → Fin p → ℝ := fun ω => (popGram D μ)⁻¹ *ᵥ D ω
  have hF (k : Fin p) : Measurable[MeasurableSpace.comap D inferInstance] (F · k) :=
    ((continuous_apply k).comp (continuous_const.matrix_mulVec continuous_id)).measurable.comp
      (comap_measurable D)
  have hF₂ (k : Fin p) : MemLp (F · k) 2 μ := memLp_mulVec _ hD₂ k
  have hS (k : Fin p) : MemLp (fun ω => u ω * F ω k) 2 μ := by
    simpa only [mul_comm] using memLp_mul_of_condExp_sq hD.comap_le (hF k) (hF₂ k) hu hv hvar
  have hm (k : Fin p) : (∫ ω, u ω * F ω k ∂μ) = 0 := by
    simp_rw [mul_comm (u _) (F _ k)]
    rw [integral_mul_condExp hD.comap_le (hF k) (hu.integrable one_le_two)
      ((hF₂ k).integrable_mul hu) hmean]
    simp
  refine ⟨hS, hm, fun k l => ?_⟩
  change cov[(fun ω => u ω * F ω k), (fun ω => u ω * F ω l); μ] = _
  rw [covariance_eq_sub (hS k) (hS l), hm, zero_mul, sub_zero]
  have heq (ω : Ω) : u ω * F ω k * (u ω * F ω l) = F ω k * F ω l * u ω ^ 2 := by ring
  change (∫ ω, u ω * F ω k * (u ω * F ω l) ∂μ) = _
  rw [integral_congr_ae (ae_of_all _ heq),
    integral_mul_condExp hD.comap_le ((hF k).fun_mul (hF l))
    ((memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu)
    (by exact ((hS k).integrable_mul (hS l)).congr (ae_of_all _ heq)) hvar,
    integral_mul_const]
  change (∫ ω, ((popGram D μ)⁻¹ *ᵥ D ω) k * ((popGram D μ)⁻¹ *ᵥ D ω) l ∂μ) * v = _
  rw [integral_dual_design hD₂ hQ, mul_comm]

end Moments

section Sampling

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

private noncomputable def streamMeasure : Measure (ℕ → Ω) :=
  Measure.infinitePi fun _ : ℕ => μ

private instance : IsProbabilityMeasure (streamMeasure μ) := by
  unfold streamMeasure
  infer_instance

private lemma evalLaw (i : ℕ) : HasLaw (fun ω : ℕ → Ω => ω i) μ (streamMeasure μ) :=
  ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ _⟩

private lemma streamIndep : iIndepFun (fun (i : ℕ) (ω : ℕ → Ω) => ω i) (streamMeasure μ) := by
  exact
    (iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => id) fun _ => measurable_id)

private lemma truncateLaw (n : ℕ) :
    HasLaw (fun (ω : ℕ → Ω) (i : Fin n) => ω i) (Measure.pi fun _ : Fin n => μ)
      (streamMeasure μ) := by
  refine ⟨(Measurable.of_eval fun i => measurable_pi_apply i.val).aemeasurable, ?_⟩
  unfold streamMeasure
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]

private noncomputable def scaledMean {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (F : Ω → E) (n : ℕ) (ω : ℕ → Ω) : E :=
  (Real.sqrt n)⁻¹ • ∑ i ∈ range n, F (ω i)

private lemma scaledMean_pi (μ' : Measure Ω) [IsProbabilityMeasure μ']
    {ι : Type*} [Fintype ι] {S : Ω → ι → ℝ} (hS : Measurable S)
    (hS₂ : ∀ i, MemLp (S · i) 2 μ') (hmean : ∀ i, (∫ ω, S ω i ∂μ') = 0) :
    ∃ (L : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ)),
      (∫ z, L z ∂stdGaussian (EuclideanSpace ℝ ι)) = 0 ∧
      (∀ i j, cov[(L · i), (L · j); stdGaussian (EuclideanSpace ℝ ι)] = cov[(S · i), (S · j); μ']) ∧
      TendstoInDistribution (scaledMean S) atTop L
        (fun _ => streamMeasure μ') (stdGaussian (EuclideanSpace ℝ ι)) := by
  let E := EuclideanSpace ℝ ι
  let e : E ≃L[ℝ] (ι → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
  let F : Ω → E := e.symm ∘ S
  let W (i : ℕ) (ω : ℕ → Ω) := F (ω i)
  have hFm : Measurable F := e.symm.continuous.measurable.comp hS
  have hW (i : ℕ) : HasLaw (W i) (μ'.map F) (streamMeasure μ') :=
    (⟨hFm.aemeasurable, rfl⟩ : HasLaw F (μ'.map F) μ').comp (evalLaw μ' i)
  have hF₂ : MemLp F 2 μ' := memLp_piLp_iff.mpr hS₂
  have hW₂ : MemLp (W 0) 2 (streamMeasure μ') := (evalLaw μ' 0).memLp_comp hF₂
  have hWmean : (∫ ω, W 0 ω ∂streamMeasure μ') = 0 := by
    change (∫ ω, (F ∘ fun σ : ℕ → Ω => σ 0) ω ∂streamMeasure μ') = 0
    rw [(evalLaw μ' 0).integral_comp hFm.aestronglyMeasurable]
    apply e.injective
    rw [map_zero, ← e.integral_comp_comm]
    ext i
    rw [show (fun ω => e (F ω)) = S by ext ω j; exact rfl]
    have h := (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).integral_comp_comm
      ((memLp_pi_iff.mpr hS₂).integrable one_le_two)
    exact h.symm.trans (hmean i)
  obtain ⟨A, hA, hAmean, hAcov, hlim⟩ :=
    exists_tendstoInDistribution_sqrt_smul_mean_sub hW₂
      ((streamIndep μ').comp (fun _ => F) fun _ => hFm)
      (fun i => ⟨(hW i).aemeasurable, (hW 0).aemeasurable, (hW i).map_eq.trans (hW 0).map_eq.symm⟩)
  refine ⟨e.toContinuousLinearMap.comp A, ?_, ?_, ?_⟩
  · change (∫ z, e (A z) ∂stdGaussian E) = 0
    rw [e.integral_comp_comm, hAmean, map_zero]
  · intro i j
    have h := covarianceBilin_apply_basisFun (fun k => memLp_piLp_iff.mp hA.memLp_two k) i j
    rw [show (fun z : E => WithLp.toLp 2 (fun k => A z k)) = (A : E → E) by rfl,
      hAcov, (hW 0).map_eq] at h
    change covarianceBilin (μ'.map (fun ω => WithLp.toLp 2 (S ω))) _ _ = _ at h
    rw [covarianceBilin_apply_basisFun hS₂ i j] at h
    exact h.symm
  · have h := hlim.continuous_comp e.continuous
    refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
    simp only [Function.comp_apply, hWmean, sub_zero, map_smul, map_sum, scaledMean, W,
      smul_smul]
    rw [← div_eq_mul_inv, Real.sqrt_div_self]
    rfl

private lemma map_limit {E E' : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace E'] [MeasurableSpace E'] [BorelSpace E']
    {ν : Measure E'} [IsProbabilityMeasure ν] {L : E' → E}
    {W : (n : ℕ) → (Fin n → Ω) → E} (hW : ∀ n, Measurable (W n))
    (h : TendstoInDistribution (fun n (ω : ℕ → Ω) => W n (fun i => ω i)) atTop L
      (fun _ => streamMeasure μ) ν) :
    let : IsProbabilityMeasure (ν.map L) :=
      (Measure.isProbabilityMeasure_map_iff h.aemeasurable_limit).2 inferInstance
    TendstoInDistribution W atTop id (fun n => Measure.pi fun _ : Fin n => μ) (ν.map L) := by
  have : IsProbabilityMeasure (ν.map L) :=
    (Measure.isProbabilityMeasure_map_iff h.aemeasurable_limit).2 inferInstance
  have hm n : (streamMeasure μ).map (fun ω : ℕ → Ω => W n (fun i => ω i)) =
      (Measure.pi fun _ : Fin n => μ).map (W n) := by
    rw [show (fun ω : ℕ → Ω => W n (fun i => ω ↑i)) =
        W n ∘ (fun (ω : ℕ → Ω) (i : Fin n) => ω i) from rfl,
      ← Measure.map_map (hW n) (Measurable.of_eval fun i => measurable_pi_apply i.val),
      (truncateLaw μ n).map_eq]
  refine ⟨fun n => (hW n).aemeasurable, measurable_id.aemeasurable, ?_⟩
  simpa only [hm, Measure.map_id] using h.tendsto

end Sampling

section Ridge

variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}

private lemma measurable_matrixInv :
    Measurable (Inv.inv : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) := by
  have heq : (Inv.inv : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) =
      fun A => A.det⁻¹ • A.adjugate := funext fun A => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [heq]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

private lemma measurable_scaledError {D : Ω → Fin p → ℝ} {Y : Ω → ℝ}
    (hD : Measurable D) (hY : Measurable Y) (θ : Fin p → ℝ) (lam : ℕ → ℝ) (n : ℕ) :
    Measurable (scaledError D Y θ lam n) := by
  let A : (Fin n → Ω) → Matrix (Fin n) (Fin p) ℝ := fun ω i => D (ω i)
  have hA : Measurable A := Measurable.of_eval fun i => hD.comp (measurable_pi_apply i)
  have hy : Measurable (fun (ω : Fin n → Ω) (i : Fin n) => Y (ω i)) :=
    Measurable.of_eval fun i => hY.comp (measurable_pi_apply i)
  have hB : Measurable (fun ω => (A ω)ᵀ * A ω + (2 * lam n) • 1) :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_id).add continuous_const).measurable.comp
      hA
  have hAy := (continuous_fst.matrix_mulVec continuous_snd).measurable.comp
    ((continuous_id.matrix_transpose.measurable.comp hA).prodMk hy)
  have he := (continuous_fst.matrix_mulVec continuous_snd).measurable.comp
    ((measurable_matrixInv.comp hB).prodMk hAy)
  exact (measurable_const (a := Real.sqrt n)).smul (he.sub (measurable_const (a := θ)))

private noncomputable def adjustedGram (D : Ω → Fin p → ℝ) (lam : ℕ → ℝ)
    (n : ℕ) (ω : ℕ → Ω) : Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ range n, vecMulVec (D (ω i)) (D (ω i)) +
    (2 * (lam n / Real.sqrt n) * (Real.sqrt n)⁻¹) • 1

private noncomputable def ridgeAdjustment (Q : Matrix (Fin p) (Fin p) ℝ)
    (D : Ω → Fin p → ℝ) (θ : Fin p → ℝ) (lam : ℕ → ℝ)
    (n : ℕ) (ω : ℕ → Ω) : (Fin p → Fin p → ℝ) × (Fin p → ℝ) :=
  let A := (adjustedGram D lam n ω)⁻¹
  (A * Q, A *ᵥ ((-2 * (lam n / Real.sqrt n)) • θ))

private lemma measurable_ridgeAdjustment (Q : Matrix (Fin p) (Fin p) ℝ)
    {D : Ω → Fin p → ℝ} (hD : Measurable D) (θ : Fin p → ℝ) (lam : ℕ → ℝ) (n : ℕ) :
    Measurable (ridgeAdjustment Q D θ lam n) := by
  have hA : Measurable (fun ω : ℕ → Ω => adjustedGram D lam n ω) := by
    refine Measurable.of_eval fun k => Measurable.of_eval fun l => ?_
    simp only [adjustedGram, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply]
    have hs : Measurable (fun ω : ℕ → Ω => ∑ i ∈ range n, D (ω i) k * D (ω i) l) :=
      Finset.measurable_fun_sum _ fun i _ =>
        (((measurable_pi_apply k).comp hD).comp (measurable_pi_apply i)).mul
          (((measurable_pi_apply l).comp hD).comp (measurable_pi_apply i))
    exact ((measurable_const (a := (n : ℝ)⁻¹)).mul hs).add measurable_const
  have hInv := measurable_matrixInv.comp hA
  change Measurable (fun ω => ((adjustedGram D lam n ω)⁻¹ * Q,
    (adjustedGram D lam n ω)⁻¹ *ᵥ ((-2 * (lam n / Real.sqrt n)) • θ)))
  exact ((continuous_id.matrix_mul continuous_const).measurable.comp hInv).prodMk
    ((continuous_id.matrix_mulVec continuous_const).measurable.comp hInv)

private lemma adjustedGram_tendsto (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D : Ω → Fin p → ℝ} (hD : Measurable D) (hD₂ : ∀ k, MemLp (D · k) 2 μ)
    {lam : ℕ → ℝ} {lam₀ : ℝ}
    (hlam : Tendsto (fun n => lam n / Real.sqrt n) atTop (𝓝 lam₀)) :
    ∀ᵐ ω ∂streamMeasure μ,
      Tendsto (fun n => adjustedGram D lam n ω) atTop (𝓝 (popGram D μ)) := by
  have hlaws (i : ℕ) : HasLaw (fun ω : ℕ → Ω => D (ω i)) (μ.map D) (streamMeasure μ) :=
    (⟨hD.aemeasurable, rfl⟩ : HasLaw D (μ.map D) μ).comp (evalLaw μ i)
  have hident (i : ℕ) : IdentDistrib (fun ω : ℕ → Ω => D (ω i))
      (fun ω : ℕ → Ω => D (ω 0)) (streamMeasure μ) (streamMeasure μ) :=
    ⟨(hlaws i).aemeasurable, (hlaws 0).aemeasurable, (hlaws i).map_eq.trans (hlaws 0).map_eq.symm⟩
  have hGram := tendsto_sampleGram_ae
    (fun i j hij => ((streamIndep μ).comp (fun _ => D) fun _ => hD).indepFun hij) hident
    (fun k l => (evalLaw μ 0).integrable_comp ((hD₂ k).integrable_mul (hD₂ l)))
  have hQ : popGram (D ∘ fun ω : ℕ → Ω => ω 0) (streamMeasure μ) = popGram D μ := by
    ext k l
    exact (evalLaw μ 0).integral_comp ((hD₂ k).integrable_mul (hD₂ l)).aestronglyMeasurable
  rw [hQ] at hGram
  have hs : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hp := ((tendsto_const_nhds (x := (2 : ℝ))).mul hlam).mul hs
  filter_upwards [hGram] with ω hω
  simpa only [adjustedGram, Function.comp_apply, mul_zero, zero_smul, add_zero] using
    hω.add (hp.smul_const (1 : Matrix (Fin p) (Fin p) ℝ))

private lemma ridgeAdjustment_tendsto (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D : Ω → Fin p → ℝ} (hD : Measurable D) (hD₂ : ∀ k, MemLp (D · k) 2 μ)
    (θ : Fin p → ℝ) {lam : ℕ → ℝ} {lam₀ : ℝ}
    (hlam : Tendsto (fun n => lam n / Real.sqrt n) atTop (𝓝 lam₀))
    (hQ : (popGram D μ).det ≠ 0) :
    TendstoInMeasure (streamMeasure μ) (ridgeAdjustment (popGram D μ) D θ lam) atTop
      (fun _ => ((1 : Matrix (Fin p) (Fin p) ℝ), (-2 * lam₀) • ((popGram D μ)⁻¹ *ᵥ θ))) := by
  let Q := popGram D μ
  apply tendstoInMeasure_of_tendsto_ae
    (fun n => (measurable_ridgeAdjustment Q hD θ lam n).aestronglyMeasurable)
  filter_upwards [adjustedGram_tendsto μ hD hD₂ hlam] with ω hω
  have hi : ContinuousAt Inv.inv Q := continuousAt_matrix_inv Q
    (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hQ)
  have hAi := hi.tendsto.comp hω
  have hb := (hlam.const_mul (-2)).smul_const θ
  have hc := (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp
    (hAi.prodMk_nhds hb)
  have hm := (continuous_id.matrix_mul (continuous_const (y := Q))).continuousAt.tendsto.comp hAi
  change Tendsto (fun n => ((adjustedGram D lam n ω)⁻¹ * Q,
    (adjustedGram D lam n ω)⁻¹ *ᵥ ((-2 * (lam n / Real.sqrt n)) • θ)))
    atTop (𝓝 ((1 : Matrix (Fin p) (Fin p) ℝ), (-2 * lam₀) • (Q⁻¹ *ᵥ θ)))
  simpa only [Function.comp_def, mulVec_smul, id_eq,
    nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hQ)] using hm.prodMk_nhds hc

omit [MeasurableSpace Ω] in
private lemma scaledError_eq {D : Ω → Fin p → ℝ} {Y : Ω → ℝ} {θ : Fin p → ℝ}
    {lam : ℕ → ℝ} {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.det ≠ 0)
    {n : ℕ} (hn : 0 < n) (ω : ℕ → Ω) (hA : (adjustedGram D lam n ω).det ≠ 0) :
    let S (u : Ω) := (Y u - D u ⬝ᵥ θ) • (Q⁻¹ *ᵥ D u)
    let B := ridgeAdjustment Q D θ lam n ω
    scaledError D Y θ lam n (fun i => ω i) = B.1 *ᵥ scaledMean S n ω + B.2 := by
  intro S B
  let X : Matrix (Fin n) (Fin p) ℝ := fun i => D (ω i)
  let y : Fin n → ℝ := fun i => Y (ω i)
  let A := adjustedGram D lam n ω
  let H := Xᵀ * X + (2 * lam n) • 1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, ← pow_two, Real.sq_sqrt hn'.le]
  have hAeq : A = (n : ℝ)⁻¹ • H := by
    have hXX : Xᵀ * X = ∑ i ∈ range n, vecMulVec (D (ω i)) (D (ω i)) := by
      ext k l
      rw [Matrix.sum_apply, Finset.sum_range (fun i => vecMulVec (D (ω i)) (D (ω i)) k l)]
      rw [Matrix.mul_apply]
      rfl
    have hr : 2 * (lam n / Real.sqrt n) * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ * (2 * lam n) := by
      rw [div_eq_mul_inv, ← mul_assoc (2 : ℝ), mul_assoc, hs, mul_comm]
    simp only [A, H, adjustedGram, hXX, smul_add, smul_smul, hr]
  have hHu : IsUnit H.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply hA
    rw [show adjustedGram D lam n ω = A from rfl, hAeq, det_smul, h, mul_zero]
  have hnormal : H *ᵥ (ridgeEstimate X y (2 * lam n) - θ) =
      Xᵀ *ᵥ (y - X *ᵥ θ) - (2 * lam n) • θ := by
    rw [mulVec_sub, ridgeEstimate, mulVec_mulVec, mul_nonsing_inv _ hHu, one_mulVec,
      mulVec_sub, show H *ᵥ θ = Xᵀ *ᵥ (X *ᵥ θ) + (2 * lam n) • θ by
        simp [H, add_mulVec, ← mulVec_mulVec, smul_mulVec]]
    abel
  have hres : Xᵀ *ᵥ (y - X *ᵥ θ) = ∑ i ∈ range n, (Y (ω i) - D (ω i) ⬝ᵥ θ) • D (ω i) := by
    ext k
    rw [Finset.sum_apply, Finset.sum_range (fun i => ((Y (ω i) - D (ω i) ⬝ᵥ θ) • D (ω i)) k)]
    simp only [Matrix.mulVec_apply_eq_sum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hS : Q *ᵥ scaledMean S n ω =
      (Real.sqrt n)⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ θ)) := by
    rw [scaledMean, mulVec_smul, mulVec_sum, hres]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show S (ω i) = (Y (ω i) - D (ω i) ⬝ᵥ θ) • (Q⁻¹ *ᵥ D (ω i)) from rfl,
      mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ), one_mulVec]
  apply mulVec_injective_of_det_ne_zero hA
  change A *ᵥ (Real.sqrt n • (ridgeEstimate X y (2 * lam n) - θ)) =
    A *ᵥ ((A⁻¹ * Q) *ᵥ scaledMean S n ω + A⁻¹ *ᵥ ((-2 * (lam n / Real.sqrt n)) • θ))
  rw [mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
    Matrix.one_mul, hS, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec,
    hAeq, smul_mulVec, mulVec_smul, hnormal, smul_smul, mul_comm (n : ℝ)⁻¹,
    ← div_eq_mul_inv, Real.sqrt_div_self, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

end Ridge

section Interaction

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : ℕ} {T : Ω → ℝ} {X : Ω → Fin m → ℝ}

omit [IsProbabilityMeasure μ] in
private lemma interaction_memLp (hT : Measurable T) (hX : Measurable X)
    (hT₂ : MemLp T 2 μ) (hX₂ : ∀ j, MemLp (X · j) 2 μ) (hI : IndepFun T X μ)
    (j : Fin m) (i : Fin 3) : MemLp (interactionDesign T X j · i) 2 μ := by
  have hXj : Measurable (X · j) := (measurable_pi_apply j).comp hX
  have hXT : MemLp (fun ω => X ω j * T ω) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hXj.fun_mul hT).aestronglyMeasurable).mpr ?_
    simp_rw [mul_pow]
    have hi : IndepFun (fun ω => (X ω j) ^ 2) (fun ω => (T ω) ^ 2) μ :=
      hI.symm.comp (show Measurable (fun x : Fin m → ℝ => (x j) ^ 2) by fun_prop)
        (show Measurable (fun t : ℝ => t ^ 2) by fun_prop)
    exact hi.integrable_mul
      ((memLp_two_iff_integrable_sq (hX₂ j).aestronglyMeasurable).mp (hX₂ j))
      ((memLp_two_iff_integrable_sq hT₂.aestronglyMeasurable).mp hT₂)
  fin_cases i
  · exact hX₂ j
  · exact hT₂
  · exact hXT

private lemma interaction_orthogonal (hT : Measurable T) (hX : Measurable X)
    (hT₂ : MemLp T 2 μ) (hX₂ : ∀ j, MemLp (X · j) 2 μ)
    (hI : IndepFun T X μ) (j : Fin m)
    (hcenter : (∫ ω, T ω ∂μ) = 0 ∨ (∫ ω, X ω j ∂μ) = 0)
    (hG : (popGram (interactionDesign T X j) μ).det ≠ 0) (k : Fin (m + 1)) :
    (∫ ω, screeningDesign T X ω k *
      ((popGram (interactionDesign T X j) μ)⁻¹ *ᵥ interactionDesign T X j ω) 2 ∂μ) = 0 := by
  let a := ∫ ω, T ω ∂μ
  let b := ∫ ω, X ω j ∂μ
  let c : Fin 3 → ℝ := ![-a, -b, 1]
  let V := interactionDesign T X j
  let G := popGram V μ
  -- The centered product is the interaction residual after projection onto the main effects.
  let R (ω : Ω) := (T ω - a) * (X ω j - b)
  have hab : a * b = 0 := hcenter.elim (fun h => by simp [a, h]) (fun h => by simp [b, h])
  have hR (ω : Ω) : R ω = V ω ⬝ᵥ c := by
    simp [R, V, interactionDesign, c, dotProduct, Fin.sum_univ_succ]
    linear_combination hab
  have hzT : (∫ ω, T ω * R ω ∂μ) = 0 := by
    have h₁ : Measurable (fun t : ℝ => t * (t - a)) := by fun_prop
    have h₂ : Measurable (fun x : Fin m → ℝ => x j - b) := by fun_prop
    simp_rw [R, ← mul_assoc]
    have h := IndepFun.integral_fun_mul_eq_mul_integral (hI.comp h₁ h₂)
      ((h₁.comp hT).aestronglyMeasurable) ((h₂.comp hX).aestronglyMeasurable)
    simp only [Function.comp_apply] at h
    rw [h, integral_sub ((hX₂ j).integrable one_le_two) (integrable_const _)]
    simp [b]
  have hzX (l : Fin m) : (∫ ω, X ω l * R ω ∂μ) = 0 := by
    have h₁ : Measurable (fun t : ℝ => t - a) := by fun_prop
    have h₂ : Measurable (fun x : Fin m → ℝ => x l * (x j - b)) := by fun_prop
    have heq (ω : Ω) : X ω l * R ω = (T ω - a) * (X ω l * (X ω j - b)) := by
      simp only [R]
      ring
    simp_rw [heq]
    have h := IndepFun.integral_fun_mul_eq_mul_integral (hI.comp h₁ h₂)
      ((h₁.comp hT).aestronglyMeasurable) ((h₂.comp hX).aestronglyMeasurable)
    simp only [Function.comp_apply] at h
    rw [h, integral_sub (hT₂.integrable one_le_two) (integrable_const _)]
    simp [a]
  have hV₂ : ∀ i, MemLp (V · i) 2 μ := interaction_memLp hT hX hT₂ hX₂ hI j
  have hGc (i : Fin 3) : (G *ᵥ c) i = ∫ ω, V ω i * R ω ∂μ := by
    simp only [G, Matrix.mulVec_apply, dotProduct, popGram, hR]
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k _
      simp_rw [← mul_assoc, integral_mul_const]
      rfl
    · intro k _
      exact (((hV₂ i).integrable_mul (hV₂ k)).mul_const (c k)).congr
        (ae_of_all _ fun ω => mul_assoc (V ω i) (V ω k) (c k))
  let d := (G *ᵥ c) 2
  have hcol : G *ᵥ c = Pi.single 2 d := by
    ext i
    fin_cases i
    · simpa [V, interactionDesign, Pi.single_apply] using (hGc 0).trans (hzX j)
    · simpa [V, interactionDesign, Pi.single_apply] using (hGc 1).trans hzT
    · simp [d]
  have hGu := isUnit_iff_ne_zero.mpr hG
  have hd : d ≠ 0 := by
    intro hd
    have hc : c = 0 := mulVec_injective_of_det_ne_zero hG
      (by simpa [hd, Pi.single_zero, mulVec_zero] using hcol)
    have := congrFun hc 2
    norm_num [c] at this
  have hc : c = G⁻¹ *ᵥ Pi.single 2 d := by
    rw [← hcol, mulVec_mulVec, nonsing_inv_mul _ hGu, one_mulVec]
  have hsym : (G⁻¹)ᵀ = G⁻¹ := by
    rw [transpose_nonsing_inv]
    congr 1
    ext i l
    simp [G, popGram, mul_comm]
  have hdual (ω : Ω) : (G⁻¹ *ᵥ V ω) 2 = R ω * d⁻¹ := by
    have hr := hR ω
    rw [hc, ← dotProduct_transpose_mulVec, hsym, dotProduct_comm, dotProduct_single] at hr
    rw [hr, mul_assoc, mul_inv_cancel₀ hd, mul_one]
  change (∫ ω, screeningDesign T X ω k * (G⁻¹ *ᵥ V ω) 2 ∂μ) = 0
  simp_rw [hdual, ← mul_assoc, integral_mul_const]
  refine mul_eq_zero.mpr (Or.inl ?_)
  refine Fin.cases ?_ (fun l => ?_) k
  · exact hzT
  · exact hzX l

private lemma interaction_score_covariance {Y : Ω → ℝ} {δ : Fin (m + 1) → ℝ}
    {β : Fin 3 → ℝ} {v : ℝ} {j : Fin m}
    (hZ : Measurable (screeningDesign T X))
    (hZ₂ : ∀ k, MemLp (screeningDesign T X · k) 2 μ)
    (hV₂ : ∀ i, MemLp (interactionDesign T X j · i) 2 μ)
    (hY₂ : MemLp Y 2 μ)
    (hmean : μ[fun ω => Y ω - screeningDesign T X ω ⬝ᵥ δ |
      MeasurableSpace.comap (screeningDesign T X) inferInstance] =ᵐ[μ] 0)
    (hvar : μ[fun ω => (Y ω - screeningDesign T X ω ⬝ᵥ δ) ^ 2 |
      MeasurableSpace.comap (screeningDesign T X) inferInstance] =ᵐ[μ] fun _ => v)
    (hv : 0 ≤ v)
    (horth : ∀ k, (∫ ω, screeningDesign T X ω k *
      ((popGram (interactionDesign T X j) μ)⁻¹ *ᵥ interactionDesign T X j ω) 2 ∂μ) = 0) :
    let Z := screeningDesign T X
    let V := interactionDesign T X j
    let f (ω : Ω) := (Y ω - Z ω ⬝ᵥ δ) * ((popGram Z μ)⁻¹ *ᵥ Z ω) j.succ
    let g (ω : Ω) := (Y ω - V ω ⬝ᵥ β) * ((popGram V μ)⁻¹ *ᵥ V ω) 2
    MemLp f 2 μ → MemLp g 2 μ → (∫ ω, f ω ∂μ) = 0 → cov[f, g; μ] = 0 := by
  intro Z V f g hf hg hfm
  let u (ω : Ω) := Y ω - Z ω ⬝ᵥ δ
  let w (ω : Ω) := Y ω - V ω ⬝ᵥ β
  let a (ω : Ω) := ((popGram Z μ)⁻¹ *ᵥ Z ω) j.succ
  let b (ω : Ω) := ((popGram V μ)⁻¹ *ᵥ V ω) 2
  have hV' : Measurable[MeasurableSpace.comap Z inferInstance] V := by
    have h : Measurable (fun z : Fin (m + 1) → ℝ => ![z j.succ, z 0, z j.succ * z 0]) := by
      refine Measurable.of_eval fun i => ?_
      fin_cases i
      · exact measurable_pi_apply j.succ
      · exact measurable_pi_apply 0
      · exact (measurable_pi_apply j.succ).mul (measurable_pi_apply 0)
    exact h.comp (comap_measurable Z)
  have ha : Measurable[MeasurableSpace.comap Z inferInstance] a :=
    ((continuous_apply j.succ).comp (continuous_const.matrix_mulVec continuous_id)).measurable.comp
      (comap_measurable Z)
  have hb : Measurable[MeasurableSpace.comap Z inferInstance] b :=
    ((continuous_apply 2).comp (continuous_const.matrix_mulVec continuous_id)).measurable.comp hV'
  have hb₂ : MemLp b 2 μ := memLp_mulVec _ hV₂ 2
  have hu : MemLp u 2 μ := hY₂.sub (memLp_dot hZ₂ δ)
  have hbu := memLp_mul_of_condExp_sq hZ.comap_le hb hb₂ hu hv hvar
  have hwsub : Measurable[MeasurableSpace.comap Z inferInstance] (fun ω => w ω - u ω) := by
    have heq (ω : Ω) : w ω - u ω = Z ω ⬝ᵥ δ - V ω ⬝ᵥ β := by simp only [w, u]; ring
    simp_rw [heq]
    exact ((continuous_id.dotProduct continuous_const).measurable.comp (comap_measurable Z)).sub
      ((continuous_id.dotProduct continuous_const).measurable.comp hV')
  have hfbu : Integrable (fun ω => f ω * (b ω * u ω)) μ := hf.integrable_mul hbu
  have hfg := hf.integrable_mul hg
  have hmul₁ (ω : Ω) : f ω * (b ω * u ω) = a ω * b ω * u ω ^ 2 := by
    change u ω * a ω * (b ω * u ω) = _
    ring
  have hmul₂ (ω : Ω) : f ω * g ω - f ω * (b ω * u ω) =
      a ω * b ω * (w ω - u ω) * u ω := by
    change u ω * a ω * (w ω * b ω) - u ω * a ω * (b ω * u ω) = _
    ring
  have hfirst := integral_mul_condExp hZ.comap_le (ha.fun_mul hb)
    ((memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu)
    (by simpa only [hmul₁] using hfbu) hvar
  have hsecond := integral_mul_condExp hZ.comap_le ((ha.fun_mul hb).fun_mul hwsub)
    (hu.integrable one_le_two) (by
      exact (hfg.sub hfbu).congr (ae_of_all _ hmul₂)) hmean
  have hab : (∫ ω, a ω * b ω ∂μ) = 0 := by
    unfold a
    rw [integral_design_mul hZ₂ hb₂]
    rw [show (fun k => ∫ ω, Z ω k * b ω ∂μ) = 0 from funext horth, mulVec_zero]
    rfl
  rw [covariance_eq_sub hf hg, hfm, zero_mul, sub_zero]
  have h := integral_sub hfg hfbu
  change (∫ ω, f ω * g ω - f ω * (b ω * u ω) ∂μ) =
    (∫ ω, f ω * g ω ∂μ) - ∫ ω, f ω * (b ω * u ω) ∂μ at h
  rw [integral_congr_ae (ae_of_all _ hmul₂), integral_congr_ae (ae_of_all _ hmul₁)] at h
  rw [hfirst, integral_mul_const, hab, zero_mul] at h
  rw [hsecond, show (∫ ω, a ω * b ω * (w ω - u ω) * (0 : Ω → ℝ) ω ∂μ) = 0 by simp] at h
  simpa using h.symm

end Interaction

section Limit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma transfer_approximation {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace F] {ν : Measure F} [IsProbabilityMeasure ν]
    {A B : ℕ → (ℕ → Ω) → E} {L : F → E}
    (hA : TendstoInDistribution A atTop L (fun _ => streamMeasure μ) ν)
    (hB : ∀ n, Measurable (B n))
    (hAB : ∀ᵐ ω ∂streamMeasure μ, ∀ᶠ n in atTop, A n ω = B n ω) :
    TendstoInDistribution B atTop L (fun _ => streamMeasure μ) ν := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub B L hA ?_ fun n => (hB n).aemeasurable
  apply tendstoInMeasure_of_tendsto_ae fun n =>
    (hB n).aemeasurable.aestronglyMeasurable.sub (hA.forall_aemeasurable n).aestronglyMeasurable
  filter_upwards [hAB] with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hω] with n hn
  change (0 : E) = B n ω - A n ω
  rw [hn, sub_self]

private lemma scaledError_eventually {p : ℕ} {D : Ω → Fin p → ℝ} {Y : Ω → ℝ}
    (hD : Measurable D) (hD₂ : ∀ k, MemLp (D · k) 2 μ)
    (θ : Fin p → ℝ) {lam : ℕ → ℝ} {lam₀ : ℝ}
    (hlam : Tendsto (fun n => lam n / Real.sqrt n) atTop (𝓝 lam₀))
    (hQ : (popGram D μ).det ≠ 0) :
    let Q := popGram D μ
    let S (ω : Ω) := (Y ω - D ω ⬝ᵥ θ) • (Q⁻¹ *ᵥ D ω)
    ∀ᵐ ω ∂streamMeasure μ, ∀ᶠ n in atTop,
      let B := ridgeAdjustment Q D θ lam n ω
      B.1 *ᵥ scaledMean S n ω + B.2 = scaledError D Y θ lam n (fun i => ω i) := by
  dsimp only
  filter_upwards [adjustedGram_tendsto μ hD hD₂ hlam] with ω hω
  have hdet := continuous_id.matrix_det.continuousAt.tendsto.comp hω
  -- The law of large numbers makes the normal equations eventually nonsingular.
  have hne : ∀ᶠ n in atTop, (adjustedGram D lam n ω).det ≠ 0 :=
    hdet (isOpen_ne.mem_nhds hQ)
  filter_upwards [hne, eventually_gt_atTop (0 : ℕ)] with n ha hn
  exact (scaledError_eq hQ hn ω ha).symm

private lemma gaussian_affine_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure E} [IsGaussian ν]
    (A : E →L[ℝ] F) (b : F) : IsGaussian (ν.map (fun z => A z + b)) := by
  apply isGaussian_of_map_eq_gaussianReal
  intro L
  let J := L.comp A
  have hJ := IsGaussian.map_eq_gaussianReal (μ := ν) J
  refine ⟨(∫ z, J z ∂ν) + L b, (Var[J; ν]).toNNReal, ?_⟩
  rw [Measure.map_map L.continuous.measurable (by fun_prop)]
  have heq : (L ∘ fun z => A z + b) = (fun x : ℝ => x + L b) ∘ J := by
    ext z
    simp [J]
  rw [heq, ← Measure.map_map (by fun_prop) J.continuous.measurable, hJ, gaussianReal_map_add_const]

private lemma integral_gaussian_coord {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsGaussian ν]
    {L : E →L[ℝ] (ι → ℝ)} (h : (∫ z, L z ∂ν) = 0) (i : ι) :
    (∫ z, L z i ∂ν) = 0 := by
  have hL : HasGaussianLaw (fun z => L z) ν := IsGaussian.hasGaussianLaw_id.map_fun L
  have he := (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).integral_comp_comm hL.integrable
  rw [h, map_zero] at he
  exact he

private lemma ridge_joint_stream {p q : ℕ} {D : Ω → Fin p → ℝ} {V : Ω → Fin q → ℝ}
    {Y : Ω → ℝ} (hY : Measurable Y)
    (hD : Measurable D) (hV : Measurable V)
    (hD₂ : ∀ k, MemLp (D · k) 2 μ) (hV₂ : ∀ k, MemLp (V · k) 2 μ)
    (θ : Fin p → ℝ) (β : Fin q → ℝ) {lam : ℕ → ℝ} {lam₀ : ℝ}
    (hlam : Tendsto (fun n => lam n / Real.sqrt n) atTop (𝓝 lam₀))
    (hQ : (popGram D μ).det ≠ 0) (hG : (popGram V μ).det ≠ 0) :
    let I := Fin p ⊕ Fin q
    let E := EuclideanSpace ℝ I
    let Q := popGram D μ
    let G := popGram V μ
    let S (ω : Ω) : I → ℝ := Sum.elim
      ((Y ω - D ω ⬝ᵥ θ) • (Q⁻¹ *ᵥ D ω)) ((Y ω - V ω ⬝ᵥ β) • (G⁻¹ *ᵥ V ω))
    let b := (-2 * lam₀) • (Q⁻¹ *ᵥ θ)
    (∀ i, MemLp (S · i) 2 μ) → (∀ i, (∫ ω, S ω i ∂μ) = 0) →
    ∃ L : E →L[ℝ] (I → ℝ),
      (∫ z, L z ∂stdGaussian E) = 0 ∧
      (∀ i j, cov[(L · i), (L · j); stdGaussian E] = cov[(S · i), (S · j); μ]) ∧
      TendstoInDistribution
        (fun n (ω : ℕ → Ω) =>
          (scaledError D Y θ lam n (fun i => ω i), scaledError V Y β (fun _ => 0) n (fun i => ω i)))
        atTop (fun z => ((fun i => L z (Sum.inl i)) + b, fun j => L z (Sum.inr j)))
        (fun _ => streamMeasure μ) (stdGaussian E) := by
  intro I E Q G S b hS₂ hSmean
  have hS : Measurable S := by
    refine Measurable.of_eval fun i => ?_
    cases i with
    | inl k =>
        exact (hY.sub ((continuous_id.dotProduct continuous_const).measurable.comp hD)).mul
          (((continuous_apply k).comp
            (continuous_const.matrix_mulVec continuous_id)).measurable.comp hD)
    | inr k =>
        exact (hY.sub ((continuous_id.dotProduct continuous_const).measurable.comp hV)).mul
          (((continuous_apply k).comp
            (continuous_const.matrix_mulVec continuous_id)).measurable.comp hV)
  obtain ⟨L, hLm, hLc, hCLT⟩ := scaledMean_pi μ hS hS₂ hSmean
  refine ⟨L, hLm, hLc, ?_⟩
  let B := ridgeAdjustment Q D θ lam
  let C := ridgeAdjustment G V β (fun _ => 0)
  have hz : Tendsto (fun n : ℕ => (0 : ℝ) / Real.sqrt n) atTop (𝓝 0) := by simp
  have hb := ridgeAdjustment_tendsto μ hD hD₂ θ hlam hQ
  have hc := ridgeAdjustment_tendsto μ hV hV₂ β hz hG
  have hbc := hb.prodMk hc
  let F : (I → ℝ) × (((Fin p → Fin p → ℝ) × (Fin p → ℝ)) ×
      ((Fin q → Fin q → ℝ) × (Fin q → ℝ))) → (Fin p → ℝ) × (Fin q → ℝ) :=
    fun w => (w.2.1.1 *ᵥ (w.1 ∘ Sum.inl) + w.2.1.2, w.2.2.1 *ᵥ (w.1 ∘ Sum.inr) + w.2.2.2)
  have hF : Continuous F :=
    ((continuous_snd.fst.fst.matrix_mulVec
      (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp continuous_fst)).add
      continuous_snd.fst.snd).prodMk
    ((continuous_snd.snd.fst.matrix_mulVec
      (continuous_pi fun i => (continuous_apply (Sum.inr i)).comp continuous_fst)).add
      continuous_snd.snd.snd)
  have hAp := hCLT.continuous_comp_prodMk_of_tendstoInMeasure_const hF hbc
    (fun n => ((measurable_ridgeAdjustment Q hD θ lam n).prodMk
      (measurable_ridgeAdjustment G hV β (fun _ => 0) n)).aemeasurable)
  have hAs : TendstoInDistribution (fun n ω => F (scaledMean S n ω, B n ω, C n ω)) atTop
      (fun z => ((fun i => L z (Sum.inl i)) + b, fun j => L z (Sum.inr j)))
      (fun _ => streamMeasure μ) (stdGaussian E) := by
    refine hAp.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun z => ?_)
    simp [F, b, Q, one_mulVec, Function.comp_def]
  refine transfer_approximation hAs (fun n => ?_) ?_
  · have ht : Measurable (fun (ω : ℕ → Ω) (i : Fin n) => ω i) :=
      Measurable.of_eval fun i => measurable_pi_apply i.val
    exact ((measurable_scaledError hD hY θ lam n).comp ht).prodMk
      ((measurable_scaledError hV hY β (fun _ => 0) n).comp ht)
  · filter_upwards [scaledError_eventually (μ := μ) (Y := Y) hD hD₂ θ hlam hQ,
      scaledError_eventually (μ := μ) (Y := Y) hV hV₂ β hz hG] with ω hω hω'
    filter_upwards [hω, hω'] with n hn hn'
    have hleft : scaledMean S n ω ∘ Sum.inl =
        scaledMean (fun u => (Y u - D u ⬝ᵥ θ) • (Q⁻¹ *ᵥ D u)) n ω := by
      ext k
      simp [scaledMean, Finset.sum_apply, S]
    have hright : scaledMean S n ω ∘ Sum.inr =
        scaledMean (fun u => (Y u - V u ⬝ᵥ β) • (G⁻¹ *ᵥ V u)) n ω := by
      ext k
      simp [scaledMean, Finset.sum_apply, S]
    refine Prod.ext ?_ ?_
    · change (B n ω).1 *ᵥ (scaledMean S n ω ∘ Sum.inl) + (B n ω).2 = _
      rw [hleft]
      exact hn
    · change (C n ω).1 *ᵥ (scaledMean S n ω ∘ Sum.inr) + (C n ω).2 = _
      rw [hright]
      exact hn'

end Limit

/-- **Ridge screening and individual interaction testing in linear regression.**
The full screening error has Gaussian limit with mean `-2lam₀ Sigma⁻¹δ` and covariance
`σ² Sigma⁻¹`, where `Sigma = E[ZZᵀ]`, `Z = (T, X₁, …, Xₘ)`, and `σ²` is the constant
conditional residual variance. The loss is half the sum of squared errors, and the
ridge penalty includes treatment. The rate `lam n / √n → lam₀` admits `lam₀ = 0`.

With treatment independent of the whole biomarker vector, either treatment or the
selected biomarker centered, and a correctly specified homoscedastic individual
model with zero interaction coefficient, the screening vector and interaction
error converge jointly to a Gaussian law. Its selected screening coordinate and
interaction coordinate have zero covariance and are independent. The sequence
`lam = fun _ => 0`, with `lam₀ = 0`, gives the unpenalized theorem.

Finite second moments, measurable observations, and nonsingular population designs
make the linear-regression regularity conditions explicit. Independent subjects are
represented by the sample laws `Measure.pi (fun _ : Fin n => μ)`. Conditional means
and second moments are conditioned on the entire corresponding design. Covariance
here is that of the limiting Gaussian law (the asymptotic sandwich covariance).

Source: J. Wang, A. Patel, J. M. S. Wason and P. J. Newcombe,
"Two-stage penalized regression screening to detect biomarker–treatment interactions
in randomized clinical trials", Biometrics 78 (2022), 141–150,
https://doi.org/10.1111/biom.13424; numbering of arXiv:2004.12028v2,
https://arxiv.org/abs/2004.12028v2, Section 2.4. There Lemma 1 gives the ridge limit
law, with `σ` and `Sigma` a constant and an invertible constant matrix, and Theorem 1
and Corollary 1 give the vanishing covariance of the two scaled errors, for a binary
treatment indicator and models without intercepts. The joint Gaussian limit and the
independence of its two coordinates are stated here, not in those results. -/
public theorem tendstoInDistribution_ridgeScreening_interaction
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ) (T Y : Ω → ℝ) (X : Ω → Fin m → ℝ)
    (δ : Fin (m + 1) → ℝ) (σ lam₀ : ℝ) (lam : ℕ → ℝ)
    (hT : Measurable T) (hX : Measurable X) (hY : Measurable Y)
    (hT₂ : MemLp T 2 μ) (hX₂ : ∀ j, MemLp (fun ω => X ω j) 2 μ)
    (hY₂ : MemLp Y 2 μ) (hσ : 0 < σ) (hlam : ∀ n, 0 ≤ lam n)
    (hlam₀ : 0 ≤ lam₀) (hlamrate : Tendsto (fun n => lam n / Real.sqrt n) atTop (𝓝 lam₀))
    (hmean : μ[fun ω => Y ω - screeningDesign T X ω ⬝ᵥ δ |
      MeasurableSpace.comap (screeningDesign T X) inferInstance] =ᵐ[μ] 0)
    (hvariance : μ[fun ω => (Y ω - screeningDesign T X ω ⬝ᵥ δ) ^ 2 |
      MeasurableSpace.comap (screeningDesign T X) inferInstance] =ᵐ[μ] fun _ => σ ^ 2)
    (hSigma : (MathlibExt.Probability.Statistics.LinearModel.popGram
      (screeningDesign T X) μ).det ≠ 0) :
    let Z := screeningDesign T X
    let Sigma := MathlibExt.Probability.Statistics.LinearModel.popGram Z μ
    ∃ (γ : Measure (Fin (m + 1) → ℝ)) (hγ : IsGaussian γ),
      letI := hγ
      (∀ k, (∫ z, z k ∂γ) = -2 * lam₀ * (Sigma⁻¹ *ᵥ δ) k) ∧
      (∀ k l, cov[fun z => z k, fun z => z l; γ] = σ ^ 2 * Sigma⁻¹ k l) ∧
      TendstoInDistribution (scaledError Z Y δ lam) atTop id
        (fun n => Measure.pi (fun _ : Fin n => μ)) γ ∧
      (∀ (j : Fin m) (β : Fin 3 → ℝ) (τ : ℝ),
        0 < τ → IndepFun T X μ →
        ((∫ ω, T ω ∂μ) = 0 ∨ (∫ ω, X ω j ∂μ) = 0) → β 2 = 0 →
        let V := interactionDesign T X j
        let G := MathlibExt.Probability.Statistics.LinearModel.popGram V μ
        μ[fun ω => Y ω - V ω ⬝ᵥ β | MeasurableSpace.comap V inferInstance] =ᵐ[μ] 0 →
        μ[fun ω => (Y ω - V ω ⬝ᵥ β) ^ 2 |
          MeasurableSpace.comap V inferInstance] =ᵐ[μ] (fun _ => τ ^ 2) →
        G.det ≠ 0 →
        ∃ (Γ : Measure ((Fin (m + 1) → ℝ) × ℝ)) (hΓ : IsGaussian Γ),
          letI := hΓ
          Γ.map Prod.fst = γ ∧
          (∫ z, z.2 ∂Γ) = 0 ∧
          cov[Prod.snd, Prod.snd; Γ] = τ ^ 2 * G⁻¹ 2 2 ∧
          cov[fun z => z.1 j.succ, Prod.snd; Γ] = 0 ∧
          IndepFun (fun z => z.1 j.succ) Prod.snd Γ ∧
          TendstoInDistribution
            (fun (n : ℕ) (sample : Fin n → Ω) =>
              (scaledError Z Y δ lam n sample,
                scaledError V Y β (fun _ => 0) n sample 2))
            atTop id (fun n => Measure.pi (fun _ : Fin n => μ)) Γ)
    := by
  classical
  intro Z Sigma
  let penalties (n : ℕ) : ℝ≥0 := ⟨lam n, hlam n⟩
  let penaltyLimit : ℝ≥0 := ⟨lam₀, hlam₀⟩
  let lam (n : ℕ) : ℝ := penalties n
  let lam₀ : ℝ := penaltyLimit
  change Tendsto (fun n => lam n / Real.sqrt n) atTop (𝓝 lam₀) at hlamrate
  have hXm (i : Fin m) : Measurable (X · i) := (measurable_pi_apply i).comp hX
  have hZ : Measurable Z := Measurable.of_eval fun k => Fin.cases hT hXm k
  have hZ₂ (k : Fin (m + 1)) : MemLp (Z · k) 2 μ := Fin.cases hT₂ hX₂ k
  let u (ω : Ω) := Y ω - Z ω ⬝ᵥ δ
  have hu : MemLp u 2 μ := hY₂.sub (memLp_dot hZ₂ δ)
  obtain ⟨hS₂, hSm, hSc⟩ := score_moments hZ hZ₂ hu (pow_nonneg hσ.le 2) hmean hvariance hSigma
  let b : Fin (m + 1) → ℝ := (-2 * lam₀) • (Sigma⁻¹ *ᵥ δ)
  let E := EuclideanSpace ℝ (Fin (m + 1) ⊕ Fin (m + 1))
  obtain ⟨L, hLm, hLc, hL⟩ :=
    ridge_joint_stream hY hZ hZ hZ₂ hZ₂ δ δ hlamrate hSigma hSigma
      (fun i => Sum.rec hS₂ hS₂ i) (fun i => Sum.rec hSm hSm i)
  let A : E →L[ℝ] (Fin (m + 1) → ℝ) :=
    ContinuousLinearMap.pi fun k => (ContinuousLinearMap.proj (Sum.inl k)).comp L
  let γ := (stdGaussian E).map (fun z => A z + b)
  have hγ : IsGaussian γ := gaussian_affine_map A b
  let := hγ
  have hlimit : TendstoInDistribution (scaledError Z Y δ lam) atTop id
      (fun n => Measure.pi fun _ : Fin n => μ) γ :=
    map_limit μ (measurable_scaledError hZ hY δ lam) (hL.continuous_comp continuous_fst)
  refine ⟨γ, hγ, fun k => ?_, fun k l => ?_, hlimit, ?_⟩
  · have hA : Measurable (fun z => A z + b) := A.continuous.measurable.add measurable_const
    have hk : Measurable (fun z : Fin (m + 1) → ℝ => z k) := measurable_pi_apply k
    change (∫ z, z k ∂(stdGaussian E).map (fun z => A z + b)) = b k
    rw [integral_map hA.aemeasurable hk.aestronglyMeasurable]
    change (∫ z, L z (Sum.inl k) + b k ∂stdGaussian E) = b k
    have hi : Integrable (fun z => L z (Sum.inl k)) (stdGaussian E) :=
      (IsGaussian.hasGaussianLaw_id.map_fun
        ((ContinuousLinearMap.proj (Sum.inl k)).comp L)).integrable
    rw [integral_add hi (integrable_const _), integral_gaussian_coord hLm (Sum.inl k)]
    simp
  · have hLi (i : Fin (m + 1) ⊕ Fin (m + 1)) :
        Integrable (fun z => L z i) (stdGaussian E) :=
      (IsGaussian.hasGaussianLaw_id.map_fun ((ContinuousLinearMap.proj i).comp L)).integrable
    rw [show γ = (stdGaussian E).map (fun z => A z + b) from rfl,
      covariance_map_fun ((measurable_pi_apply k).aestronglyMeasurable)
        ((measurable_pi_apply l).aestronglyMeasurable) (by fun_prop)]
    change cov[(fun z => L z (Sum.inl k) + b k),
      (fun z => L z (Sum.inl l) + b l); stdGaussian E] = _
    rw [covariance_add_const_left (hLi _), covariance_add_const_right (hLi _), hLc]
    exact hSc k l
  · intro j β τ hτ hI hcenter _ V G hVmean hVvar hG
    have hV : Measurable V := Measurable.of_eval fun i => by
      fin_cases i
      · exact hXm j
      · exact hT
      · exact (hXm j).mul hT
    have hV₂ : ∀ i, MemLp (V · i) 2 μ := interaction_memLp hT hX hT₂ hX₂ hI j
    have huV : MemLp (fun ω => Y ω - V ω ⬝ᵥ β) 2 μ := hY₂.sub (memLp_dot hV₂ β)
    obtain ⟨hU₂, hUm, hUc⟩ :=
      score_moments hV hV₂ huV (pow_nonneg hτ.le 2) hVmean hVvar hG
    have hcross := interaction_score_covariance hZ hZ₂ hV₂ hY₂ hmean hvariance (sq_nonneg σ)
      (interaction_orthogonal hT hX hT₂ hX₂ hI j hcenter hG)
      (hS₂ j.succ) (hU₂ 2) (hSm j.succ)
    let E' := EuclideanSpace ℝ (Fin (m + 1) ⊕ Fin 3)
    obtain ⟨M, hMm, hMc, hM⟩ :=
      ridge_joint_stream hY hZ hV hZ₂ hV₂ δ β hlamrate hSigma hG
        (fun i => Sum.rec hS₂ hU₂ i) (fun i => Sum.rec hSm hUm i)
    let A' : E' →L[ℝ] (Fin (m + 1) → ℝ) × ℝ :=
      (ContinuousLinearMap.pi fun k => (ContinuousLinearMap.proj (Sum.inl k)).comp M).prod
        ((ContinuousLinearMap.proj (Sum.inr (2 : Fin 3))).comp M)
    let Γ := (stdGaussian E').map (fun z => A' z + (b, 0))
    have hΓ : IsGaussian Γ := gaussian_affine_map A' (b, 0)
    let := hΓ
    have hΓlim : TendstoInDistribution
        (fun n smp => (scaledError Z Y δ lam n smp, scaledError V Y β (fun _ => 0) n smp 2))
        atTop id (fun n => Measure.pi fun _ : Fin n => μ) Γ := by
      have h := hM.continuous_comp (g := fun z => (z.1, z.2 2)) (by fun_prop)
      refine map_limit μ (fun n => ?_) ?_
      · exact (measurable_scaledError hZ hY δ lam n).prodMk
          ((measurable_pi_apply 2).comp (measurable_scaledError hV hY β (fun _ => 0) n))
      · refine h.congr (fun _ => ae_of_all _ fun _ => rfl) ?_
        exact ae_of_all _ fun _ => by simp [A', b, Sigma]
    have hfst := hΓlim.continuous_comp continuous_fst
    have hmarg := tendstoInDistribution_unique _ hfst hlimit
    have hMi (i : Fin (m + 1) ⊕ Fin 3) :
        Integrable (fun z => M z i) (stdGaussian E') :=
      (IsGaussian.hasGaussianLaw_id.map_fun ((ContinuousLinearMap.proj i).comp M)).integrable
    have hΓm : (∫ z, z.2 ∂Γ) = 0 := by
      rw [show Γ = (stdGaussian E').map (fun z => A' z + (b, 0)) from rfl,
        integral_map (by fun_prop) measurable_snd.aestronglyMeasurable]
      change (∫ z, M z (Sum.inr 2) + 0 ∂stdGaussian E') = 0
      simp only [add_zero]
      exact integral_gaussian_coord hMm (Sum.inr 2)
    have hΓv : cov[Prod.snd, Prod.snd; Γ] = τ ^ 2 * G⁻¹ 2 2 := by
      rw [show Γ = (stdGaussian E').map (fun z => A' z + (b, 0)) from rfl,
        covariance_map_fun (by fun_prop) (by fun_prop) (by fun_prop)]
      change cov[(fun z => M z (Sum.inr 2) + 0), (fun z => M z (Sum.inr 2) + 0); stdGaussian E'] = _
      simp only [add_zero]
      rw [hMc]
      exact hUc 2 2
    have hΓc : cov[fun z => z.1 j.succ, Prod.snd; Γ] = 0 := by
      rw [show Γ = (stdGaussian E').map (fun z => A' z + (b, 0)) from rfl,
        covariance_map_fun (by fun_prop) (by fun_prop) (by fun_prop)]
      change cov[(fun z => M z (Sum.inl j.succ) + b j.succ),
        (fun z => M z (Sum.inr 2) + 0); stdGaussian E'] = _
      simp only [add_zero]
      rw [covariance_add_const_left (hMi _), hMc]
      exact hcross
    let P : ((Fin (m + 1) → ℝ) × ℝ) →L[ℝ] ℝ × ℝ :=
      ((ContinuousLinearMap.proj j.succ).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        (ContinuousLinearMap.snd ℝ _ _)
    have hp : HasGaussianLaw (fun z : (Fin (m + 1) → ℝ) × ℝ => (z.1 j.succ, z.2)) Γ :=
      IsGaussian.hasGaussianLaw_id.map_fun P
    exact ⟨Γ, hΓ, by simpa only [Function.comp_def, id_eq, Measure.map_id] using hmarg,
      hΓm, hΓv, hΓc, hp.indepFun_of_covariance_eq_zero hΓc, hΓlim⟩

end WantedExt.Biology.RidgeScreeningInteractionWanted
