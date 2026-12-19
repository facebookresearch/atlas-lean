/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import MathlibExt.MeasureTheory.OptimalTransport.WassersteinConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.CramerWold
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Distributions.Gaussian.Fernique
import MathlibExt.Probability.Statistics.EmpiricalMallows
import MathlibExt.Probability.Statistics.MallowsMetric

/-!
# The bootstrap for the mean (Bickel and Freedman, 1981)

The conditional bootstrap law of an i.i.d. square-integrable random vector converges almost
surely to the centered Gaussian with its covariance matrix as both sample sizes tend to infinity.
The proof identifies finite resampling laws with convolution powers, compares centered
normalized sums in Wasserstein distance, and applies the scalar central limit theorem and
Cramér–Wold.

P. J. Bickel and D. A. Freedman, "Some asymptotic theory for the bootstrap",
*Ann. Statist.* 9 (1981) 1196–1217, Theorem 2.2(a).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.Probability.Statistics.MallowsMetric

namespace MathlibExt.Probability.Statistics.BootstrapWanted

private noncomputable def empiricalLaw {k : ℕ}
    (x : ℕ → EuclideanSpace ℝ (Fin k)) (n : ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin k)) :=
  ⟨((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n + 1), Measure.dirac (x i),
    ⟨by simp [ENNReal.inv_mul_cancel (by positivity : (n + 1 : ℝ≥0∞) ≠ 0) (by finiteness)]⟩⟩

private theorem tendsto_of_wasserstein_comparison {γ E : Type*}
    [PseudoEMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] {l : Filter γ} [l.IsCountablyGenerated]
    {μs νs : γ → ProbabilityMeasure E} {ν : ProbabilityMeasure E} {e : γ → ℝ≥0∞}
    (hν : Tendsto νs l (𝓝 ν)) (he : Tendsto e l (𝓝 0))
    (hbound : ∀ i, wasserstein 2 (μs i) (νs i) ≤ e i) :
    Tendsto μs l (𝓝 ν) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  let f' : E →ᵇ ℝ := ⟨⟨f, hL.continuous⟩, ⟨C, hC⟩⟩
  have hint (ρ : ProbabilityMeasure E) : Integrable f (ρ : Measure E) :=
    f'.integrable (ρ : Measure E)
  have hdiff : Tendsto (fun i => ‖∫ x, f x ∂(μs i : Measure E) -
      ∫ x, f x ∂(νs i : Measure E)‖ₑ) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (ENNReal.Tendsto.const_mul he (Or.inr (by finiteness : (L : ℝ≥0∞) ≠ ∞)) :
        Tendsto (fun i => (L : ℝ≥0∞) * e i) l (𝓝 ((L : ℝ≥0∞) * 0))))
    · exact fun _ => bot_le
    · intro i
      exact (enorm_integral_sub_le_mul_wasserstein_one hL (hint _) (hint _)).trans
        (mul_le_mul_right
          ((wasserstein_mono (p := 1) (q := 2) (by norm_num) (by norm_num) _ _).trans
            (hbound i)) _)
  have hzero : Tendsto (fun i => ∫ x, f x ∂(μs i : Measure E) -
      ∫ x, f x ∂(νs i : Measure E)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def, Real.eNorm_eq_ofReal_abs] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdiff
  have htest := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν) f'
  simpa [f'] using hzero.add htest

private theorem memLp_empiricalLaw {k : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin k)) (n : ℕ) :
    MemLp id 2 (empiricalLaw x n : Measure (EuclideanSpace ℝ (Fin k))) := by
  apply (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
  change Integrable (fun y : EuclideanSpace ℝ (Fin k) => ‖y‖ ^ 2)
    (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n + 1), Measure.dirac (x i))
  apply Integrable.smul_measure _ (by finiteness)
  exact (integrable_finsetSum_measure).mpr fun i _ =>
    integrable_dirac (f := fun y : EuclideanSpace ℝ (Fin k) => ‖y‖ ^ 2) (by finiteness)

private theorem integral_empiricalLaw {k : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin k)) (n : ℕ) :
    ∫ y, y ∂(empiricalLaw x n : Measure (EuclideanSpace ℝ (Fin k))) =
      ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (n + 1), x i := by
  change (∫ y, y ∂(((n + 1 : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ i ∈ Finset.range (n + 1), Measure.dirac (x i))) = _
  rw [integral_smul_measure, integral_finsetSum_measure
    (fun i _ => integrable_dirac (f := fun y : EuclideanSpace ℝ (Fin k) => y) (by finiteness))]
  simp [ENNReal.toReal_add]

private theorem charFun_convPow {k : ℕ}
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) (m : ℕ)
    (t : EuclideanSpace ℝ (Fin k)) :
    charFun (convPow μ m : Measure (EuclideanSpace ℝ (Fin k))) t =
      charFun (μ : Measure (EuclideanSpace ℝ (Fin k))) t ^ m := by
  induction m with
  | zero => simp [convPow, charFun]
  | succ m hm => rw [convPow, toMeasure_conv, charFun_conv, hm, pow_succ]

private noncomputable def resamplingLaw {k : ℕ}
    (x : ℕ → EuclideanSpace ℝ (Fin k)) (n m : ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin k)) :=
  ⟨((((n + 1 : ℕ) : ℝ≥0∞) ^ m)⁻¹ •
    ∑ I : Fin m → Fin (n + 1), Measure.dirac (∑ j, x (I j))),
    ⟨by simp [ENNReal.inv_mul_cancel (by positivity : ((n + 1 : ℝ≥0∞) ^ m) ≠ 0)
      (by finiteness)]⟩⟩

private theorem charFun_resamplingLaw {k : ℕ}
    (x : ℕ → EuclideanSpace ℝ (Fin k)) (n m : ℕ) (t : EuclideanSpace ℝ (Fin k)) :
    charFun (resamplingLaw x n m : Measure (EuclideanSpace ℝ (Fin k))) t =
      charFun (empiricalLaw x n : Measure (EuclideanSpace ℝ (Fin k))) t ^ m := by
  change (∫ y, Complex.exp (↑(inner ℝ y t) * Complex.I)
    ∂((((n + 1 : ℕ) : ℝ≥0∞) ^ m)⁻¹ •
      ∑ I : Fin m → Fin (n + 1), Measure.dirac (∑ j, x (I j)))) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun I _ =>
    integrable_dirac (f := fun y => Complex.exp (↑(inner ℝ y t) * Complex.I)) (by finiteness))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, RCLike.real_smul_eq_coe_mul]
  change _ = (∫ y, Complex.exp (↑(inner ℝ y t) * Complex.I)
    ∂(((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n + 1), Measure.dirac (x i))) ^ m
  rw [integral_smul_measure, integral_finsetSum_measure (fun i _ =>
    integrable_dirac (f := fun y => Complex.exp (↑(inner ℝ y t) * Complex.I)) (by finiteness))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    RCLike.real_smul_eq_coe_mul]
  have hprod := Fintype.prod_sum (fun (_ : Fin m) (i : Fin (n + 1)) =>
    Complex.exp (↑(inner ℝ (x i) t) * Complex.I))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  rw [mul_pow]
  congr 1
  · simp
  have hsum : (∑ i ∈ Finset.range (n + 1),
      Complex.exp (↑(inner ℝ (x i) t) * Complex.I)) ^ m =
      ∑ I : Fin m → Fin (n + 1), ∏ j, Complex.exp (↑(inner ℝ (x (I j)) t) * Complex.I) := by
    rw [Finset.sum_range]
    exact hprod
  rw [hsum]
  apply Finset.sum_congr rfl
  intro I _
  simp [sum_inner, Finset.sum_mul, Complex.exp_sum]

private theorem resamplingLaw_eq_convPow {k : ℕ}
    (x : ℕ → EuclideanSpace ℝ (Fin k)) (n m : ℕ) :
    resamplingLaw x n m = convPow (empiricalLaw x n) m := by
  apply Subtype.ext
  change (resamplingLaw x n m : Measure (EuclideanSpace ℝ (Fin k))) =
    (convPow (empiricalLaw x n) m : Measure (EuclideanSpace ℝ (Fin k)))
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_resamplingLaw, charFun_convPow]

private theorem empiricalLaw_map_sub {k : ℕ}
    (x : ℕ → EuclideanSpace ℝ (Fin k)) (n : ℕ) (a : EuclideanSpace ℝ (Fin k)) :
    (empiricalLaw x n).map (· - a) = empiricalLaw (fun i => x i - a) n := by
  apply Subtype.ext
  change (Measure.map (· - a) (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ i ∈ Finset.range (n + 1), Measure.dirac (x i))) = _
  rw [Measure.map_smul, Measure.map_finset_sum]
  · simp [empiricalLaw]
  · fun_prop
  · fun_prop

private noncomputable def normalizedLaw {k : ℕ}
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) (m : ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin k)) :=
  (convPow (μ.map (· - ∫ y, y ∂(μ : Measure (EuclideanSpace ℝ (Fin k))))) m).map
    ((Real.sqrt m)⁻¹ • ·)

private theorem integral_normalized_empiricalLaw {k : ℕ}
    (x : ℕ → EuclideanSpace ℝ (Fin k)) (n m : ℕ) (f : EuclideanSpace ℝ (Fin k) →ᵇ ℝ) :
    ∫ y, f y ∂(normalizedLaw (empiricalLaw x n) m : Measure (EuclideanSpace ℝ (Fin k))) =
      (((n + 1 : ℕ) : ℝ) ^ m)⁻¹ * ∑ I : Fin m → Fin (n + 1),
        f (Real.sqrt m • ((m : ℝ)⁻¹ • ∑ j, x (I j) -
          ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (n + 1), x i)) := by
  unfold normalizedLaw
  rw [integral_empiricalLaw, empiricalLaw_map_sub, ← resamplingLaw_eq_convPow]
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
  change (∫ y, f ((Real.sqrt m)⁻¹ • y)
    ∂((((n + 1 : ℕ) : ℝ≥0∞) ^ m)⁻¹ •
      ∑ I : Fin m → Fin (n + 1), Measure.dirac
        (∑ j, (x (I j) - ((n + 1 : ℕ) : ℝ)⁻¹ •
          ∑ i ∈ Finset.range (n + 1), x i)))) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun I _ =>
    integrable_dirac (f := fun y => f ((Real.sqrt m)⁻¹ • y)) (by finiteness))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  congr 1
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  simp only [smul_sub, smul_smul]
  have h1 : Real.sqrt (m : ℝ) * (m : ℝ)⁻¹ = (Real.sqrt m)⁻¹ := by
    rw [← div_eq_mul_inv, Real.sqrt_div_self]
  have h2 : (Real.sqrt (m : ℝ))⁻¹ * (m : ℝ) = Real.sqrt m := by
    rw [inv_mul_eq_div, Real.div_sqrt]
  rw [← mul_assoc, h2, h1]

private theorem covarianceMatrix_form {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin k)} (hX : MemLp X 2 P)
    (x y : EuclideanSpace ℝ (Fin k)) :
    x ⬝ᵥ (Matrix.of fun a b => cov[fun ω => X ω a, fun ω => X ω b; P]) *ᵥ y =
      covarianceBilin (P.map X) x y := by
  have hcoordinates : ∀ a, MemLp (fun ω => X ω a) 2 P := fun a => hX.eval_piLp a
  have hcov := covarianceBilin_apply_pi hcoordinates x y
  have hfun : (fun ω => WithLp.toLp 2 (fun a => X ω a)) = X := by
    ext ω a
    rfl
  rw [hfun] at hcov
  rw [hcov]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem covarianceMatrix_posSemidef {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin k)} (hX : MemLp X 2 P) :
    (Matrix.of fun a b => cov[fun ω => X ω a, fun ω => X ω b; P]).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext a b
    simp [covariance_comm]
  · rw [star_trivial, covarianceMatrix_form hX (WithLp.toLp 2 x) (WithLp.toLp 2 x)]
    exact covarianceBilin_self_nonneg _

private theorem normalizedLaw_eq_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)} (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k)))
    (hlaw : P.map (X 0) = (μ : Measure (EuclideanSpace ℝ (Fin k)))) (m : ℕ) :
    (normalizedLaw μ m : Measure (EuclideanSpace ℝ (Fin k))) =
      P.map (fun ω => (Real.sqrt m)⁻¹ • (∑ i ∈ Finset.range m, X i ω -
        (m : ℝ) • ∫ y, y ∂(μ : Measure (EuclideanSpace ℝ (Fin k))))) := by
  let a := ∫ y, y ∂(μ : Measure (EuclideanSpace ℝ (Fin k)))
  have hm (i : ℕ) : Measurable (fun ω => X i ω - a) := (hmeas i).sub measurable_const
  have hi : iIndepFun (fun i ω => X i ω - a) P :=
    hindep.comp (fun _ y => y - a) (by fun_prop)
  have hl (i : ℕ) : P.map (fun ω => X i ω - a) =
      ((μ.map (· - a)) : Measure (EuclideanSpace ℝ (Fin k))) := by
    rw [ProbabilityMeasure.toMeasure_map, ← hlaw, ← (hident i).map_eq,
      Measure.map_map (by fun_prop) (hmeas i)]
    rfl
  have hsumMeas : Measurable (fun ω => ∑ i ∈ Finset.range m, (X i ω - a)) := by
    fun_prop
  have hc : (convPow (μ.map (· - a)) m : Measure (EuclideanSpace ℝ (Fin k))) =
      P.map (fun ω => ∑ i ∈ Finset.range m, (X i ω - a)) := by
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_convPow]
    have hprod := (hi.restrict (Finset.range m)).charFun_map_fun_finsetSum_eq_prod
      (fun i _ => (hm i).aemeasurable)
    rw [congrFun hprod t]
    simp only [hl, Finset.prod_apply, Finset.prod_const, Finset.card_range]
  unfold normalizedLaw
  rw [ProbabilityMeasure.toMeasure_map, hc,
    Measure.map_map (by fun_prop) hsumMeas]
  apply Measure.map_congr
  filter_upwards [] with ω
  simp [a, Finset.sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℝ]

private theorem hasLaw_covarianceGaussian_inner {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin k)} (hmeas : Measurable X) (hX : MemLp X 2 P)
    (t : EuclideanSpace ℝ (Fin k)) :
    HasLaw (fun y => ⟪y, t⟫) (gaussianReal 0 (Var[fun ω => ⟪X ω, t⟫; P]).toNNReal)
      (multivariateGaussian 0 (Matrix.of fun a b => cov[fun ω => X ω a, fun ω => X ω b; P])) := by
  let S := Matrix.of fun a b => cov[fun ω => X ω a, fun ω => X ω b; P]
  have hS : S.PosSemidef := covarianceMatrix_posSemidef hX
  refine ⟨by fun_prop, ?_⟩
  have hinner : (fun y => ⟪y, t⟫) = (innerSL ℝ t) := by
    ext y
    exact real_inner_comm _ _
  rw [hinner, IsGaussian.map_eq_gaussianReal,
    ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian, map_zero]
  congr 2
  change Var[fun y => ⟪t, y⟫; multivariateGaussian 0 S] = _
  rw [← covarianceBilin_self IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hS,
    covarianceMatrix_form hX]
  have : IsProbabilityMeasure (P.map X) := inferInstance
  have hmap2 : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hmeas.aemeasurable).mpr hX
  rw [covarianceBilin_self hmap2, variance_map (by fun_prop) hmeas.aemeasurable]
  simp only [Function.comp_def, real_inner_comm t]

private theorem tendsto_normalizedLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)} (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX : MemLp (X 0) 2 P) (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k)))
    (hlaw : P.map (X 0) = (μ : Measure (EuclideanSpace ℝ (Fin k)))) :
    Tendsto (normalizedLaw μ) atTop
      (𝓝 (⟨multivariateGaussian 0
        (Matrix.of fun a b => cov[fun ω => X 0 ω a, fun ω => X 0 ω b; P]), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin k)))) := by
  let S := Matrix.of fun a b => cov[fun ω => X 0 ω a, fun ω => X 0 ω b; P]
  let ν := multivariateGaussian 0 S
  have hmean : ∫ y, y ∂(μ : Measure (EuclideanSpace ℝ (Fin k))) = ∫ ω, X 0 ω ∂P := by
    rw [← hlaw, integral_map (hmeas 0).aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin k) => y) (P.map (X 0)))]
  have hclt : TendstoInDistribution
      (fun (m : ℕ) ω => (Real.sqrt m)⁻¹ • (∑ i ∈ Finset.range m, X i ω -
        (m : ℝ) • ∫ y, y ∂(μ : Measure (EuclideanSpace ℝ (Fin k)))))
      atTop id (fun _ => P) ν := by
    refine TendstoInDistribution.of_inner (P := P) (P' := ν)
      (X := fun (m : ℕ) ω => (Real.sqrt m)⁻¹ • (∑ i ∈ Finset.range m, X i ω -
        (m : ℝ) • ∫ y, y ∂(μ : Measure (EuclideanSpace ℝ (Fin k)))))
      (X' := id) aemeasurable_id (fun m => ?_) ?_
    · exact (((Finset.measurable_sum (Finset.range m) (fun i _ => hmeas i)).sub
        measurable_const).const_smul ((Real.sqrt (m : ℝ))⁻¹)).aemeasurable
    · intro t
      have ht : Measurable (fun y : EuclideanSpace ℝ (Fin k) => ⟪y, t⟫) := by fun_prop
      have hscalar := tendstoInDistribution_inv_sqrt_mul_sum_sub
        (X := fun i ω => ⟪X i ω, t⟫) (Y := fun y => ⟪y, t⟫) (P := P) (P' := ν)
        (hasLaw_covarianceGaussian_inner (hmeas 0) hX t) (hX.inner_const t)
        (hindep.comp (fun _ y => ⟪y, t⟫) (fun _ => ht)) (fun i => (hident i).comp ht)
      have hinnerMean : ∫ ω, ⟪X 0 ω, t⟫ ∂P = ⟪∫ ω, X 0 ω ∂P, t⟫ := by
        simp_rw [real_inner_comm t]
        exact integral_inner (hX.integrable one_le_two) t
      convert hscalar using 1
      · ext m ω
        rw [real_inner_smul_left, inner_sub_left, sum_inner, real_inner_smul_left,
          hmean, ← hinnerMean]
      · rfl
  have hmaps (m : ℕ) :
      (⟨P.map (fun ω => (Real.sqrt m)⁻¹ • (∑ i ∈ Finset.range m, X i ω -
        (m : ℝ) • ∫ y, y ∂(μ : Measure (EuclideanSpace ℝ (Fin k))))),
        inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) = normalizedLaw μ m := by
    apply Subtype.ext
    change _ = (normalizedLaw μ m : Measure (EuclideanSpace ℝ (Fin k)))
    exact (normalizedLaw_eq_map hmeas hindep hident μ hlaw m).symm
  have hT : Tendsto (normalizedLaw μ) atTop
      (𝓝 (⟨ν.map id, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k)))) :=
    hclt.tendsto.congr hmaps
  have hlimit : (⟨ν.map id, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) =
      ⟨multivariateGaussian 0
        (Matrix.of fun a b => cov[fun ω => X 0 ω a, fun ω => X 0 ω b; P]), inferInstance⟩ := by
    apply Subtype.ext
    exact Measure.map_id
  rw [hlimit] at hT
  exact hT

/-- **Bootstrap of the mean in `ℝ^k`** (P. J. Bickel and D. A. Freedman, *Ann. Statist.* 9
(1981), Theorem 2.2(a)). Let `X₀, X₁, …` be i.i.d. in `ℝ^k` with `E‖X₀‖² < ∞`, and let `S` be
the covariance matrix of `X₀`. Along almost every sample sequence, as `n, m → ∞`, the
conditional law of `√m ((1/m) ∑_j X*_j - (1/(n+1)) ∑_{i ≤ n} X_i)` converges weakly to the
centred normal law with covariance `S`. -/
public theorem bootstrap_mean_tendsto_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hL2 : MemLp (X 0) 2 P) :
    ∀ᵐ ω ∂P, ∀ f : EuclideanSpace ℝ (Fin k) →ᵇ ℝ, Tendsto (fun nm : ℕ × ℕ =>
        (((nm.1 + 1 : ℕ) : ℝ) ^ nm.2)⁻¹ * ∑ I : Fin nm.2 → Fin (nm.1 + 1),
          f (Real.sqrt nm.2 • ((nm.2 : ℝ)⁻¹ • ∑ j, X (I j) ω -
            ((nm.1 + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (nm.1 + 1), X i ω)))
      (atTop ×ˢ atTop)
      (𝓝 (∫ x, f x ∂(multivariateGaussian 0
        (Matrix.of fun a b => cov[fun ω => X 0 ω a, fun ω => X 0 ω b; P]))))
    := by
  -- Mutual independence forces `P` to be a probability measure.
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k)) :=
    ⟨P.map (X 0), inferInstance⟩
  have hlaw : P.map (X 0) = (μ : Measure (EuclideanSpace ℝ (Fin k))) := rfl
  have hμ2 : MemLp id 2 (μ : Measure (EuclideanSpace ℝ (Fin k))) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hmeas 0).aemeasurable).mpr hL2
  have hmom : ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(μ : Measure (EuclideanSpace ℝ (Fin k))) < ∞ := by
    simpa using lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by finiteness : (2 : ℝ≥0∞) ≠ ∞) hμ2.eLpNorm_lt_top
  have hemp := tendsto_wasserstein_empirical (p := 2) (by norm_num) hmeas hindep hident μ
    hlaw hmom (fun n ω => empiricalLaw (fun i => X i ω) n) (fun _ _ => rfl)
  have hgauss := tendsto_normalizedLaw hmeas hindep hident hL2 μ hlaw
  filter_upwards [hemp] with ω hω
  have hweak : Tendsto (fun nm : ℕ × ℕ =>
      normalizedLaw (empiricalLaw (fun i => X i ω) nm.1) nm.2)
      (atTop ×ˢ atTop)
      (𝓝 (⟨multivariateGaussian 0
        (Matrix.of fun a b => cov[fun ω => X 0 ω a, fun ω => X 0 ω b; P]), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin k)))) := by
    apply tendsto_of_wasserstein_comparison (hgauss.comp tendsto_snd) (hω.comp tendsto_fst)
    intro nm
    exact wasserstein_two_normalizedSum_le (empiricalLaw (fun i => X i ω) nm.1) μ
      (memLp_empiricalLaw _ _) hμ2 nm.2
  intro f
  have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak f
  simpa only [integral_normalized_empiricalLaw, ProbabilityMeasure.coe_mk] using htest

end MathlibExt.Probability.Statistics.BootstrapWanted
