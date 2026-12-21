/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathlibExt.Probability.Statistics.LinearModel.AffineMMSE
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration

/-! # Gaussian identification of the affine minimum mean-square-error estimator -/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Topology Pointwise

namespace WantedExt.Probability.AffineMinimumMeanSquareError

open MathlibExt.Probability.Statistics.LinearModel.AffineMMSE

public abbrev Vec (n : ℕ) := Fin n → ℝ

/-! ### Helper lemmas for the Gaussian affine MMSE identification -/

private lemma memLp_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {X : Ω → Vec n} (hX₂ : MemLp X 2 μ) (i : Fin n) :
    MemLp (fun ω => X ω i) 2 μ :=
  hX₂.norm.mono' ((continuous_apply i).comp_aestronglyMeasurable hX₂.aestronglyMeasurable)
    (ae_of_all _ fun ω => norm_le_pi_norm (X ω) i)

private lemma indepFun_affineResidual_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {n p : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Vec n) (Y : Ω → Vec p)
    (hX₂ : MemLp X 2 μ) (hY₂ : MemLp Y 2 μ)
    (hYY : (crossCovariance μ Y Y).PosDef) (hGaussian : HasGaussianLaw (fun ω => (X ω, Y ω)) μ) :
    IndepFun (affineResidual X Y (slope μ X Y) (intercept μ X Y)) Y μ := by
  let K := slope μ X Y
  let b₀ := intercept μ X Y
  let R₀ := affineResidual X Y K b₀
  have hX_coord : ∀ i, MemLp (fun ω => X ω i) 2 μ := memLp_coord hX₂
  have hY_coord : ∀ j, MemLp (fun ω => Y ω j) 2 μ := memLp_coord hY₂
  let mulK : Vec p →L[ℝ] Vec n := (Matrix.mulVecLin K).toContinuousLinearMap
  let L : Vec n × Vec p →L[ℝ] Vec n × Vec p :=
    (ContinuousLinearMap.fst ℝ (Vec n) (Vec p) -
      mulK.comp (ContinuousLinearMap.snd ℝ (Vec n) (Vec p))).prod
      (ContinuousLinearMap.snd ℝ (Vec n) (Vec p))
  have hGauss_lin : HasGaussianLaw (fun ω => (X ω - K *ᵥ Y ω, Y ω)) μ := by
    have hL : (L ∘ fun ω => (X ω, Y ω)) = fun ω => (X ω - K *ᵥ Y ω, Y ω) := by
      ext ω i <;> simp [L, mulK]
    rw [← hL]
    exact hGaussian.map L
  have hcov0 : ∀ (i : Fin n) (j : Fin p),
      cov[fun ω => (X ω - K *ᵥ Y ω) i, fun ω => Y ω j; μ] = 0 := by
    intro i j
    have horth := (affineMMSE_orthogonality hX_coord hY_coord hYY).2
    have hij : cov[fun ω => R₀ ω i, fun ω => Y ω j; μ] = 0 := by
      have := congrFun (congrFun horth i) j
      simpa [R₀, K, b₀, crossCovariance] using this
    have hR₀_eq : (fun ω => R₀ ω i) = fun ω => (X ω - K *ᵥ Y ω) i + (-b₀ i) := by
      ext ω
      simp only [R₀, affineResidual, Pi.sub_apply, Pi.add_apply]
      ring
    have hmul_mem : MemLp (fun ω => (K *ᵥ Y ω) i) 2 μ :=
      memLp_finsetSum Finset.univ fun k _ => (hY_coord k).const_mul (K i k)
    have hlin_mem : MemLp (fun ω => (X ω - K *ᵥ Y ω) i) 2 μ :=
      (hX_coord i).sub hmul_mem
    rw [hR₀_eq, covariance_add_const_left (hlin_mem.integrable one_le_two)] at hij
    exact hij
  have hindep_lin : IndepFun (fun ω => X ω - K *ᵥ Y ω) Y μ :=
    hGauss_lin.indepFun_of_covariance_eval hcov0
  have hR₀_comp : R₀ = (fun v : Vec n => v - b₀) ∘ (fun ω => X ω - K *ᵥ Y ω) := by
    ext ω i
    simp only [R₀, affineResidual, Function.comp_apply, Pi.sub_apply, Pi.add_apply]
    ring
  rw [show affineResidual X Y K b₀ = R₀ from rfl, hR₀_comp]
  exact hindep_lin.comp (measurable_id.sub measurable_const) measurable_id

/-- Let `X` and `Y` be jointly Gaussian, measurable, square-integrable real random vectors on a
probability space, with positive definite observation covariance `S = Cov(Y, Y)`. The affine
predictor with slope `K = Cov(X, Y) S⁻¹` and intercept `b₀ = E[X] - K E[Y]` agrees almost everywhere
with the conditional expectation of `X` given `Y`. Its mean squared Euclidean error is therefore
no greater than that of any square-integrable measurable function of `Y`.

Source: B. D. O. Anderson and J. B. Moore, [*Optimal Filtering*][source], §5.2, Theorems 2.1–2.2
(printed pp. 93–94), nonsingular case.

[source]: https://users.cecs.anu.edu.au/~john/papers/BOOK/B02.PDF#page=103 -/
public theorem affineMinimumMeanSquareError {Ω : Type*} [MeasurableSpace Ω]
    {n p : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Vec n) (Y : Ω → Vec p)
    (hX : Measurable X) (hY : Measurable Y) (hX₂ : MemLp X 2 μ) (hY₂ : MemLp Y 2 μ)
    (hYY : (crossCovariance μ Y Y).PosDef) (hGaussian : HasGaussianLaw (fun ω => (X ω, Y ω)) μ) :
    let K := slope μ X Y
    let b₀ := intercept μ X Y
    let R₀ := affineResidual X Y K b₀
    (condExp (MeasurableSpace.comap Y inferInstance) μ X =ᵐ[μ]
      fun ω => K *ᵥ Y ω + b₀) ∧
    ∀ f : Vec p → Vec n, Measurable f → MemLp (f ∘ Y) 2 μ →
      meanSquare μ R₀ ≤ meanSquare μ (fun ω => X ω - f (Y ω)) := by
  dsimp only
  let K := slope μ X Y
  let b₀ := intercept μ X Y
  let R₀ := affineResidual X Y K b₀
  have hmY_le : MeasurableSpace.comap Y inferInstance ≤ ‹MeasurableSpace Ω› := hY.comap_le
  have hX_coord : ∀ i, MemLp (fun ω => X ω i) 2 μ := memLp_coord hX₂
  have hY_coord : ∀ j, MemLp (fun ω => Y ω j) 2 μ := memLp_coord hY₂
  have hmean0 : vectorMean μ R₀ = 0 := (affineMMSE_orthogonality hX_coord hY_coord hYY).1
  have hindep : IndepFun R₀ Y μ :=
    indepFun_affineResidual_of_hasGaussianLaw μ X Y hX₂ hY₂ hYY hGaussian
  have haff_mem : MemLp (fun ω => K *ᵥ Y ω + b₀) 2 μ := by
    have hmul : MemLp (fun ω => (Matrix.mulVecLin K).toContinuousLinearMap (Y ω)) 2 μ :=
      (Matrix.mulVecLin K).toContinuousLinearMap.comp_memLp' hY₂
    exact hmul.add (memLp_const b₀)
  have hR₀_mem : MemLp R₀ 2 μ := hX₂.sub haff_mem
  have hR₀_int : Integrable R₀ μ := hR₀_mem.integrable one_le_two
  have haff_int : Integrable (fun ω => K *ᵥ Y ω + b₀) μ := haff_mem.integrable one_le_two
  have hR₀_meas : Measurable R₀ := by
    have hmul : Measurable (fun ω => K *ᵥ Y ω) :=
      (Matrix.mulVecLin K).toContinuousLinearMap.continuous.measurable.comp hY
    exact hX.sub (hmul.add measurable_const)
  have hR₀_integral : ∫ ω, R₀ ω ∂μ = 0 := by
    funext i
    change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) (∫ ω, R₀ ω ∂μ) = 0
    rw [← ContinuousLinearMap.integral_comp_comm _ hR₀_int]
    exact congrFun hmean0 i
  constructor
  · -- Part 1: `condExp (comap Y _) μ X =ᵐ[μ] fun ω => K *ᵥ Y ω + b₀`
    have hX_eq : X = R₀ + fun ω => K *ᵥ Y ω + b₀ := by
      funext ω i
      simp only [R₀, affineResidual, Pi.add_apply, Pi.sub_apply]
      ring
    have hcond_add : condExp (MeasurableSpace.comap Y inferInstance) μ X =ᵐ[μ]
        condExp (MeasurableSpace.comap Y inferInstance) μ R₀ +
        condExp (MeasurableSpace.comap Y inferInstance) μ (fun ω => K *ᵥ Y ω + b₀) := by
      conv_lhs => rw [hX_eq]
      exact condExp_add hR₀_int haff_int _
    have hcond_R₀ : condExp (MeasurableSpace.comap Y inferInstance) μ R₀ =ᵐ[μ]
        fun _ => (0 : Vec n) := by
      have hind_m : Indep (MeasurableSpace.comap R₀ inferInstance)
          (MeasurableSpace.comap Y inferInstance) μ :=
        (IndepFun_iff_Indep R₀ Y μ).mp hindep
      have hsm_R₀ : StronglyMeasurable[MeasurableSpace.comap R₀ inferInstance] R₀ :=
        Measurable.stronglyMeasurable (comap_measurable R₀)
      have h := condExp_indep_eq hR₀_meas.comap_le hmY_le hsm_R₀ hind_m
      filter_upwards [h] with ω hω
      rw [hω, hR₀_integral]
    have hcond_aff : condExp (MeasurableSpace.comap Y inferInstance) μ
        (fun ω => K *ᵥ Y ω + b₀) =ᵐ[μ] fun ω => K *ᵥ Y ω + b₀ := by
      have haff_mY : StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
          (fun ω => K *ᵥ Y ω + b₀) := by
        have hcont : Continuous (fun y : Vec p => K *ᵥ y + b₀) :=
          (Matrix.mulVecLin K).toContinuousLinearMap.continuous.add continuous_const
        exact (hcont.measurable.comp (comap_measurable Y)).stronglyMeasurable
      exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hmY_le haff_mY haff_int)
    filter_upwards [hcond_add, hcond_R₀, hcond_aff] with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, zero_add]
  · -- Part 2: `meanSquare μ R₀ ≤ meanSquare μ (fun ω => X ω - f (Y ω))`
    intro f hf hf₂
    let g : Ω → Vec n := fun ω => K *ᵥ Y ω + b₀ - f (Y ω)
    have hg₂ : MemLp g 2 μ := haff_mem.sub hf₂
    have hR₀_coord : ∀ i, MemLp (fun ω => R₀ ω i) 2 μ := memLp_coord hR₀_mem
    have hg_coord : ∀ i, MemLp (fun ω => g ω i) 2 μ := memLp_coord hg₂
    have hdiff_coord : ∀ i, MemLp (fun ω => (X ω - f (Y ω)) i) 2 μ :=
      memLp_coord (hX₂.sub hf₂)
    rw [meanSquare, meanSquare,
      integral_finsetSum _ fun i _ => (hR₀_coord i).integrable_sq,
      integral_finsetSum _ fun i _ => (hdiff_coord i).integrable_sq]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsplit : ∀ ω, (X ω - f (Y ω)) i ^ 2 =
        R₀ ω i ^ 2 + (2 * (R₀ ω i * g ω i) + g ω i ^ 2) := by
      intro ω
      have h : (X ω - f (Y ω)) i = R₀ ω i + g ω i := by
        simp only [R₀, g, affineResidual, Pi.sub_apply, Pi.add_apply]
        ring
      rw [h]; ring
    simp_rw [hsplit]
    have hint_cross : Integrable (fun ω => R₀ ω i * g ω i) μ :=
      (hR₀_coord i).integrable_mul (hg_coord i)
    have hcross_zero : ∫ ω, R₀ ω i * g ω i ∂μ = 0 := by
      have hind_i : IndepFun (fun ω => R₀ ω i) (fun ω => g ω i) μ := by
        have hg_meas : Measurable (fun y : Vec p => (K *ᵥ y + b₀ - f y) i) := by
          have h1 : Measurable (fun y : Vec p => K *ᵥ y + b₀) :=
            ((Matrix.mulVecLin K).toContinuousLinearMap.continuous.add continuous_const).measurable
          exact (measurable_pi_apply i).comp (h1.sub hf)
        exact hindep.comp (measurable_pi_apply i) hg_meas
      change ∫ ω, ((fun ω => R₀ ω i) * (fun ω => g ω i)) ω ∂μ = 0
      rw [hind_i.integral_mul_eq_mul_integral (hR₀_coord i).aestronglyMeasurable
        (hg_coord i).aestronglyMeasurable]
      have h0 : ∫ ω, R₀ ω i ∂μ = 0 := congrFun hmean0 i
      rw [h0, zero_mul]
    have h2g : Integrable (fun ω => 2 * (R₀ ω i * g ω i) + g ω i ^ 2) μ :=
      (hint_cross.const_mul 2).add (hg_coord i).integrable_sq
    rw [integral_add (hR₀_coord i).integrable_sq h2g,
      integral_add (hint_cross.const_mul 2) (hg_coord i).integrable_sq,
      integral_const_mul, hcross_zero, mul_zero, zero_add]
    exact le_add_of_nonneg_right (integral_nonneg fun ω => sq_nonneg (g ω i))

/-! ### Helper lemmas for the standard normal square counterexample -/

private lemma integrable_pow_mul_exp_neg_sq_div_two (k : ℕ) :
    Integrable (fun y : ℝ => y ^ k * Real.exp (-(y ^ 2 / 2))) := by
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hpos : IntegrableOn (fun y : ℝ => y ^ k * Real.exp (-(y ^ 2 / 2))) (Set.Ioi 0) := by
    have hbase : IntegrableOn (fun y : ℝ => y ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * y ^ 2))
        (Set.Ioi 0) :=
      (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) hk_gt).integrableOn
    refine hbase.congr_fun (fun y _ => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast]
    congr 2; ring
  have hneg : IntegrableOn (fun y : ℝ => y ^ k * Real.exp (-(y ^ 2 / 2))) (Set.Iic 0) := by
    have h1 := hpos.comp_neg
    have himg : -(Set.Ioi (0 : ℝ)) = Set.Iio (0 : ℝ) := by
      ext y; simp
    rw [himg] at h1
    have h2 : IntegrableOn (fun y : ℝ => (-y) ^ k * Real.exp (-((-y) ^ 2 / 2))) (Set.Iic 0) := by
      have hIic : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := by
        ext y; simp [le_iff_lt_or_eq]
      rw [hIic]
      exact h1.union (integrableOn_singleton (x := (0 : ℝ)) (hx := by simp))
    have h3 : IntegrableOn (fun y : ℝ => (-1 : ℝ) ^ k * ((-y) ^ k * Real.exp (-((-y) ^ 2 / 2))))
        (Set.Iic 0) := h2.const_mul ((-1 : ℝ) ^ k)
    refine h3.congr_fun (fun y _ => ?_) measurableSet_Iic
    dsimp only
    rw [neg_sq, neg_eq_neg_one_mul, mul_pow]
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (y ^ k * Real.exp (-(y ^ 2 / 2))) * hsign
  have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
  rw [← integrableOn_univ, ← hunion]
  exact hneg.union hpos

private lemma integral_gaussianReal_zero_one_pow (k : ℕ) :
    Integrable (fun y : ℝ => y ^ k) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun y => gaussianPDF_lt_top)]
  have h := (integrable_pow_mul_exp_neg_sq_div_two k).const_mul ((Real.sqrt (2 * Real.pi))⁻¹)
  refine h.congr (ae_of_all _ fun y => ?_)
  dsimp only
  rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 y), gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  have harg : -(y ^ 2 / 2) = -y ^ 2 / 2 := by ring
  rw [harg]; ring

private lemma integral_gaussianReal_zero_one_cube :
    ∫ y, y ^ 3 ∂gaussianReal 0 1 = 0 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun y => gaussianPDF_lt_top)]
  have hrew : (fun y : ℝ => (gaussianPDF 0 1 y).toReal • y ^ 3) =
      fun y => (Real.sqrt (2 * Real.pi))⁻¹ * (y ^ 3 * Real.exp (-(y ^ 2 / 2))) := by
    ext y
    rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 y), gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one, smul_eq_mul]
    have harg : -(y ^ 2 / 2) = -y ^ 2 / 2 := by ring
    rw [harg]; ring
  rw [hrew, integral_const_mul]
  have hderiv : ∀ y : ℝ, HasDerivAt (fun t : ℝ => -(t ^ 2 + 2) * Real.exp (-(t ^ 2 / 2)))
      (y ^ 3 * Real.exp (-(y ^ 2 / 2))) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 + 2)) (-2 * y) y := by
      have ha : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      convert (ha.add_const 2).neg using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-y) y := by
      have ha : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      convert (ha.div_const 2).neg using 1
      ring
    convert h1.mul h2.exp using 1
    ring
  have htop : Tendsto (fun y : ℝ => -(y ^ 2 + 2) * Real.exp (-(y ^ 2 / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (2 * t + 2) * Real.exp (-t)) atTop (𝓝 0) := by
      have ha : Tendsto (fun t : ℝ => 2 * (t ^ 1 * Real.exp (-t))) atTop (𝓝 (2 * 0)) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2
      have hb : Tendsto (fun t : ℝ => 2 * Real.exp (-t)) atTop (𝓝 (2 * 0)) :=
        (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul 2
      have hab := ha.add hb
      simp only [mul_zero, add_zero] at hab
      refine hab.congr fun t => by ring
    have h2 : Tendsto (fun y : ℝ => (y ^ 2 / 2 : ℝ)) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h3 := (h1.comp h2).neg
    simp only [neg_zero] at h3
    refine h3.congr fun y => ?_
    dsimp only [Function.comp_apply]
    ring
  have hbot : Tendsto (fun y : ℝ => -(y ^ 2 + 2) * Real.exp (-(y ^ 2 / 2))) atBot (𝓝 0) := by
    have h := htop.comp tendsto_neg_atBot_atTop
    refine h.congr fun y => ?_
    dsimp only [Function.comp_apply]
    rw [neg_sq]
  have hftc : ∫ y : ℝ, y ^ 3 * Real.exp (-(y ^ 2 / 2)) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv
      (integrable_pow_mul_exp_neg_sq_div_two 3) hbot htop
  rw [hftc, mul_zero]

private lemma integral_gaussianReal_zero_one_sq :
    ∫ y, y ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))
  rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
  simp only [id_eq, integral_id_gaussianReal, NNReal.coe_one, sq, mul_zero, sub_zero] at hvar
  simpa [sq] using hvar

private lemma tendsto_cube_mul_exp_neg_sq_div_two_atTop :
    Tendsto (fun y : ℝ => y ^ 3 * Real.exp (-(y ^ 2 / 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t ^ 3 * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
  have h2 : Tendsto (fun y : ℝ => (y ^ 2 / 2 : ℝ)) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have h3 := h1.comp h2
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (by linarith)]
  dsimp only [Function.comp_apply]
  gcongr
  nlinarith

private lemma integral_gaussianReal_zero_one_fourth :
    ∫ y, y ^ 4 ∂gaussianReal 0 1 = 3 := by
  have hpdf : ∀ k : ℕ, ∫ y, y ^ k ∂gaussianReal 0 1 =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ y, y ^ k * Real.exp (-(y ^ 2 / 2)) := by
    intro k
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun y => gaussianPDF_lt_top), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 y), gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one, smul_eq_mul]
    have harg : -(y ^ 2 / 2) = -y ^ 2 / 2 := by ring
    rw [harg]; ring
  have hderiv : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t ^ 3 * Real.exp (-(t ^ 2 / 2)))
      ((3 * y ^ 2 - y ^ 4) * Real.exp (-(y ^ 2 / 2))) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * y ^ 2) y := by
      simpa using hasDerivAt_pow 3 y
    have h2 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-y) y := by
      have ha : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      convert (ha.div_const 2).neg using 1
      ring
    convert h1.mul h2.exp using 1
    ring
  have hint_deriv : Integrable (fun y : ℝ => (3 * y ^ 2 - y ^ 4) * Real.exp (-(y ^ 2 / 2))) := by
    have h := ((integrable_pow_mul_exp_neg_sq_div_two 2).const_mul 3).sub
      (integrable_pow_mul_exp_neg_sq_div_two 4)
    refine h.congr (ae_of_all _ fun y => by dsimp only [Pi.sub_apply]; ring)
  have hbot : Tendsto (fun y : ℝ => y ^ 3 * Real.exp (-(y ^ 2 / 2))) atBot (𝓝 0) := by
    have h := tendsto_cube_mul_exp_neg_sq_div_two_atTop.comp tendsto_neg_atBot_atTop
    have hneg := h.neg
    simp only [neg_zero] at hneg
    refine hneg.congr fun y => ?_
    dsimp only [Function.comp_apply]
    rw [neg_sq]; ring
  have hftc : ∫ y : ℝ, (3 * y ^ 2 - y ^ 4) * Real.exp (-(y ^ 2 / 2)) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hint_deriv hbot
      tendsto_cube_mul_exp_neg_sq_div_two_atTop
  have hrel : ∫ y : ℝ, y ^ 4 * Real.exp (-(y ^ 2 / 2)) =
      3 * ∫ y : ℝ, y ^ 2 * Real.exp (-(y ^ 2 / 2)) := by
    have hsplit : (fun y : ℝ => (3 * y ^ 2 - y ^ 4) * Real.exp (-(y ^ 2 / 2))) =
        fun y => 3 * (y ^ 2 * Real.exp (-(y ^ 2 / 2))) - y ^ 4 * Real.exp (-(y ^ 2 / 2)) := by
      ext y; ring
    rw [hsplit, integral_sub ((integrable_pow_mul_exp_neg_sq_div_two 2).const_mul 3)
      (integrable_pow_mul_exp_neg_sq_div_two 4), integral_const_mul] at hftc
    linarith
  rw [hpdf 4, hrel]
  have h2 := integral_gaussianReal_zero_one_sq
  rw [hpdf 2] at h2
  linarith

/-- With standard normal observation `Y` and target `X = Y²`, the best scalar affine predictor
is the constant `1`, whereas the conditional mean given `Y` is `Y²`. The displayed quadratic
risk identity makes the affine minimizer unique. This illustrates the need for the joint
Gaussian hypothesis in `affineMinimumMeanSquareError`. -/
public theorem gaussianSquareAffineCounterexample :
    let μ := gaussianReal 0 1
    let Y : ℝ → ℝ := id
    let X : ℝ → ℝ := fun y => y ^ 2
    (∀ a b : ℝ, (∫ y, (X y - (a * Y y + b)) ^ 2 ∂μ) = 2 + a ^ 2 + (b - 1) ^ 2) ∧
    (condExp (MeasurableSpace.comap Y inferInstance) μ X =ᵐ[μ] X) ∧
    ¬ (X =ᵐ[μ] fun _ => (1 : ℝ)) := by
  dsimp only
  have h0 : ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 = 1 := by simp
  have h1 : ∫ y : ℝ, y ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have h2 : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 = 1 := integral_gaussianReal_zero_one_sq
  have h3 : ∫ y : ℝ, y ^ 3 ∂gaussianReal 0 1 = 0 := integral_gaussianReal_zero_one_cube
  have h4 : ∫ y : ℝ, y ^ 4 ∂gaussianReal 0 1 = 3 := integral_gaussianReal_zero_one_fourth
  have hint : ∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) (gaussianReal 0 1) :=
    integral_gaussianReal_zero_one_pow
  have hquad : ∀ a b : ℝ,
      (∫ y, (y ^ 2 - (a * id y + b)) ^ 2 ∂gaussianReal 0 1) = 2 + a ^ 2 + (b - 1) ^ 2 := by
    intro a b
    have hexp : ∀ y : ℝ, (y ^ 2 - (a * id y + b)) ^ 2 =
        (((y ^ 4 + (-2 * a) * y ^ 3) + (a ^ 2 - 2 * b) * y ^ 2) + (2 * a * b) * y) +
          b ^ 2 * 1 := by
      intro y; simp only [id_eq]; ring
    simp_rw [hexp]
    have i4 : Integrable (fun y : ℝ => y ^ 4) (gaussianReal 0 1) := hint 4
    have i3 : Integrable (fun y : ℝ => (-2 * a) * y ^ 3) (gaussianReal 0 1) :=
      (hint 3).const_mul (-2 * a)
    have i2 : Integrable (fun y : ℝ => (a ^ 2 - 2 * b) * y ^ 2) (gaussianReal 0 1) :=
      (hint 2).const_mul (a ^ 2 - 2 * b)
    have i1 : Integrable (fun y : ℝ => (2 * a * b) * y) (gaussianReal 0 1) := by
      have h := (hint 1).const_mul (2 * a * b)
      simpa only [pow_one] using h
    have i0 : Integrable (fun _ : ℝ => b ^ 2 * (1 : ℝ)) (gaussianReal 0 1) := integrable_const _
    have i43 : Integrable (fun y : ℝ => y ^ 4 + (-2 * a) * y ^ 3) (gaussianReal 0 1) := i4.add i3
    have i432 : Integrable (fun y : ℝ => (y ^ 4 + (-2 * a) * y ^ 3) +
        (a ^ 2 - 2 * b) * y ^ 2) (gaussianReal 0 1) := i43.add i2
    have i4321 : Integrable (fun y : ℝ => ((y ^ 4 + (-2 * a) * y ^ 3) +
        (a ^ 2 - 2 * b) * y ^ 2) + (2 * a * b) * y) (gaussianReal 0 1) := i432.add i1
    rw [integral_add i4321 i0, integral_add i432 i1, integral_add i43 i2, integral_add i4 i3,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      h4, h3, h2, h1, h0]
    ring
  refine ⟨hquad, ?_, ?_⟩
  · have hsm : StronglyMeasurable[MeasurableSpace.comap (id : ℝ → ℝ) inferInstance]
        (fun y : ℝ => y ^ 2) := by
      rw [MeasurableSpace.comap_id]
      exact (measurable_id.pow_const 2).stronglyMeasurable
    exact Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable measurable_id.comap_le hsm (hint 2))
  · intro hae
    have h01 := hquad 0 1
    have hzero : ∫ y, (y ^ 2 - (0 * id y + 1)) ^ 2 ∂gaussianReal 0 1 = 0 := by
      have hsub : (fun y : ℝ => (y ^ 2 - (0 * id y + 1)) ^ 2) =ᵐ[gaussianReal 0 1]
          fun _ => (0 : ℝ) := by
        filter_upwards [hae] with y hy
        rw [hy]; ring
      rw [integral_congr_ae hsub, integral_zero]
    rw [hzero] at h01
    norm_num at h01

end WantedExt.Probability.AffineMinimumMeanSquareError
