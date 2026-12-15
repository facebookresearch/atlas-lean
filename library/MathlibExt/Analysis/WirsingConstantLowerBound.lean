/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.WirsingConstantUpperBound
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.InnerProductSpace.SelfAdjointPositiveSpectrum
import MathlibExt.Analysis.InnerProductSpace.WeakSequentialCompactness

/-!
# The Mayer–Roepstorff lower bound for the Wirsing constant

Use the symmetric cosine kernel on four-dimensional Euclidean space with measure
`π⁻² ∑ n ≥ 1, exp (-n * ‖x‖²) dx`. On radial Gaussians `eₐ(x) = exp (-a * ‖x‖²)`,
subtracting two neighboring parameters cancels the tail of the measure: the kernel operator
sends `eₐ - eₐ₊₁` to the Gaussian with parameter `1 / (1 + a)`, scaled by `(1 + a)⁻²`.
Both the Gram and the operator matrix of Gaussian differences have rational entries at rational
parameters. A 32-term test vector makes the quadratic form of `K + 0.30366299 I` negative.

Compactness gives an eigenvector of the compression to the closed span of the radial Gaussians.
Pairing it with `eₐ` gives a holomorphic transform on the right half-plane. The one-step relation
extends this transform to the Mayer disk; telescoping recovers the defining eigenvalue equation.
-/

namespace MathlibExt.Analysis.WirsingConstantWanted

open MathlibExt.Analysis.WirsingConstant
open MathlibExt.Analysis.InnerProductSpace.SelfAdjointPositiveSpectrum
open MeasureTheory Filter Topology
open scoped _root_.InnerProductSpace

private abbrev cutoff : ℚ := 30366299 / 100000000

-- A negative value of K + cI cannot occur when its spectrum is nonnegative.
private theorem exists_eigenvalue_below {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] {K : H →L[ℝ] H}
    (hK : IsSelfAdjoint K) (hc : IsCompactOperator K) {c : ℝ} (hc₀ : 0 < c)
    {v : H} (hv : K.reApplyInnerSelf v + c * ‖v‖ ^ 2 < 0) :
    ∃ l : ℝ, l < -c ∧ Module.End.HasEigenvalue K.toLinearMap l := by
  let S := algebraMap ℝ (H →L[ℝ] H) c + K
  have hS : IsSelfAdjoint S := (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all c)).add hK
  have hneg : ¬ ∀ μ ∈ spectrum ℝ S, 0 ≤ RCLike.re μ := by
    intro hp
    have h := (positive_iff_spectrum_nonneg S hS).2 hp v
    have hform : S.reApplyInnerSelf v = c * ‖v‖ ^ 2 + K.reApplyInnerSelf v := by
      simp [S, ContinuousLinearMap.reApplyInnerSelf_apply, ContinuousLinearMap.algebraMap_apply,
        inner_add_left, real_inner_smul_left]
    rw [hform] at h
    linarith
  push Not at hneg
  obtain ⟨μ, hμ, hμneg⟩ := hneg
  change μ < 0 at hμneg
  have hspec : μ - c ∈ spectrum ℝ K := by
    rw [spectrum.mem_iff] at hμ ⊢
    rwa [map_sub, sub_sub]
  exact ⟨μ - c, by linarith, (hc.hasEigenvalue_iff_mem_spectrum (by linarith : μ - c ≠ 0)).2 hspec⟩

private theorem lower_of_negative_holomorphic {l : ℝ} (hl : IsHolomorphicEigenvalue (l : ℂ))
    (hlc : l < -(30366299 / 100000000 : ℝ)) :
    (30366299 / 100000000 : ℝ) ≤ wirsingConstant := by
  have hl₀ : l < 0 := by linarith
  have hl₁ : (l : ℂ) ≠ 1 := by exact_mod_cast (by linarith : l ≠ 1)
  have h : ‖(l : ℂ)‖ ≤ wirsingConstant :=
    le_csSup bddAbove_norm_isHolomorphicEigenvalue ⟨l, hl, hl₁, rfl⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hl₀] at h
  linarith

private abbrev R4 := EuclideanSpace ℝ (Fin 4)

-- In radial dimension four the Gaussian characteristic function has an integral power, so its
-- Fourier transform gives one inverse branch of the transfer operator without a Bessel series.
private theorem gaussian_branch (w : ℂ) (hw : 0 < w.re) (y : R4) :
    ∫ x : R4, Complex.exp (-w * ‖x‖ ^ 2 + (2 * Complex.I) * inner ℝ y x) =
      (Real.pi : ℂ) ^ 2 / w ^ 2 * Complex.exp (-(‖y‖ ^ 2 : ℂ) / w) := by
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hw]
  norm_num [Complex.I_sq, mul_pow, div_pow]
  ring_nf
  simp

private theorem gaussian_integrable (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : R4 => Real.exp (-a * ‖x‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (a : ℂ)) ha 0 (0 : R4)).norm
  refine h.congr (ae_of_all _ fun x => ?_)
  simp [Complex.norm_exp, ← Complex.ofReal_pow]

private theorem gaussian_volume (a : ℝ) (ha : 0 < a) :
    ∫ x : R4, Real.exp (-a * ‖x‖ ^ 2) = Real.pi ^ 2 / a ^ 2 := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ha]
  norm_num [finrank_euclideanSpace, div_pow]

private theorem lp_sq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, sq]

-- On a finite measure space, uniformly bounded Hilbert-space evaluation vectors give a
-- compact operator: weak convergence implies pointwise convergence, then convergence in L².
private theorem evaluation_compact {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (A : H →L[ℝ] Lp ℝ 2 μ) (F : X → H) {B : ℝ} (hB : ∀ x, ‖F x‖ ≤ B)
    (hA : ∀ v, A v =ᵐ[μ] fun x => inner ℝ v (F x)) : IsCompactOperator A := by
  classical
  let D := Metric.closedBall (0 : H) 1
  have hc : IsCompact (A '' D) := by
    rw [isCompact_iff_isSeqCompact]
    intro g hg
    choose f hf hgf using hg
    have hfn (n : ℕ) : ‖f n‖ ≤ 1 := mem_closedBall_zero_iff.mp (hf n)
    obtain ⟨φ, hφ, v, hv, hw⟩ := WeakSequentialCompactness.exists_subseq_tendsto_inner
      (𝕜 := ℝ) f hfn
    refine ⟨A v, ⟨v, mem_closedBall_zero_iff.mpr hv, rfl⟩, φ, hφ, ?_⟩
    have hdiff (n : ℕ) : g (φ n) - A v =ᵐ[μ] fun x => inner ℝ (f (φ n) - v) (F x) := by
      rw [← hgf, ← map_sub]
      exact hA _
    have hb (n : ℕ) (x : X) : |inner ℝ (f (φ n) - v) (F x)| ≤ 2 * B := by
      calc _ ≤ ‖f (φ n) - v‖ * ‖F x‖ := by
             simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) (f (φ n) - v) (F x))
           _ ≤ 2 * B := mul_le_mul ((norm_sub_le _ _).trans (by linarith [hfn (φ n)]))
             (hB x) (norm_nonneg _) (by norm_num)
    have hlim : Tendsto (fun n => ∫ x, ((g (φ n) - A v : Lp ℝ 2 μ) x) ^ 2 ∂μ)
        atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => (2 * B) ^ 2)
      · intro n
        exact (Lp.aestronglyMeasurable _).pow 2
      · exact integrable_const _
      · intro n
        filter_upwards [hdiff n] with x hx
        rw [hx, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb n x) 2
      · filter_upwards [ae_all_iff.2 hdiff] with x hx
        simp_rw [hx, inner_sub_left]
        simpa using (((hw (F x)).sub_const (inner ℝ v (F x))).pow 2)
    simp_rw [← lp_sq_integral, integral_zero] at hlim
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hlim)
  apply (isCompactOperator_iff_isCompact_closure_image_ball A.toLinearMap one_pos).2
  exact hc.of_isClosed_subset isClosed_closure (closure_minimal
    (Set.image_mono Metric.ball_subset_closedBall) hc.isClosed)

private noncomputable def layer (n : ℕ) : Measure R4 := volume.withDensity fun x =>
  ENNReal.ofReal (Real.exp (-((n : ℝ) + 1) * ‖x‖ ^ 2) / Real.pi ^ 2)

private noncomputable def radialMeasure : Measure R4 := Measure.sum layer

private theorem layer_mass (n : ℕ) : layer n Set.univ = ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
  rw [layer, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div, gaussian_volume _ (by positivity)]
    congr 1
    field_simp [Real.pi_ne_zero]
  · exact (gaussian_integrable _ (by positivity)).div_const _
  · exact ae_of_all _ fun _ => by positivity

private noncomputable instance radialMeasureFinite : IsFiniteMeasure radialMeasure := by
  constructor
  rw [radialMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [layer_mass]
  have hs : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    simpa using (summable_nat_add_iff 1).2 ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  exact ENNReal.ofReal_lt_top


private noncomputable abbrev Hilb := Lp ℝ 2 radialMeasure

private noncomputable def kernel (x y : R4) := Real.cos (2 * inner ℝ x y)

private theorem kernel_bound (x y : R4) : ‖kernel x y‖ ≤ 1 := Real.abs_cos_le_one _

private theorem row_mem (x : R4) : MemLp (kernel x) 2 radialMeasure := by
  apply MemLp.of_bound (C := 1) (by unfold kernel; fun_prop)
  exact ae_of_all _ (kernel_bound x)

private noncomputable def row (x : R4) : Hilb := (row_mem x).toLp _

private theorem row_ae (x : R4) : row x =ᵐ[radialMeasure] kernel x := (row_mem x).coeFn_toLp

private noncomputable def unitMass : Hilb := (memLp_const (1 : ℝ)).toLp _

private theorem unitMass_ae : unitMass =ᵐ[radialMeasure] (fun _ => (1 : ℝ)) :=
  (memLp_const (μ := radialMeasure) (p := 2) (1 : ℝ)).coeFn_toLp

private theorem row_norm (x : R4) : ‖row x‖ ≤ ‖unitMass‖ := by
  have h : ‖row x‖ ≤ 1 * ‖unitMass‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [row_ae x, unitMass_ae] with y hy h1
    simpa [hy, h1] using kernel_bound x y
  simpa using h

private theorem eval_integral (v : Hilb) (x : R4) : inner ℝ v (row x) =
    ∫ y, kernel x y * v y ∂radialMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [row_ae x] with y hy
  simp [hy, RCLike.inner_apply]

private theorem eval_mem (v : Hilb) : MemLp (fun x => inner ℝ v (row x)) 2 radialMeasure := by
  apply MemLp.of_bound (C := ‖v‖ * ‖unitMass‖)
  · simp_rw [eval_integral]
    have hm : AEStronglyMeasurable (fun p : R4 × R4 => kernel p.1 p.2)
        (radialMeasure.prod radialMeasure) := by unfold kernel; fun_prop
    exact (hm.mul (Lp.aestronglyMeasurable v).comp_snd).integral_prod_right'
  · exact ae_of_all _ fun x => (norm_inner_le_norm (𝕜 := ℝ) v (row x)).trans
      (mul_le_mul_of_nonneg_left (row_norm x) (norm_nonneg _))

private noncomputable def kernelLinear : Hilb →ₗ[ℝ] Hilb where
  toFun v := (eval_mem v).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact ae_of_all _ fun _ => inner_add_left _ _ _
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact ae_of_all _ fun _ => real_inner_smul_left _ _ _

private theorem kernelLinear_ae (f : Hilb) : kernelLinear f =ᵐ[radialMeasure]
    fun x => inner ℝ f (row x) := (eval_mem f).coeFn_toLp

private noncomputable def transfer : Hilb →L[ℝ] Hilb :=
  kernelLinear.mkContinuous (‖unitMass‖ ^ 2) (by
    intro v
    have h : ‖kernelLinear v‖ ≤ (‖v‖ * ‖unitMass‖) * ‖unitMass‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [kernelLinear_ae v, unitMass_ae] with x hx h1
      rw [hx, h1, norm_one, mul_one]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (row_norm x) (norm_nonneg _))
    nlinarith only [h])

private theorem transfer_compact : IsCompactOperator transfer :=
  evaluation_compact transfer row row_norm kernelLinear_ae

private theorem transfer_ae (f : Hilb) : transfer f =ᵐ[radialMeasure]
    fun x => ∫ y, kernel x y * f y ∂radialMeasure := by
  simp only [← eval_integral]
  exact kernelLinear_ae f

private theorem kernel_pair (f g : Hilb) : inner ℝ (transfer f) g =
    ∫ x, ∫ y, g x * (kernel x y * f y) ∂radialMeasure ∂radialMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [transfer_ae f] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx, integral_const_mul]

private theorem u_int (u : Hilb) : Integrable (fun x => u x) radialMeasure :=
  (Lp.memLp u).integrable (by norm_num)

private theorem transfer_selfAdjoint : IsSelfAdjoint transfer := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℝ (transfer f) g = inner ℝ f (transfer g)
  rw [real_inner_comm (transfer g) f, kernel_pair, kernel_pair]
  have hF : Integrable (fun p : R4 × R4 => g p.1 * (kernel p.1 p.2 * f p.2))
      (radialMeasure.prod radialMeasure) := by
    apply ((u_int g).mul_prod (u_int f)).mono
    · have hm : AEStronglyMeasurable (fun p : R4 × R4 => kernel p.1 p.2)
          (radialMeasure.prod radialMeasure) := by unfold kernel; fun_prop
      exact (Lp.aestronglyMeasurable g).comp_fst.mul (hm.mul (Lp.aestronglyMeasurable f).comp_snd)
    · refine ae_of_all _ fun p => ?_
      simp only [norm_mul]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) (kernel_bound _ _)
  rw [integral_integral_swap hF]
  congr 1
  funext y
  congr 1
  funext x
  unfold kernel
  rw [real_inner_comm x y]
  ring

private noncomputable def rad (a : ℝ) (x : R4) := Real.exp (-a * ‖x‖ ^ 2)

private theorem rad_mul (a b : ℝ) (x : R4) : rad a x * rad b x = rad (a + b) x := by
  unfold rad
  rw [← Real.exp_add]
  congr 1
  ring

private theorem rad_bound {a : ℝ} (ha : 0 ≤ a) (x : R4) : ‖rad a x‖ ≤ 1 := by
  rw [rad, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _)

private theorem rad_mem {a : ℝ} (ha : 0 ≤ a) : MemLp (rad a) 2 radialMeasure :=
  MemLp.of_bound (by unfold rad; fun_prop) 1 (ae_of_all _ (rad_bound ha))

private noncomputable def atom (a : ℝ) (ha : 0 ≤ a) : Hilb := (rad_mem ha).toLp _

private noncomputable def delta (a : ℝ) (ha : 0 ≤ a) : Hilb :=
  atom a ha - atom (a + 1) (by linarith)

private theorem delta_ae {a : ℝ} (ha : 0 ≤ a) : delta a ha =ᵐ[radialMeasure]
    fun x => rad a x - rad (a + 1) x := by
  exact (Lp.coeFn_sub _ _).trans ((rad_mem ha).coeFn_toLp.sub (rad_mem (by linarith)).coeFn_toLp)

private theorem layer_integral (n : ℕ) (f : R4 → ℝ) :
    ∫ x, f x ∂layer n = (∫ x, f x * rad ((n : ℝ) + 1) x) / Real.pi ^ 2 := by
  let d (x : R4) := rad ((n : ℝ) + 1) x / Real.pi ^ 2
  change ∫ x, f x ∂(volume.withDensity fun x => ((d x).toNNReal : ENNReal)) = _
  rw [integral_withDensity_eq_integral_smul (by dsimp [d, rad]; fun_prop), ← integral_div]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (d x).toNNReal • f x = f x * rad ((n : ℝ) + 1) x / Real.pi ^ 2
  rw [NNReal.smul_def, Real.coe_toNNReal _ (by dsimp [d, rad]; positivity), smul_eq_mul]
  dsimp only [d]
  ring

-- Subtracting neighboring Gaussian test functions cancels the infinite tail of the measure.
private theorem delta_integral {a : ℝ} (ha : 0 ≤ a) (f : R4 → ℝ) (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) :
    ∫ x, f x * (rad a x - rad (a + 1) x) ∂radialMeasure =
      (∫ x, f x * rad (a + 1) x) / Real.pi ^ 2 := by
  have hi (b : ℝ) (hb' : 0 ≤ b) : Integrable (fun x => f x * rad b x) radialMeasure := by
    apply Integrable.of_bound (C := B) (hf.mul (by unfold rad; fun_prop)).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    change ‖f x * rad b x‖ ≤ B
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (rad_bound hb' x)).trans (hb x)
  let t (n : ℕ) := ∫ x, f x * rad a x ∂layer n
  have hs := hasSum_integral_measure (μ := layer) (hi a ha)
  have hs' := hasSum_integral_measure (μ := layer) (hi (a + 1) (by linarith))
  have tail (n : ℕ) : (∫ x, f x * rad (a + 1) x ∂layer n) = t (n + 1) := by
    simp only [t, layer_integral, mul_assoc, rad_mul, Nat.cast_add, Nat.cast_one]
    congr 2
    funext x
    rw [show a + 1 + ((n : ℝ) + 1) = a + ((n : ℝ) + 1 + 1) by ring]
  simp_rw [tail] at hs'
  change HasSum t (∫ x, f x * rad a x ∂radialMeasure) at hs
  change HasSum (fun n => t (n + 1)) (∫ x, f x * rad (a + 1) x ∂radialMeasure) at hs'
  have h := hs.summable.tsum_eq_zero_add
  rw [hs.tsum_eq, hs'.tsum_eq] at h
  simp_rw [mul_sub]
  rw [integral_sub (hi _ ha) (hi _ (by linarith))]
  have ht : t 0 = (∫ x, f x * rad (a + 1) x) / Real.pi ^ 2 := by
    simp [t, layer_integral, mul_assoc, rad_mul]
  linarith

private theorem atom_delta {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    inner ℝ (atom b hb) (delta a ha) = 1 / (1 + a + b) ^ 2 := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, rad b x * (rad a x - rad (a + 1) x) ∂radialMeasure := by
      apply integral_congr_ae
      filter_upwards [(rad_mem hb).coeFn_toLp, delta_ae ha] with x hx hy
      change inner ℝ ((rad_mem hb).toLp _ x) (delta a ha x) = _
      simp [hx, hy, RCLike.inner_apply, mul_comm]
    _ = _ := by
      rw [delta_integral ha (rad b) (by unfold rad; fun_prop) (rad_bound hb)]
      simp_rw [rad_mul]
      rw [show (∫ x, rad (b + (a + 1)) x) = _ from gaussian_volume _ (by linarith)]
      field_simp [Real.pi_ne_zero]
      ring

private theorem gaussian_cosine {b : ℝ} (hb : 0 < b) (y : R4) :
    ∫ x, kernel y x * rad b x = (Real.pi ^ 2 / b ^ 2) * rad (1 / b) y := by
  let g (x : R4) := Complex.exp (-(b : ℂ) * ‖x‖ ^ 2 + (2 * Complex.I) * inner ℝ y x)
  have hi : Integrable g :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (b : ℂ)) hb _ _
  calc
    _ = ∫ x, Complex.reCLM (g x) := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      simp [g, kernel, rad, Complex.exp_re, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow,
        mul_comm]
    _ = _ := by
      rw [Complex.reCLM.integral_comp_comm hi, show (∫ x, g x) = _ from gaussian_branch _ hb y]
      rw [show -(‖y‖ ^ 2 : ℂ) / (b : ℂ) = ((-(1 / b) * ‖y‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
      change ((Real.pi : ℂ) ^ 2 / (b : ℂ) ^ 2 * ((rad (1 / b) y : ℝ) : ℂ)).re = _
      norm_cast

private theorem transfer_delta {a : ℝ} (ha : 0 ≤ a) : transfer (delta a ha) =
    (1 / (1 + a) ^ 2) • atom (1 / (1 + a)) (by positivity) := by
  apply Lp.ext
  filter_upwards [transfer_ae (delta a ha), Lp.coeFn_smul (1 / (1 + a) ^ 2)
    (atom (1 / (1 + a)) (by positivity)), (rad_mem (a := 1 / (1 + a)) (by positivity)).coeFn_toLp]
    with x hx hy hz
  rw [hx, hy]
  change (∫ y, kernel x y * delta a ha y ∂radialMeasure) =
    (1 / (1 + a) ^ 2) * (rad_mem (a := 1 / (1 + a)) (by positivity)).toLp _ x
  rw [hz]
  calc
    _ = ∫ y, kernel x y * (rad a y - rad (a + 1) y) ∂radialMeasure := by
      apply integral_congr_ae
      filter_upwards [delta_ae ha] with y hy'
      rw [hy']
    _ = _ := by
      rw [delta_integral ha (kernel x) (by unfold kernel; fun_prop) (kernel_bound x),
        gaussian_cosine (by linarith), add_comm a 1]
      field_simp [Real.pi_ne_zero]

-- Pairing the first differences makes both matrices rational: the measure's Gaussian layers
-- telescope in the shift parameter. The last twenty-five parameters are successive powers of two.
private def trial : List (ℕ × ℤ) :=
  (List.range 7 ++ (List.range 25).map (fun k => 8 * 2 ^ k)).zip
    [-54034579, -366701065, 7857230, -13043446, -1269406858, -42241651, 2145766709,
     -566383771, 745202621, 1393415696, 2801245917, 5596480766, 11198192947, 22389250721,
     44791571305, 89552798820, 179192466315, 358091411031, 717287810859, 1430159233564,
     2878504887771, 5681063909356, 11681213396916, 22019174045363, 49687596120054,
     75723928223031, 249372394647554, 103304413799827, 1718105009028190, -1689407903380314,
     10000000000000000, 1260888413752208]

private def shiftEntry (i j : ℕ) : ℚ :=
  let x := (i : ℚ) / 8
  let y := (j : ℚ) / 8
  1 / (1 + (1 + x) * (1 + y)) ^ 2 + cutoff * (1 / (1 + x + y) ^ 2 - 1 / (2 + x + y) ^ 2)

private def upEntry (p t : ℕ × ℤ) : ℤ := ⌈(p.2 : ℚ) * t.2 * shiftEntry p.1 t.1⌉

-- Rounding each term upwards keeps the denominators small and gives an upper bound.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 2500000 in
-- Kernel reduction evaluates and rounds all 1,024 rational matrix entries.
private theorem rounded_test :
    (trial.map fun p => (trial.map (upEntry p)).sum).sum = -47505303 := by decide +kernel

private noncomputable def baseVec (i : ℕ) := delta (i / 8) (by positivity)

private noncomputable def vector (L : List (ℕ × ℤ)) : Hilb :=
  (L.map fun p => (p.2 : ℝ) • baseVec p.1).sum

private noncomputable def form (v w : Hilb) := inner ℝ (transfer v) w + (cutoff : ℝ) * inner ℝ v w

private theorem form_entry (i j : ℕ) : form (baseVec i) (baseVec j) = (shiftEntry i j : ℝ) := by
  let x : ℝ := i / 8
  let y : ℝ := j / 8
  have hx : 0 ≤ x := by positivity
  have hy : 0 ≤ y := by positivity
  change inner ℝ (transfer (delta x hx)) (delta y hy) +
    (cutoff : ℝ) * inner ℝ (delta x hx) (delta y hy) = _
  rw [transfer_delta, real_inner_smul_left, atom_delta]
  conv_lhs => enter [2, 2, 2]; unfold delta
  rw [inner_sub_left, atom_delta, atom_delta]
  push_cast [shiftEntry]
  dsimp only [x, y] at *
  field_simp
  ring

private theorem form_right (x : Hilb) (L : List (ℕ × ℤ)) : form x (vector L) =
    (L.map fun p => (p.2 : ℝ) * form x (baseVec p.1)).sum := by
  induction L with
  | nil => simp [form, vector]
  | cons p L ih =>
    change form x ((p.2 : ℝ) • baseVec p.1 + vector L) = _
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    simp only [form, inner_add_right, real_inner_smul_right]
    ring

private theorem form_left (L : List (ℕ × ℤ)) (x : Hilb) : form (vector L) x =
    (L.map fun p => (p.2 : ℝ) * form (baseVec p.1) x).sum := by
  induction L with
  | nil => simp [form, vector]
  | cons p L ih =>
    change form ((p.2 : ℝ) • baseVec p.1 + vector L) x = _
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    simp only [form, map_add, map_smul, inner_add_left, real_inner_smul_left]
    ring

private theorem trial_negative : form (vector trial) (vector trial) < 0 := by
  rw [form_left]
  simp_rw [form_right, form_entry, ← List.sum_map_mul_left]
  have hbound : (trial.map (fun p => (trial.map fun t => (p.2 : ℝ) *
      ((t.2 : ℝ) * (shiftEntry p.1 t.1 : ℝ))).sum)).sum ≤
      (trial.map (fun p => (trial.map fun t => (upEntry p t : ℝ)).sum)).sum := by
    apply List.sum_le_sum
    intro p _
    apply List.sum_le_sum
    intro t _
    rw [← mul_assoc]
    have hq : (p.2 : ℚ) * t.2 * shiftEntry p.1 t.1 ≤ (upEntry p t : ℚ) := Int.le_ceil _
    exact_mod_cast hq
  refine hbound.trans_lt ?_
  have hnum : ((trial.map fun p => (trial.map (upEntry p)).sum).sum : ℤ) < 0 := by
    rw [rounded_test]
    decide
  have hcast : (((trial.map fun p => (trial.map (upEntry p)).sum).sum : ℤ) : ℝ) < 0 := by
    exact_mod_cast hnum
  simpa only [Int.cast_list_sum, List.map_map, Function.comp_def] using hcast

private noncomputable def radial : Submodule ℝ Hilb :=
  (Submodule.span ℝ (Set.range (fun a : NNReal => atom a a.2))).topologicalClosure

private theorem atom_mem {a : ℝ} (ha : 0 ≤ a) : atom a ha ∈ radial :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)

private theorem vector_mem (L : List (ℕ × ℤ)) : vector L ∈ radial := by
  induction L with
  | nil => exact radial.zero_mem
  | cons p L ih =>
    exact radial.add_mem (radial.smul_mem _ (radial.sub_mem (atom_mem _) (atom_mem _))) ih

private theorem radial_spectral_witness :
    ∃ l : ℝ, l < -(cutoff : ℝ) ∧ ∃ u : Hilb, u ≠ 0 ∧ u ∈ radial ∧ ∀ a : ℝ, ∀ ha : 0 ≤ a,
      l * (inner ℝ u (atom a ha) - inner ℝ u (atom (a + 1) (by linarith))) =
        (1 / (1 + a) ^ 2) * inner ℝ u (atom (1 / (1 + a)) (by positivity)) := by
  let : CompleteSpace radial := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let P := radial.starProjection
  let K := P ∘L (transfer ∘L P)
  have hPK (v : Hilb) (hv : v ∈ radial) : P v = v := radial.starProjection_eq_self_iff.mpr hv
  have hPs : P.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_starProjection radial)
  have hK : IsSelfAdjoint K := transfer_selfAdjoint.conj_starProjection radial
  have hc : IsCompactOperator K := (transfer_compact.comp_clm P).clm_comp P
  let w := vector trial
  have hw : w ≠ 0 := by
    intro h
    have hn : form w w < 0 := trial_negative
    simp [h, form] at hn
  let := nontrivial_of_ne _ _ hw
  have hpair (v z : Hilb) (hv : v ∈ radial) (hz : z ∈ radial) :
      inner ℝ (K v) z = inner ℝ (transfer v) z := by
    change inner ℝ (P (transfer (P v))) z = _
    rw [hPK v hv,
      show inner ℝ (P (transfer v)) z = inner ℝ (transfer v) (P z) from hPs _ _, hPK z hz]
  have hwneg : K.reApplyInnerSelf w + (cutoff : ℝ) * ‖w‖ ^ 2 < 0 := by
    change inner ℝ (K w) w + (cutoff : ℝ) * ‖w‖ ^ 2 < 0
    rw [hpair _ _ (vector_mem _) (vector_mem _), ← real_inner_self_eq_norm_sq]
    exact trial_negative
  obtain ⟨l, hl, he⟩ := exists_eigenvalue_below hK hc (by norm_num [cutoff]) hwneg
  obtain ⟨u, hu, hn⟩ := he.exists_hasEigenvector
  have heq : K u = l • u := Module.End.mem_eigenspace_iff.mp hu
  have hl₀ : l ≠ 0 := by
    have : (0 : ℝ) < (cutoff : ℝ) := by norm_num [cutoff]
    linarith
  have hmem : u ∈ radial := by
    have hm : l • u ∈ radial := by
      rw [← heq]
      exact radial.starProjection_apply_mem _
    simpa [smul_smul, hl₀] using radial.smul_mem l⁻¹ hm
  refine ⟨l, hl, u, hn, hmem, fun a ha => ?_⟩
  have hr := hpair u (delta a ha) hmem (radial.sub_mem (atom_mem _) (atom_mem _))
  have hs :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp transfer_selfAdjoint u (delta a ha)
  change inner ℝ (transfer u) (delta a ha) = inner ℝ u (transfer (delta a ha)) at hs
  rw [← hr, heq, real_inner_smul_left, transfer_delta, real_inner_smul_right] at hs
  simpa only [delta, inner_sub_right] using hs

private abbrev half := {z : ℂ | 0 < z.re}

private noncomputable def expRad (z : ℂ) (x : R4) := Complex.exp (-z * (‖x‖ ^ 2 : ℝ))

private theorem norm_expRad (z : ℂ) (x : R4) : ‖expRad z x‖ = rad z.re x := by
  unfold expRad rad
  rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]

private noncomputable def transform (u : Hilb) (z : ℂ) :=
  ∫ x, expRad z x * (u x : ℂ) ∂radialMeasure

private theorem integrand_meas (u : Hilb) (s : ℂ) : AEStronglyMeasurable
    (fun x => expRad s x * (u x : ℂ)) radialMeasure :=
  (show Continuous (expRad s) by unfold expRad; fun_prop).aestronglyMeasurable.mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))

private theorem integrand_le (u : Hilb) {s : ℂ} (hs : 0 ≤ s.re) (x : R4) :
    ‖expRad s x * (u x : ℂ)‖ ≤ ‖u x‖ := by
  rw [norm_mul, Complex.norm_real]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [norm_expRad]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sq_nonneg _))

private theorem transform_real (u : Hilb) {a : ℝ} (ha : 0 ≤ a) :
    transform u a = (inner ℝ u (atom a ha) : ℂ) := by
  rw [L2.inner_def]
  have hr : (∫ x, inner ℝ (u x) (atom a ha x) ∂radialMeasure) =
      ∫ x, rad a x * u x ∂radialMeasure := by
    apply integral_congr_ae
    filter_upwards [(rad_mem ha).coeFn_toLp] with x hx
    change inner ℝ (u x) ((rad_mem ha).toLp _ x) = _
    simp [hx, RCLike.inner_apply]
  rw [hr]
  have hi : Integrable (fun x => rad a x * u x) radialMeasure :=
    memLp_one_iff_integrable.mp ((rad_mem ha).fun_mul (Lp.memLp u))
  calc
    _ = ∫ x, Complex.ofRealCLM (rad a x * u x) ∂radialMeasure := by
      unfold transform
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change expRad (a : ℂ) x * (u x : ℂ) = ((rad a x * u x : ℝ) : ℂ)
      simp [expRad, rad, Complex.ofReal_exp]
    _ = _ := Complex.ofRealCLM.integral_comp_comm hi

private theorem transform_hol (u : Hilb) : DifferentiableOn ℂ (transform u) half := by
  intro z hz
  change 0 < z.re at hz
  let d := z.re / 2
  have hd : 0 < d := half_pos hz
  have hball (w : ℂ) (hw : w ∈ Metric.ball z d) : d < w.re := by
    have h := Complex.abs_re_le_norm (w - z)
    rw [Complex.sub_re] at h
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h' := (abs_lt.mp (h.trans_lt hw)).1
    dsimp [d] at *
    linarith
  have hm : AEStronglyMeasurable (fun x : R4 => -(‖x‖ ^ 2 : ℝ) * expRad z x * (u x : ℂ))
      radialMeasure := by
    apply AEStronglyMeasurable.mul _ (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u))
    apply Continuous.aestronglyMeasurable
    unfold expRad
    fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := radialMeasure) (F := fun w x => expRad w x * (u x : ℂ))
    (F' := fun w x => -(‖x‖ ^ 2 : ℝ) * expRad w x * (u x : ℂ))
    (bound := fun x => d⁻¹ * ‖u x‖) (Metric.ball_mem_nhds z hd)
    (Eventually.of_forall (integrand_meas u))
    ((u_int u).norm.mono' (integrand_meas u z) (ae_of_all _ (integrand_le u hz.le))) hm
    ?_ ((u_int u).norm.const_mul _) ?_
  · exact h.2.differentiableAt.differentiableWithinAt
  · apply ae_of_all
    intro x w hw
    simp only [norm_mul, Complex.norm_real, norm_neg, norm_expRad,
      Real.norm_of_nonneg (sq_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hww := (hball w hw).le
    have hexp : d * ‖x‖ ^ 2 ≤ Real.exp (w.re * ‖x‖ ^ 2) :=
      (mul_le_mul_of_nonneg_right hww (sq_nonneg _)).trans
        (by linarith [Real.add_one_le_exp (w.re * ‖x‖ ^ 2)])
    rw [rad, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc ‖x‖ ^ 2 = d⁻¹ * (d * ‖x‖ ^ 2) := by field_simp [hd.ne']
         _ ≤ _ := mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hd.le)
  · apply ae_of_all
    intro x w _
    have hder := ((((hasDerivAt_id w).neg.mul_const ((‖x‖ ^ 2 : ℝ) : ℂ)).cexp).mul_const (u x : ℂ))
    convert hder using 1 <;> simp [expRad, mul_comm]

private theorem pos_zero {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h half)
    (hz : ∀ t : ℝ, 1 < t → t < 2 → h t = 0) : Set.EqOn h 0 half := by
  have hopen : IsOpen half := isOpen_lt continuous_const Complex.continuous_re
  apply (hh.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_mem_closure
    (z₀ := (1 : ℂ))
    (convex_halfSpace_gt
      (LinearMap.isLinearMap_of_compatibleSMul ℝ Complex.reLm) 0).isPreconnected
    (by change (0 : ℝ) < (1 : ℂ).re; norm_num)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hε zero_lt_one)
  have htt := lt_min_iff.mp ht'
  refine ⟨((1 + t : ℝ) : ℂ), ⟨hz _ (by linarith) (by linarith [htt.2]), ?_⟩, ?_⟩
  · change ((1 + t : ℝ) : ℂ) ≠ 1
    exact_mod_cast (by linarith : 1 + t ≠ 1)
  · simpa [dist_eq_norm, Real.norm_of_nonneg ht.le] using htt.1

private theorem right_inv {w : ℂ} (hw : 0 < w.re) : 0 < (1 / w).re := by
  rw [one_div, Complex.inv_re]
  exact div_pos hw (Complex.normSq_pos.mpr (by intro h; simp [h] at hw))

private theorem shifted_pos {z : ℂ} (hz : z ∈ Metric.ball (1 : ℂ) (3 / 2 : ℝ)) :
    -(1 / 2 : ℝ) < z.re := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h := (abs_lt.mp ((Complex.abs_re_le_norm (z - 1)).trans_lt hz)).1
  simp only [Complex.sub_re, Complex.one_re] at h
  linarith

private theorem transform_decay (u : Hilb) (w : ℂ) (hw : 0 < w.re) :
    Tendsto (fun n : ℕ => transform u (w + n)) atTop (𝓝 0) := by
  have hz : ∀ᵐ x ∂radialMeasure, x ≠ (0 : R4) := by
    rw [ae_iff]
    simp [radialMeasure, Measure.sum_apply, layer]
  unfold transform
  rw [← integral_zero R4 ℂ (μ := radialMeasure)]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖u x‖)
  · exact fun n => integrand_meas _ _
  · exact (u_int u).norm
  · exact fun n => ae_of_all _ (integrand_le _ (by
    simp only [Complex.add_re, Complex.natCast_re]
    positivity))
  · filter_upwards [hz] with x hx
    have hr : ‖Complex.exp (-((‖x‖ ^ 2 : ℝ) : ℂ))‖ < 1 := by
      rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_lt_one_iff]
      exact neg_neg_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hx))
    have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr
    have he (n : ℕ) : expRad (w + n) x = expRad w x * (Complex.exp (-((‖x‖ ^ 2 : ℝ) : ℂ))) ^ n := by
      unfold expRad
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      ring
    simp_rw [he]
    simpa using (hp.const_mul (expRad w x)).mul_const (u x : ℂ)

private theorem hol_witness {l : ℝ} (hl : l ≠ 0) {u : Hilb} (hu : u ≠ 0) (hum : u ∈ radial)
    (he : ∀ a : ℝ, ∀ ha : 0 ≤ a,
      l * (inner ℝ u (atom a ha) - inner ℝ u (atom (a + 1) (by linarith))) =
        (1 / (1 + a) ^ 2) * inner ℝ u (atom (1 / (1 + a)) (by positivity))) :
    IsHolomorphicEigenvalue (l : ℂ) := by
  let h := transform u
  let f := fun z : ℂ => h (z + 1) + (1 / (z + 1) ^ 2) * h (1 / (z + 1)) / (l : ℂ)
  have lc : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  have hfh (z : ℂ) (hz : 0 < (z + 1).re) : DifferentiableAt ℂ f z := by
    have hp : IsOpen half := isOpen_lt continuous_const Complex.continuous_re
    have hd (w : ℂ) (hw : 0 < w.re) : DifferentiableAt ℂ h w :=
      (transform_hol u w hw).differentiableAt (hp.mem_nhds hw)
    have hn : z + 1 ≠ 0 := by intro hh; simp [hh] at hz
    have H := differentiableAt_id (𝕜 := ℂ) (x := z) |>.add_const (1 : ℂ)
    have hi : DifferentiableAt ℂ (fun t : ℂ => 1 / (t + 1)) z :=
      (differentiableAt_const (1 : ℂ)).div H hn
    have hq : DifferentiableAt ℂ (fun t : ℂ => 1 / (t + 1) ^ 2) z :=
      (differentiableAt_const (1 : ℂ)).div (H.pow 2) (pow_ne_zero _ hn)
    exact ((hd _ hz).comp z H).add ((hq.mul ((hd _ (right_inv hz)).comp z hi)).div_const _)
  have hfreal (a : ℝ) (ha : 0 ≤ a) : f a = h a := by
    have h' := congrArg Complex.ofReal (he a ha)
    push_cast at h'
    change transform u ((a : ℂ) + 1) + 1 / ((a : ℂ) + 1) ^ 2 *
      transform u (1 / ((a : ℂ) + 1)) / (l : ℂ) = transform u a
    rw [show (a : ℂ) + 1 = ((a + 1 : ℝ) : ℂ) by push_cast; rfl,
      show 1 / ((a + 1 : ℝ) : ℂ) = ((1 / (a + 1) : ℝ) : ℂ) by push_cast; rfl,
      transform_real u (by positivity), transform_real u (by positivity), transform_real u ha]
    have atom_congr {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s = t) : atom s hs = atom t ht := by
      subst t
      rfl
    rw [atom_congr (s := 1 / (a + 1)) (t := 1 / (1 + a)) (by positivity) (by positivity)
      (by rw [add_comm a 1])]
    push_cast
    rw [add_comm (a : ℂ) 1]
    apply (mul_right_cancel₀ lc)
    rw [add_mul, div_mul_cancel₀ _ lc]
    linear_combination -h'
  have hsame : Set.EqOn f h half := by
    have hh : DifferentiableOn ℂ (fun z => f z - h z) half :=
      (fun z hz => (hfh z (by change 0 < z.re at hz; simp; linarith)).differentiableWithinAt.sub
        (transform_hol u z hz))
    have H := pos_zero hh (fun t ht _ => sub_eq_zero.mpr (hfreal t (by linarith)))
    exact fun z hz => sub_eq_zero.mp (H hz)
  refine ⟨f,
    fun z hz => (hfh z (by have := shifted_pos hz; simp; linarith)).differentiableWithinAt, ?_, ?_⟩
  · by_contra! hzero
    have hall := pos_zero (transform_hol u) (fun t ht ht' => by
      change h (t : ℂ) = 0
      rw [← hfreal t (by linarith)]
      apply hzero
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith)
    have hz (a : ℝ) (ha : 0 < a) : inner ℝ u (atom a ha.le) = 0 := by
      have H := hall (show (a : ℂ) ∈ half from ha)
      change transform u (a : ℂ) = 0 at H
      rw [transform_real u ha.le] at H
      exact_mod_cast H
    have hz₀ : inner ℝ u (atom 0 le_rfl) = 0 := by
      have H := he 0 le_rfl
      norm_num [hz 1 one_pos, hl] at H
      exact H
    have hm : radial ≤ (innerSL ℝ u).ker := by
      refine Submodule.topologicalClosure_minimal _ ?_ (innerSL ℝ u).isClosed_ker
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      change inner ℝ u (atom a a.2) = 0
      by_cases ha : a = 0
      · subst a
        exact hz₀
      · exact hz _ (show (0 : NNReal) < a from pos_iff_ne_zero.mpr ha)
    exact hu (inner_self_eq_zero.mp (hm hum))
  · intro z hz
    have hz' := shifted_pos hz
    have hshift (k : ℕ) : 0 < (z + ((k : ℂ) + 1)).re := by
      simp
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hrec (k : ℕ) : gkwTermHol f z k =
        (l : ℂ) * (f (z + k) - f (z + (k + 1 : ℕ))) := by
      let w := z + ((k : ℂ) + 1)
      have hw : w ∈ half := hshift k
      have hi : 1 / w ∈ half := right_inv hw
      have hnext : z + (k + 1 : ℕ) = w := by simp [w]
      rw [gkwTermHol, hnext, hsame hw, hsame hi]
      dsimp only [f]
      rw [show z + (k : ℂ) + 1 = w by dsimp [w]; ring]
      field_simp [lc]
      ring
    have hb (k : ℕ) : ‖h (1 / (z + ((k : ℂ) + 1)))‖ ≤ ∫ x, ‖u x‖ ∂radialMeasure := by
      apply (norm_integral_le_integral_norm _).trans
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (u_int u).norm
      exact ae_of_all _ (integrand_le _ (right_inv (hshift k)).le)
    let B := ∫ x, ‖u x‖ ∂radialMeasure
    have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
    have hp : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
      simpa using (summable_nat_add_iff 1).2
        ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide))
    have hs : Summable (gkwTermHol f z) := by
      apply Summable.of_norm_bounded (hp.mul_left (4 * B))
      intro k
      rw [gkwTermHol, norm_mul, norm_div, norm_one, norm_pow, hsame (right_inv (hshift k))]
      have hlow : ((k : ℝ) + 1) / 2 ≤ ‖z + ((k : ℂ) + 1)‖ := by
        have H := Complex.re_le_norm (z + ((k : ℂ) + 1))
        simp at H
        linarith [Nat.cast_nonneg (α := ℝ) k]
      calc _ ≤ (1 / (((k : ℝ) + 1) / 2) ^ 2) * B := by gcongr; exact hb k
           _ = _ := by rw [div_pow, one_div_div]; ring
    have hlim : Tendsto (fun n : ℕ => f (z + n)) atTop (𝓝 0) := by
      apply (tendsto_add_atTop_iff_nat 1).mp
      convert transform_decay u (z + 1) (by simpa using hshift 0) using 1
      funext n
      push_cast
      rw [hsame (hshift n), show z + ((n : ℂ) + 1) = z + 1 + n by ring]
    have partialSum (n : ℕ) : ∑ k ∈ Finset.range n, gkwTermHol f z k = l * (f z - f (z + n)) := by
      simp_rw [hrec, ← Finset.mul_sum]
      rw [Finset.sum_range_sub' (fun k : ℕ => f (z + k))]
      simp
    exact tendsto_nhds_unique hs.hasSum.tendsto_sum_nat (by
      simp_rw [partialSum]
      simpa using ((tendsto_const_nhds (x := f z)).sub hlim).const_mul (l : ℂ))

/-- **Mayer–Roepstorff lower bound for the Wirsing constant.** The
Wirsing constant is at least $0.30366299$.

Source: Mayer and Roepstorff (1987), eq. (5.20), catalogue lower
bound `0.30366299`, certified via generalized Temple inequalities.
Known literature result; its proof is not supplied here. -/
public theorem mayerRoepstorffLowerBound_wanted :
    (30366299 / 100000000 : ℝ) ≤ wirsingConstant := by
  obtain ⟨l, hl, u, hu, hum, he⟩ := radial_spectral_witness
  norm_num [cutoff] at hl
  exact lower_of_negative_holomorphic (hol_witness (by linarith) hu hum he) (by linarith)

end MathlibExt.Analysis.WirsingConstantWanted
