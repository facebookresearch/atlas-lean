/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.ThinShellCubeBound
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Uniform
public import MathlibExt.Probability.ThinShellBoundsUniformCubeIsotropicVariance

import MathlibExt.MeasureTheory.Integral.PrekopaLeindler
import MathlibExt.Probability.GaussianLipschitzConcentration
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Klartag's first thin-shell bound

`MathlibExt.Probability.ThinShell.klartag2007a_width_bound` gives the
`O(√(n / log n))` bound on thin-shell width. Gaussian smoothing of low-dimensional
projections yields a concentrated radial profile, and log-concavity controls the tails.

The bound is due to B. Klartag, *A central limit theorem for convex sets*,
Invent. Math. 168 (2007), 91–131.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

namespace MathlibExt.Probability.ThinShell

private theorem integral_norm_sq_eq_dim {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsIsotropicLogConcave μ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2) μ ∧
    (∫ x, ‖x‖ ^ 2 ∂μ) = n := by
  have hcoord (i : Fin n) : Integrable (fun x : EuclideanSpace ℝ (Fin n) => x i ^ 2) μ ∧
      (∫ x : EuclideanSpace ℝ (Fin n), x i ^ 2 ∂μ) = 1 := by
    simpa [pow_two] using hμ.2.2.2 i i
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2) μ := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    exact integrable_finsetSum _ fun i _ => (hcoord i).1
  refine ⟨hint, ?_⟩
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => (hcoord i).1)]
  simp [hcoord]

private theorem width_le_sqrt_of_lintegral_bound {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ μ : Measure (EuclideanSpace ℝ (Fin n)), IsIsotropicLogConcave μ →
      (∫⁻ x, ENNReal.ofReal ((‖x‖ - Real.sqrt (n : ℝ)) ^ 2) ∂μ) ≤ ENNReal.ofReal c) :
    thinShellWidth n ≤ ENNReal.ofReal (Real.sqrt c) := by
  have hs : ENNReal.rpow (ENNReal.ofReal c) (1 / 2) = ENNReal.ofReal (Real.sqrt c) := by
    change (ENNReal.ofReal c) ^ (1 / 2 : ℝ) = _
    rw [ENNReal.ofReal_rpow_of_nonneg hc (by norm_num : 0 ≤ (1 / 2 : ℝ)), Real.sqrt_eq_rpow]
  rw [thinShellWidth, ← hs]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply sSup_le
  rintro _ ⟨μ, hμ, rfl⟩
  exact h μ hμ

-- Apply Prékopa–Leindler after absorbing the log-concave density into the integrands.
private theorem lintegral_interpolation {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsIsotropicLogConcave μ) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    {u v w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v)
    (hw : Measurable w)
    (h : ∀ x y, (u x) ^ (1 - t) * (v y) ^ t ≤ w ((1 - t) • x + t • y)) :
    (∫⁻ x, u x ∂μ) ^ (1 - t) * (∫⁻ x, v x ∂μ) ^ t ≤ ∫⁻ x, w x ∂μ := by
  obtain ⟨f, ⟨hfm, hf₀, hfc⟩, rfl⟩ := hμ.2.1
  let d : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  have hdm : Measurable d := ENNReal.measurable_ofReal.comp hfm
  rw [lintegral_withDensity_eq_lintegral_mul _ hdm hu,
    lintegral_withDensity_eq_lintegral_mul _ hdm hv,
    lintegral_withDensity_eq_lintegral_mul _ hdm hw]
  apply MathlibExt.MeasureTheory.Integral.PrekopaLeindlerWanted.prekopa_leindler ht₀ ht₁
    (hdm.mul hu) (hdm.mul hv) (hdm.mul hw)
  intro x y
  simp only [Pi.mul_apply]
  change (d x * u x) ^ (1 - t) * (d y * v y) ^ t ≤ _
  rw [ENNReal.mul_rpow_of_nonneg (d x) (u x) (sub_nonneg.mpr ht₁.le),
    ENNReal.mul_rpow_of_nonneg (d y) (v y) ht₀.le, mul_mul_mul_comm]
  apply mul_le_mul' _ (h x y)
  change (ENNReal.ofReal (f x)) ^ (1 - t) * (ENNReal.ofReal (f y)) ^ t ≤
    ENNReal.ofReal (f ((1 - t) • x + t • y))
  rw [ENNReal.ofReal_rpow_of_nonneg (hf₀ x) (sub_nonneg.mpr ht₁.le),
    ENNReal.ofReal_rpow_of_nonneg (hf₀ y) ht₀.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf₀ x) _)]
  exact ENNReal.ofReal_le_ofReal (hfc x y t ht₀ ht₁)

private theorem measure_interpolation {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsIsotropicLogConcave μ) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    {u v w : Set (EuclideanSpace ℝ (Fin n))} (hu : MeasurableSet u) (hv : MeasurableSet v)
    (hw : MeasurableSet w)
    (h : ∀ x ∈ u, ∀ y ∈ v, (1 - t) • x + t • y ∈ w) :
    (μ u) ^ (1 - t) * (μ v) ^ t ≤ μ w := by
  classical
  have hIndicator (s : Set (EuclideanSpace ℝ (Fin n))) (hs : MeasurableSet s) :
      (∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ) = μ s := by
    rw [lintegral_indicator hs, lintegral_const, one_mul, Measure.restrict_apply_univ]
  rw [← hIndicator u hu, ← hIndicator v hv, ← hIndicator w hw]
  apply lintegral_interpolation hμ ht₀ ht₁ (measurable_const.indicator hu)
    (measurable_const.indicator hv) (measurable_const.indicator hw)
  intro x y
  by_cases hx : x ∈ u
  · by_cases hy : y ∈ v
    · simp [Set.indicator_of_mem, hx, hy, h x hx y hy]
    · simp [Set.indicator_of_notMem, hy, ENNReal.zero_rpow_of_pos ht₀]
  · simp [Set.indicator_of_notMem, hx, ENNReal.zero_rpow_of_pos (sub_pos.mpr ht₁)]

private theorem norm_tail_interpolation {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsIsotropicLogConcave μ)
    {a : ℝ} (ha : 1 < a) (r : ℝ) :
    (μ {x | a * r < ‖x‖}) ^ (1 - (a - 1) / (a + 1)) *
        (μ {x | ‖x‖ ≤ r}) ^ ((a - 1) / (a + 1)) ≤ μ {x | r < ‖x‖} := by
  let t := (a - 1) / (a + 1)
  have ha' : 0 < a + 1 := by linarith
  have ht₀ : 0 < t := div_pos (sub_pos.mpr ha) ha'
  have ht₁ : t < 1 := (div_lt_one ha').2 (by linarith)
  have ht' : 0 < 1 - t := sub_pos.mpr ht₁
  have hta : (1 - t) * a - t = 1 := by
    dsimp only [t]
    field_simp
    ring
  apply measure_interpolation hμ ht₀ ht₁
    (measurableSet_lt measurable_const (by fun_prop))
    (measurableSet_le (by fun_prop) measurable_const)
    (measurableSet_lt measurable_const (by fun_prop))
  intro x hx y hy
  change a * r < ‖x‖ at hx
  change ‖y‖ ≤ r at hy
  change r < ‖(1 - t) • x + t • y‖
  have hnorm : (1 - t) * ‖x‖ - t * ‖y‖ ≤ ‖(1 - t) • x + t • y‖ := by
    have h := norm_sub_le ((1 - t) • x + t • y) (t • y)
    rw [add_sub_cancel_right,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ht₀, abs_of_pos ht'] at h
    linarith
  calc
    r = (1 - t) * (a * r) - t * r := by
      rw [← mul_assoc, ← sub_mul, hta, one_mul]
    _ < (1 - t) * ‖x‖ - t * ‖y‖ := by
      linarith [mul_lt_mul_of_pos_left hx ht', mul_le_mul_of_nonneg_left hy ht₀.le]
    _ ≤ ‖(1 - t) • x + t • y‖ := hnorm

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

-- The Gaussian matrix is flattened so that Gaussian concentration applies in `Space (m * n)`.
private noncomputable def matrixEval (m : ℕ) {n : ℕ} (a : Space (m * n)) (x : Space n) :
    Space m :=
  WithLp.toLp 2 (fun i => ∑ j : Fin n, a (finProdFinEquiv (i, j)) * x j)

private theorem continuous_matrixEval (m n : ℕ) :
    Continuous (fun p : Space (m * n) × Space n => matrixEval m p.1 p.2) := by
  unfold matrixEval
  apply (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
  refine continuous_pi fun i => continuous_finsetSum _ fun j _ => ?_
  have h₁ : Continuous (fun p : Space (m * n) × Space n => p.1 (finProdFinEquiv (i, j))) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin (m * n) => ℝ) _).comp continuous_fst
  have h₂ : Continuous (fun p : Space (m * n) × Space n => p.2 j) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) j).comp continuous_snd
  exact h₁.mul h₂

private theorem matrixEval_sub (m : ℕ) {n : ℕ} (a b : Space (m * n)) (x : Space n) :
    matrixEval m a x - matrixEval m b x = matrixEval m (a - b) x := by
  ext i
  change (∑ j, a (finProdFinEquiv (i, j)) * x j) -
      (∑ j, b (finProdFinEquiv (i, j)) * x j) =
      ∑ j, (a (finProdFinEquiv (i, j)) - b (finProdFinEquiv (i, j))) * x j
  simp only [sub_mul, Finset.sum_sub_distrib]

private theorem matrixEval_interpolation (m : ℕ) {n : ℕ} (a : Space (m * n))
    (s t : ℝ) (x y : Space n) :
    matrixEval m a (s • x + t • y) = s • matrixEval m a x + t • matrixEval m a y := by
  ext i
  change (∑ j, a (finProdFinEquiv (i, j)) * (s * x j + t * y j)) =
    s * (∑ j, a (finProdFinEquiv (i, j)) * x j) + t * (∑ j, a (finProdFinEquiv (i, j)) * y j)
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring

private theorem integral_sq_linear {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (v : Fin n → ℝ) :
    Integrable (fun x : Space n => (∑ j, v j * x j) ^ 2) μ ∧
    (∫ x : Space n, (∑ j, v j * x j) ^ 2 ∂μ) = ∑ j, v j ^ 2 := by
  have hpair (i j : Fin n) :
      Integrable (fun x : Space n => (v i * v j) * (x i * x j)) μ :=
    ((hμ.2.2.2 i j).1).const_mul _
  have hsum (i : Fin n) :
      Integrable (fun x : Space n => ∑ j, (v i * v j) * (x i * x j)) μ :=
    integrable_finsetSum _ (fun j _ => hpair i j)
  have heq (x : Space n) :
      (∑ j, v j * x j) ^ 2 = ∑ i, ∑ j, (v i * v j) * (x i * x j) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [heq]
  refine ⟨integrable_finsetSum _ (fun i _ => hsum i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hsum i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hpair i j)]
  simp only [integral_const_mul, fun j => (hμ.2.2.2 i j).2]
  simp [mul_ite, pow_two]

private theorem integral_sq_norm_matrixEval (m : ℕ) {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (a : Space (m * n)) :
    Integrable (fun x => ‖matrixEval m a x‖ ^ 2) μ ∧
    (∫ x, ‖matrixEval m a x‖ ^ 2 ∂μ) = ‖a‖ ^ 2 := by
  have hcoord (i : Fin m) := integral_sq_linear hμ (fun j => a (finProdFinEquiv (i, j)))
  simp only [EuclideanSpace.real_norm_sq_eq, matrixEval]
  change Integrable (fun x => ∑ i : Fin m, (∑ j, a (finProdFinEquiv (i, j)) * x j) ^ 2) μ ∧
    (∫ x, ∑ i : Fin m, (∑ j, a (finProdFinEquiv (i, j)) * x j) ^ 2 ∂μ) = ∑ k, a k ^ 2
  refine ⟨integrable_finsetSum _ (fun i _ => (hcoord i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hcoord i).1)]
  simp only [fun i => (hcoord i).2]
  rw [← Fintype.sum_prod_type (fun p : Fin m × Fin n => a (finProdFinEquiv p) ^ 2)]
  exact finProdFinEquiv.sum_comp (fun k => a k ^ 2)

private noncomputable def gaussianKernel {m : ℕ} (z : Space m) : ℝ :=
  Real.exp (-(‖z‖ ^ 2) / 2)

private theorem gaussianKernel_pos {m : ℕ} (z : Space m) : 0 < gaussianKernel z :=
  Real.exp_pos _

private theorem gaussianKernel_le_one {m : ℕ} (z : Space m) : gaussianKernel z ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))

private theorem one_add_le_exp (x : ℝ) : 1 + x ≤ Real.exp x := by
  simpa only [add_comm 1 x] using Real.add_one_le_exp x

private theorem gaussianKernel_lipschitz (m : ℕ) : LipschitzWith 1 (@gaussianKernel m) := by
  have hg : LipschitzWith 1 (fun r : ℝ => Real.exp (-(r ^ 2) / 2)) := by
    apply lipschitzWith_of_nnNorm_deriv_le (by fun_prop)
    intro r
    have h : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2) / 2))
        (Real.exp (-(r ^ 2) / 2) * (-r)) r := by
      convert (((hasDerivAt_id r).pow 2).neg.div_const 2).exp using 1
      · ext x
        rfl
      · simp only [id_eq, Pi.neg_apply, Pi.pow_apply]
        ring
    rw [h.deriv, ← NNReal.coe_le_coe]
    simp only [coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (Real.exp_pos _)]
    rw [mul_comm, ← le_div_iff₀ (Real.exp_pos _), one_div, ← Real.exp_neg]
    have h₁ : |r| ≤ 1 + r ^ 2 / 2 := by nlinarith [sq_abs r, sq_nonneg (|r| - 1)]
    exact h₁.trans (by simpa only [neg_div, neg_neg] using one_add_le_exp (r ^ 2 / 2))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (Real.exp (-‖x‖ ^ 2 / 2)) (Real.exp (-‖y‖ ^ 2 / 2)) ≤ (1 : ℝ) * dist x y
  exact (hg.dist_le_mul ‖x‖ ‖y‖).trans
    (mul_le_mul_of_nonneg_left (dist_norm_norm_le x y) zero_le_one)

private theorem gaussianKernel_midpoint {m : ℕ} (x y : Space m) :
    Real.sqrt (gaussianKernel x) * Real.sqrt (gaussianKernel y) ≤
      gaussianKernel ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
  have hn := norm_add_le ((1 / 2 : ℝ) • x) ((1 / 2 : ℝ) • y)
  simp only [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))] at hn
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hn
  simp only [gaussianKernel, Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private noncomputable def projectedDisplacement {n : ℕ} (m : ℕ)
    (a : Space (m * n)) (x : Space n) (r : ℝ) : Space m :=
  (Real.sqrt (n : ℝ))⁻¹ • matrixEval m a x - WithLp.toLp 2 (fun _ => r)

private noncomputable def smoothedProjection {n : ℕ} (μ : Measure (Space n)) (m : ℕ)
    (a : Space (m * n)) (r : ℝ) : ℝ :=
  ∫ x, gaussianKernel (projectedDisplacement m a x r) ∂μ

private theorem continuous_smoothedKernel {n : ℕ} (m : ℕ) (r : ℝ) :
    Continuous (fun (p : Space (m * n) × Space n) =>
      gaussianKernel (projectedDisplacement m p.1 p.2 r)) := by
  have h : Continuous (fun p : Space (m * n) × Space n =>
      projectedDisplacement m p.1 p.2 r) := by
    unfold projectedDisplacement
    have hc : Continuous (fun _ : Space (m * n) × Space n => (Real.sqrt (n : ℝ))⁻¹) :=
      continuous_const
    exact (hc.smul (continuous_matrixEval m n)).sub continuous_const
  unfold gaussianKernel
  exact Real.continuous_exp.comp (((h.norm.pow 2).neg).div_const 2)

private theorem integrable_smoothedKernel {n : ℕ} {μ : Measure (Space n)}
    [IsProbabilityMeasure μ] (m : ℕ) (a : Space (m * n)) (r : ℝ) :
    Integrable (fun x => gaussianKernel (projectedDisplacement m a x r)) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    (((continuous_smoothedKernel (n := n) m r).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun x => by
    change ‖gaussianKernel (projectedDisplacement m a x r)‖ ≤ 1
    rw [Real.norm_of_nonneg (gaussianKernel_pos _).le]
    exact gaussianKernel_le_one _

private theorem smoothedProjection_nonneg {n : ℕ} (μ : Measure (Space n)) (m : ℕ)
    (a : Space (m * n)) (r : ℝ) : 0 ≤ smoothedProjection μ m a r :=
  integral_nonneg fun _ => (gaussianKernel_pos _).le

private theorem smoothedProjection_midpoint {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (m : ℕ) (a : Space (m * n)) (r s : ℝ) :
    Real.sqrt (smoothedProjection μ m a r) * Real.sqrt (smoothedProjection μ m a s) ≤
      smoothedProjection μ m a ((r + s) / 2) := by
  let _ : IsProbabilityMeasure μ := hμ.1
  let f (r : ℝ) (x : Space n) := gaussianKernel (projectedDisplacement m a x r)
  have hmeas (r : ℝ) : Measurable (fun x => ENNReal.ofReal (f r x)) :=
    ENNReal.measurable_ofReal.comp ((continuous_smoothedKernel (n := n) m r).comp
      (continuous_const.prodMk continuous_id)).measurable
  have hlin (r : ℝ) : (∫⁻ x, ENNReal.ofReal (f r x) ∂μ) =
      ENNReal.ofReal (smoothedProjection μ m a r) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_smoothedKernel m a r)
      (Filter.Eventually.of_forall fun _ => (gaussianKernel_pos _).le)).symm
  have hint := lintegral_interpolation hμ (t := 1 / 2) (by norm_num) (by norm_num)
    (hmeas r) (hmeas s) (hmeas ((r + s) / 2)) ?_
  · rw [hlin, hlin, hlin, (by norm_num : (1 : ℝ) - 1 / 2 = 1 / 2),
      ENNReal.ofReal_rpow_of_nonneg (smoothedProjection_nonneg μ m a r) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (smoothedProjection_nonneg μ m a s) (by norm_num),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hint
    exact (ENNReal.ofReal_le_ofReal_iff (smoothedProjection_nonneg μ m a _)).1 hint
  · intro x y
    rw [(by norm_num : (1 : ℝ) - 1 / 2 = 1 / 2),
      ENNReal.ofReal_rpow_of_nonneg (gaussianKernel_pos _).le (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (gaussianKernel_pos _).le (by norm_num),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have heq : projectedDisplacement m a ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ((r + s) / 2) =
        (1 / 2 : ℝ) • projectedDisplacement m a x r +
          (1 / 2 : ℝ) • projectedDisplacement m a y s := by
      unfold projectedDisplacement
      rw [matrixEval_interpolation, smul_add, smul_sub, smul_sub]
      simp only [smul_comm (Real.sqrt (n : ℝ))⁻¹ (1 / 2 : ℝ)]
      ext i
      change _ * _ + _ * _ - (r + s) / 2 = (_ * _ - _ * r) + (_ * _ - _ * s)
      ring
    dsimp only [f]
    rw [heq]
    exact gaussianKernel_midpoint _ _

private theorem smoothedProjection_lipschitz {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (m : ℕ) (r : ℝ) :
    LipschitzWith ⟨(Real.sqrt (n : ℝ))⁻¹, by positivity⟩
      (fun a => smoothedProjection μ m a r) := by
  let _ : IsProbabilityMeasure μ := hμ.1
  apply LipschitzWith.of_dist_le_mul
  intro a b
  by_cases hab : a = b
  · subst b
    simp
  let d := ‖a - b‖
  let k := (Real.sqrt (n : ℝ))⁻¹
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hk : 0 ≤ k := by positivity
  let f (a : Space (m * n)) (x : Space n) :=
    gaussianKernel (projectedDisplacement m a x r)
  have hi : Integrable (fun x => |f a x - f b x|) μ :=
    ((integrable_smoothedKernel m a r).sub (integrable_smoothedKernel m b r)).abs
  have hg := integral_sq_norm_matrixEval m hμ (a - b)
  have hbound : Integrable (fun x => (k / (2 * d)) * (d ^ 2 + ‖matrixEval m (a - b) x‖ ^ 2)) μ :=
    ((integrable_const _).add hg.1).const_mul _
  change dist (smoothedProjection μ m a r) (smoothedProjection μ m b r) ≤ k * dist a b
  rw [Real.dist_eq, dist_eq_norm, smoothedProjection, smoothedProjection,
    ← integral_sub (integrable_smoothedKernel m a r) (integrable_smoothedKernel m b r)]
  change |∫ x, (f a x - f b x) ∂μ| ≤ k * d
  calc
    _ ≤ ∫ x, |f a x - f b x| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f a x - f b x)
    _ ≤ ∫ x, (k / (2 * d)) * (d ^ 2 + ‖matrixEval m (a - b) x‖ ^ 2) ∂μ := by
      apply integral_mono hi hbound
      intro x
      have hl := (gaussianKernel_lipschitz m).dist_le_mul
        (projectedDisplacement m a x r) (projectedDisplacement m b x r)
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at hl
      have heq : projectedDisplacement m a x r - projectedDisplacement m b x r =
          k • matrixEval m (a - b) x := by
        unfold projectedDisplacement
        change (k • matrixEval m a x - _) - (k • matrixEval m b x - _) = _
        rw [← matrixEval_sub, smul_sub]
        abel
      rw [heq, norm_smul, Real.norm_of_nonneg hk] at hl
      apply hl.trans
      dsimp only
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * d)]
      have hs := mul_nonneg hk (sq_nonneg (d - ‖matrixEval m (a - b) x‖))
      nlinarith
    _ = k * d := by
      rw [integral_const_mul, integral_add (integrable_const _) hg.1, integral_const, hg.2]
      simp only [probReal_univ, one_smul]
      change k / (2 * d) * (d ^ 2 + d ^ 2) = _
      field_simp
      ring

private noncomputable def averagedProjection {n : ℕ} (μ : Measure (Space n)) (m : ℕ)
    (r : ℝ) : ℝ :=
  ∫ a, smoothedProjection μ m a r ∂stdGaussian (Space (m * n))

private theorem exists_approximate_projections {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (m : ℕ) (r s : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : 6 * Real.exp (-ε ^ 2 / (2 * ((Real.sqrt (n : ℝ))⁻¹) ^ 2)) < 1) :
    ∃ a : Space (m * n),
      |smoothedProjection μ m a r - averagedProjection μ m r| < ε ∧
      |smoothedProjection μ m a s - averagedProjection μ m s| < ε ∧
      |smoothedProjection μ m a ((r + s) / 2) - averagedProjection μ m ((r + s) / 2)| < ε := by
  let γ := stdGaussian (Space (m * n))
  let bad (t : ℝ) : Set (Space (m * n)) :=
    {a | ε ≤ |smoothedProjection μ m a t - averagedProjection μ m t|}
  let p := Real.exp (-ε ^ 2 / (2 * ((Real.sqrt (n : ℝ))⁻¹) ^ 2))
  have hbad (t : ℝ) : γ.real (bad t) ≤ 2 * p :=
    (MathlibExt.Probability.HighDimensionalStatisticsWanted.lipschitz_concentration_stdGaussian
      (smoothedProjection_lipschitz hμ m t)).2 ε hε
  have hunion : γ.real (bad r ∪ (bad s ∪ bad ((r + s) / 2))) < 1 := by
    refine (measureReal_union_le _ _).trans_lt ?_
    have h := measureReal_union_le (μ := γ) (bad s) (bad ((r + s) / 2))
    linarith [hbad r, hbad s, hbad ((r + s) / 2)]
  have hcompl : (bad r ∪ (bad s ∪ bad ((r + s) / 2)))ᶜ.Nonempty := by
    apply Set.nonempty_compl.2
    intro heq
    rw [heq, probReal_univ] at hunion
    exact (lt_irrefl _) hunion
  obtain ⟨a, ha⟩ := hcompl
  refine ⟨a, ?_⟩
  simpa only [Set.mem_compl_iff, Set.mem_union, bad, Set.mem_ofPred_eq, not_or, not_le] using ha

private noncomputable def flattenRows {m n : ℕ} (rows : Fin m → Space n) : Space (m * n) :=
  WithLp.toLp 2 fun k => rows (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

private theorem continuous_flattenRows (m n : ℕ) : Continuous (@flattenRows m n) := by
  unfold flattenRows
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (m * n) => ℝ)).comp (continuous_pi fun k =>
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) (finProdFinEquiv.symm k).2).comp
      (continuous_apply (finProdFinEquiv.symm k).1))

private theorem gaussian_flattenRows (m n : ℕ) :
    (Measure.pi (fun _ : Fin m => stdGaussian (Space n))).map flattenRows =
      stdGaussian (Space (m * n)) := by
  apply Measure.ext_of_charFun
  ext z
  let row (i : Fin m) : Space n := WithLp.toLp 2 fun j => z (finProdFinEquiv (i, j))
  have hinner (a : Fin m → Space n) : ⟪flattenRows a, z⟫_ℝ = ∑ i, ⟪a i, row i⟫_ℝ := by
    simp only [PiLp.inner_apply]
    rw [← finProdFinEquiv.sum_comp (fun k => ⟪(flattenRows a) k, z k⟫_ℝ),
      Fintype.sum_prod_type]
    congr 1
    ext i
    apply Finset.sum_congr rfl
    intro j _
    change ⟪a (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2, z (finProdFinEquiv (i, j))⟫_ℝ = _
    simp only [Equiv.symm_apply_apply]
    rfl
  have hsq : ∑ i, ‖row i‖ ^ 2 = ‖z‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    change (∑ i, ∑ j, z (finProdFinEquiv (i, j)) ^ 2) = _
    rw [← Fintype.sum_prod_type (fun p : Fin m × Fin n => z (finProdFinEquiv p) ^ 2)]
    exact finProdFinEquiv.sum_comp (fun k => z k ^ 2)
  rw [charFun_apply, integral_map (continuous_flattenRows m n).measurable.aemeasurable
    (by fun_prop)]
  simp_rw [hinner, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun i x => Complex.exp (⟪x, row i⟫_ℝ * Complex.I))]
  have hfactor (i : Fin m) :
      (∫ x, Complex.exp (⟪x, row i⟫_ℝ * Complex.I) ∂stdGaussian (Space n)) =
        charFun (stdGaussian (Space n)) (row i) := (charFun_apply _).symm
  simp only [hfactor, charFun_stdGaussian, ← Complex.exp_sum, ← Finset.sum_div,
    ← Complex.ofReal_pow]
  have hsum : (∑ i : Fin m, -(‖row i‖ ^ 2 : ℝ)) = -(‖z‖ ^ 2) := by
    rw [Finset.sum_neg_distrib, hsq]
  simpa only [Complex.ofReal_sum, Complex.ofReal_neg] using
    congrArg (fun x : ℝ => Complex.exp ((x : ℂ) / 2)) hsum

private theorem integral_exp_shift_gaussianReal (v : ℝ≥0) (r : ℝ) :
    (∫ z : ℝ, Real.exp (-((z - r) ^ 2) / 2) ∂gaussianReal 0 v) =
      (Real.sqrt (1 + (v : ℝ)))⁻¹ * Real.exp (-(r ^ 2) / (2 * (1 + (v : ℝ)))) := by
  by_cases hv : v = 0
  · subst v
    norm_num [gaussianReal_zero_var, integral_dirac, neg_sq]
  have hv' : (0 : ℝ) < (v : ℝ) := by
    have hp : (0 : ℝ≥0) < v := bot_lt_iff_ne_bot.mpr hv
    exact_mod_cast hp
  let V : ℝ := 1 + (v : ℝ)
  have hV : 0 < V := by dsimp [V]; positivity
  let w : ℝ≥0 := ⟨(v : ℝ) / V, by positivity⟩
  have hw : w ≠ 0 := by
    intro h
    have h' : (w : ℝ) = 0 := by rw [h]; rfl
    exact (div_pos hv' hV).ne' h'
  let b := (v : ℝ) / V * r
  let c := (Real.sqrt V)⁻¹ * Real.exp (-(r ^ 2) / (2 * V))
  have hscale : Real.sqrt (2 * Real.pi * v) = Real.sqrt V * Real.sqrt (2 * Real.pi * w) := by
    rw [← Real.sqrt_mul hV.le]
    congr 1
    change _ = V * (2 * Real.pi * ((v : ℝ) / V))
    field_simp
  have hexp (z : ℝ) :
      -(z ^ 2) / (2 * (v : ℝ)) + -((z - r) ^ 2) / 2 =
        -(r ^ 2) / (2 * V) + -((z - b) ^ 2) / (2 * w) := by
    change _ = -(r ^ 2) / (2 * V) + -((z - (v : ℝ) / V * r) ^ 2) / (2 * ((v : ℝ) / V))
    field_simp
    dsimp [V]
    ring
  have hprod (z : ℝ) :
      gaussianPDFReal 0 v z * Real.exp (-((z - r) ^ 2) / 2) = c * gaussianPDFReal b w z := by
    simp only [gaussianPDFReal, sub_zero, c]
    rw [mul_assoc, ← Real.exp_add, hexp, Real.exp_add, hscale, mul_inv]
    ring
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp_rw [smul_eq_mul, hprod]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hw, mul_one]

private noncomputable def radiusScale {n : ℕ} (x : Space n) : ℝ :=
  1 + ‖x‖ ^ 2 / (n : ℝ)

private theorem integral_row_kernel {n : ℕ} (x : Space n) (r : ℝ) :
    (∫ a : Space n, Real.exp (-(((Real.sqrt (n : ℝ))⁻¹ * ⟪x, a⟫_ℝ - r) ^ 2) / 2)
        ∂stdGaussian (Space n)) =
      (Real.sqrt (radiusScale x))⁻¹ * Real.exp (-(r ^ 2) / (2 * radiusScale x)) := by
  let v := (Real.sqrt (n : ℝ))⁻¹ • x
  let L := innerSL ℝ v
  have hlaw : (stdGaussian (Space n)).map L = gaussianReal 0 ((‖v‖ ^ 2).toNNReal) := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      innerSL_apply_norm]
  have hs : ((‖v‖ ^ 2).toNNReal : ℝ) = ‖x‖ ^ 2 / (n : ℝ) := by
    rw [Real.coe_toNNReal _ (sq_nonneg _)]
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n), div_eq_inv_mul]
  have h := integral_exp_shift_gaussianReal ((‖v‖ ^ 2).toNNReal) r
  rw [← hlaw, integral_map L.continuous.measurable.aemeasurable (by fun_prop), hs] at h
  simpa only [L, v, innerSL_apply_apply, real_inner_smul_left, radiusScale] using h

private theorem gaussianKernel_flattenRows {m n : ℕ} (a : Fin m → Space n) (x : Space n)
    (r : ℝ) : gaussianKernel (projectedDisplacement m (flattenRows a) x r) =
      ∏ i : Fin m, Real.exp (-(((Real.sqrt (n : ℝ))⁻¹ * ⟪x, a i⟫_ℝ - r) ^ 2) / 2) := by
  simp only [gaussianKernel, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib,
    Finset.sum_div, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have heq : matrixEval m (flattenRows a) x i = ⟪x, a i⟫_ℝ := by
    simp only [PiLp.inner_apply]
    change ∑ j, a (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 * x j = _
    simp only [Equiv.symm_apply_apply]
    rfl
  change Real.exp (-(((Real.sqrt (n : ℝ))⁻¹ * matrixEval m (flattenRows a) x i - r) ^ 2) / 2) = _
  rw [heq]

private theorem integral_projectedKernel {n : ℕ} (m : ℕ) (x : Space n) (r : ℝ) :
    (∫ a, gaussianKernel (projectedDisplacement m a x r) ∂stdGaussian (Space (m * n))) =
      ((Real.sqrt (radiusScale x))⁻¹ * Real.exp (-(r ^ 2) / (2 * radiusScale x))) ^ m := by
  have hpair : Continuous (fun a : Space (m * n) => (a, x)) :=
    continuous_id.prodMk continuous_const
  have hc := (continuous_smoothedKernel (n := n) m r).comp hpair
  change Continuous (fun a : Space (m * n) =>
    gaussianKernel (projectedDisplacement m a x r)) at hc
  rw [← gaussian_flattenRows m n,
    integral_map (continuous_flattenRows m n).measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [gaussianKernel_flattenRows]
  rw [integral_fintype_prod_eq_prod
    (f := fun (_ : Fin m) a => Real.exp (-(((Real.sqrt (n : ℝ))⁻¹ * ⟪x, a⟫_ℝ - r) ^ 2) / 2))]
  simp only [integral_row_kernel x r, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem averagedProjection_eq_integral {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (m : ℕ) (r : ℝ) :
    averagedProjection μ m r =
      ∫ x, ((Real.sqrt (radiusScale x))⁻¹ * Real.exp (-(r ^ 2) / (2 * radiusScale x))) ^ m ∂μ := by
  let _ : IsProbabilityMeasure μ := hμ.1
  let γ := stdGaussian (Space (m * n))
  have hi : Integrable (fun (p : Space (m * n) × Space n) =>
      gaussianKernel (projectedDisplacement m p.1 p.2 r)) (γ.prod μ) := by
    apply (integrable_const (1 : ℝ)).mono'
      (continuous_smoothedKernel (n := n) m r).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (gaussianKernel_pos _).le]
      exact gaussianKernel_le_one _
  unfold averagedProjection smoothedProjection
  rw [integral_integral_swap hi]
  simp only [integral_projectedKernel m _ r]

private noncomputable def normalizedRadius {n : ℕ} (x : Space n) : ℝ :=
  ‖x‖ / Real.sqrt (n : ℝ)

private theorem normalizedRadius_nonneg {n : ℕ} (x : Space n) : 0 ≤ normalizedRadius x := by
  unfold normalizedRadius
  positivity

private theorem continuous_normalizedRadius (n : ℕ) :
    Continuous (normalizedRadius (n := n)) :=
  continuous_norm.div_const _

private theorem radiusScale_eq {n : ℕ} (x : Space n) :
    radiusScale x = 1 + normalizedRadius x ^ 2 := by
  unfold radiusScale normalizedRadius
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

private theorem normalizedRadius_secondMoment {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (hn : 0 < n) :
    Integrable (fun x => normalizedRadius x ^ 2) μ ∧
      (∫ x, normalizedRadius x ^ 2 ∂μ) = 1 := by
  obtain ⟨hi, hm⟩ := integral_norm_sq_eq_dim hμ
  simp only [normalizedRadius, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div, hm, div_self (Nat.cast_ne_zero.mpr hn.ne')]

private theorem integral_indicator_lower {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {s : Set α} (hs : MeasurableSet s)
    {f : α → ℝ} (hf : Integrable f μ) (hf₀ : ∀ x, 0 ≤ f x)
    {c : ℝ} (hc : ∀ x ∈ s, c ≤ f x) : c * μ.real s ≤ ∫ x, f x ∂μ := by
  calc
    c * μ.real s = ∫ x, s.indicator (fun _ => c) x ∂μ := by
      rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x, f x ∂μ := by
      apply integral_mono ((integrable_const _).indicator hs) hf
      intro x
      classical
      by_cases hx : x ∈ s
      · simpa only [Set.indicator_of_mem hx] using hc x hx
      · simpa only [Set.indicator_of_notMem hx] using hf₀ x

private theorem normalizedRadius_tail {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    r ^ 2 * μ.real {x | r < normalizedRadius x} ≤ 1 := by
  let _ : IsProbabilityMeasure μ := hμ.1
  have hM := normalizedRadius_secondMoment hμ hn
  rw [← hM.2]
  apply integral_indicator_lower
    (measurableSet_lt measurable_const (continuous_normalizedRadius n).measurable)
    hM.1 (fun x => sq_nonneg (normalizedRadius x))
  intro x hx
  change r < normalizedRadius x at hx
  exact (sq_le_sq₀ hr (normalizedRadius_nonneg x)).2 hx.le

private theorem normalizedRadius_ball {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (hn : 0 < n) :
    3 / 4 ≤ μ.real {x | normalizedRadius x ≤ 2} := by
  let _ : IsProbabilityMeasure μ := hμ.1
  have hs : MeasurableSet {x : Space n | 2 < normalizedRadius x} :=
    measurableSet_lt measurable_const (continuous_normalizedRadius n).measurable
  have hcompl : {x : Space n | normalizedRadius x ≤ 2} = {x | 2 < normalizedRadius x}ᶜ := by
    ext x
    simp
  rw [hcompl, measureReal_compl hs, probReal_univ]
  linarith [normalizedRadius_tail hμ hn (by norm_num : (0 : ℝ) ≤ 2)]

private theorem radiusScale_one_le {n : ℕ} (x : Space n) : 1 ≤ radiusScale x := by
  rw [radiusScale_eq]
  linarith [sq_nonneg (normalizedRadius x)]

private theorem averagedProjection_even {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (k : ℕ) (r : ℝ) :
    averagedProjection μ (2 * k) r =
      ∫ x, Real.exp (-(k : ℝ) * (Real.log (radiusScale x) + r ^ 2 / radiusScale x)) ∂μ := by
  rw [averagedProjection_eq_integral hμ]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have hV : 0 < radiusScale x := lt_of_lt_of_le zero_lt_one (radiusScale_one_le x)
  dsimp only
  have hv : (radiusScale x)⁻¹ = Real.exp (-Real.log (radiusScale x)) := by
    rw [Real.exp_neg, Real.exp_log hV]
  rw [pow_mul, mul_pow, inv_pow, Real.sq_sqrt hV.le, hv]
  have h : Real.exp (-r ^ 2 / (2 * radiusScale x)) ^ 2 =
      Real.exp (-(r ^ 2 / radiusScale x)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [h, ← Real.exp_add, ← Real.exp_nat_mul]
  congr 1
  ring

private theorem integrable_averagedKernel {n : ℕ} {μ : Measure (Space n)}
    [IsProbabilityMeasure μ] (k : ℕ) (r : ℝ) :
    Integrable (fun x => Real.exp (-(k : ℝ) *
      (Real.log (radiusScale x) + r ^ 2 / radiusScale x))) μ := by
  have hcont : Continuous (radiusScale (n := n)) := by
    change Continuous (fun x : Space n => radiusScale x)
    simp_rw [radiusScale_eq]
    exact continuous_const.add ((continuous_normalizedRadius n).pow 2)
  have hp (x : Space n) : 0 < radiusScale x := by linarith [radiusScale_one_le x]
  have hlog : Continuous (fun x : Space n => Real.log (radiusScale x)) :=
    hcont.log fun x => (hp x).ne'
  have hdiv : Continuous (fun x : Space n => r ^ 2 / radiusScale x) :=
    continuous_const.div hcont fun x => (hp x).ne'
  apply (integrable_const (1 : ℝ)).mono'
    ((Real.continuous_exp.comp
      ((continuous_const (y := -(k : ℝ))).mul (hlog.add hdiv))).aestronglyMeasurable)
  refine Filter.Eventually.of_forall fun x => ?_
  change ‖Real.exp (-(k : ℝ) * (Real.log (radiusScale x) + r ^ 2 / radiusScale x))‖ ≤ 1
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have h := Real.log_nonneg (radiusScale_one_le x)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k))
    (add_nonneg h (div_nonneg (sq_nonneg _) (zero_le_one.trans (radiusScale_one_le x))))

private theorem averagedProjection_lower {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (hn : 0 < n) (k : ℕ) {r : ℝ} (hr : r ∈ Set.Icc 0 16) :
    3 / 4 * Real.exp (-260 * (k : ℝ)) ≤ averagedProjection μ (2 * k) r := by
  let _ : IsProbabilityMeasure μ := hμ.1
  rw [averagedProjection_even hμ]
  have h := integral_indicator_lower (μ := μ) (s := {x | normalizedRadius x ≤ 2})
    (measurableSet_le (continuous_normalizedRadius n).measurable measurable_const)
    (integrable_averagedKernel k r) (fun x => (Real.exp_pos _).le) (c := Real.exp (-260 * (k : ℝ)))
  refine (mul_le_mul_of_nonneg_right (normalizedRadius_ball hμ hn) (Real.exp_pos _).le).trans ?_
  rw [mul_comm (μ.real _)]
  apply h
  intro x hx
  change normalizedRadius x ≤ 2 at hx
  have hV := radiusScale_one_le x
  have hV' : radiusScale x ≤ 5 := by
    rw [radiusScale_eq]
    nlinarith [(sq_le_sq₀ (normalizedRadius_nonneg x) (by norm_num)).2 hx]
  have hl := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hV)
  have hd : r ^ 2 / radiusScale x ≤ r ^ 2 := div_le_self (sq_nonneg _) hV
  have hs : r ^ 2 ≤ 16 ^ 2 := (sq_le_sq₀ hr.1 (by norm_num)).2 hr.2
  apply Real.exp_le_exp.mpr
  have hcast : (0 : ℝ) ≤ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (show Real.log (radiusScale x) + r ^ 2 / radiusScale x ≤
    260 by linarith) hcast]

-- Choose one matrix that approximates the Gaussian averages at both endpoints and the midpoint.
private theorem averagedProjection_midpoint {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    (hnk : Real.exp (1200 * (k : ℝ)) ≤ n)
    {r s : ℝ} (hr : r ∈ Set.Icc 0 16) (hs : s ∈ Set.Icc 0 16) :
    Real.sqrt (averagedProjection μ (2 * k) r) * Real.sqrt (averagedProjection μ (2 * k) s) ≤
      4 * averagedProjection μ (2 * k) ((r + s) / 2) := by
  let ε := Real.exp (-300 * (k : ℝ))
  have hε : 0 < ε := Real.exp_pos _
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnk' : 12 ≤ ε ^ 2 * (n : ℝ) := by
    calc
      12 ≤ 1 + 600 * (k : ℝ) := by linarith
      _ ≤ Real.exp (600 * (k : ℝ)) := one_add_le_exp _
      _ = ε ^ 2 * Real.exp (1200 * (k : ℝ)) := by
        dsimp [ε]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      _ ≤ ε ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hnk (sq_nonneg _)
  have hsmall : 6 * Real.exp (-ε ^ 2 / (2 * ((Real.sqrt (n : ℝ))⁻¹) ^ 2)) < 1 := by
    rw [inv_pow, Real.sq_sqrt hn'.le]
    have he : -ε ^ 2 / (2 * (n : ℝ)⁻¹) = -(ε ^ 2 * n / 2) := by field_simp
    rw [he, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [one_add_le_exp (ε ^ 2 * (n : ℝ) / 2)]
  have hmid : (r + s) / 2 ∈ Set.Icc (0 : ℝ) 16 :=
    ⟨by linarith [hr.1, hs.1], by linarith [hr.2, hs.2]⟩
  have hbound {t : ℝ} (ht : t ∈ Set.Icc 0 16) : 2 * ε ≤ averagedProjection μ (2 * k) t := by
    refine le_trans ?_ (averagedProjection_lower hμ hn k ht)
    have he : Real.exp (-300 * (k : ℝ)) =
        Real.exp (-(40 * (k : ℝ))) * Real.exp (-260 * (k : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only [ε]
    rw [he, ← mul_assoc, mul_le_mul_iff_left₀ (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    linarith [one_add_le_exp (40 * (k : ℝ))]
  obtain ⟨a, ha, hb, hc⟩ := exists_approximate_projections hμ (2 * k) r s hε.le hsmall
  have hgr : averagedProjection μ (2 * k) r ≤ 2 * smoothedProjection μ (2 * k) a r := by
    linarith [(abs_lt.mp ha).1, hbound hr]
  have hgs : averagedProjection μ (2 * k) s ≤ 2 * smoothedProjection μ (2 * k) a s := by
    linarith [(abs_lt.mp hb).1, hbound hs]
  have hgmid : smoothedProjection μ (2 * k) a ((r + s) / 2) ≤
      2 * averagedProjection μ (2 * k) ((r + s) / 2) := by
    linarith [(abs_lt.mp hc).2, hbound hmid]
  calc
    _ ≤ Real.sqrt (2 * smoothedProjection μ (2 * k) a r) *
        Real.sqrt (2 * smoothedProjection μ (2 * k) a s) :=
      mul_le_mul (Real.sqrt_le_sqrt hgr) (Real.sqrt_le_sqrt hgs) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
    _ = 2 * (Real.sqrt (smoothedProjection μ (2 * k) a r) *
        Real.sqrt (smoothedProjection μ (2 * k) a s)) := by
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)),
        Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_mul_mul_comm, ← sq,
        Real.sq_sqrt (by norm_num)]
    _ ≤ _ := by linarith [smoothedProjection_midpoint hμ (2 * k) a r s]

-- The radial weight gives a kernel with maximum at `r = √V`.
private noncomputable def shellKernel (k : ℕ) (V r : ℝ) : ℝ :=
  (r ^ 2 / V * Real.exp (1 - r ^ 2 / V)) ^ k

private theorem shellKernel_bounds (k : ℕ) {V : ℝ} (hV : 0 < V) (r : ℝ) :
    0 ≤ shellKernel k V r ∧ shellKernel k V r ≤ 1 := by
  have h := one_add_le_exp (r ^ 2 / V - 1)
  have h' : r ^ 2 / V * Real.exp (1 - r ^ 2 / V) ≤ 1 := by
    rw [← neg_sub, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith
  unfold shellKernel
  exact ⟨by positivity, by simpa only [one_pow] using pow_le_pow_left₀ (by positivity) h' k⟩

private noncomputable def shellProfile {n : ℕ} (μ : Measure (Space n)) (k : ℕ) (r : ℝ) : ℝ :=
  Real.exp k * r ^ (2 * k) * averagedProjection μ (2 * k) r

private theorem shellProfile_eq_integral {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (k : ℕ) (r : ℝ) :
    shellProfile μ k r = ∫ x, shellKernel k (radiusScale x) r ∂μ := by
  rw [shellProfile, averagedProjection_even hμ, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  let V := radiusScale x
  have hV : 0 < V := lt_of_lt_of_le zero_lt_one (radiusScale_one_le x)
  have hvpow : V ^ k = Real.exp ((k : ℝ) * Real.log V) := by
    rw [Real.exp_nat_mul, Real.exp_log hV]
  change Real.exp k * r ^ (2 * k) * Real.exp (-(k : ℝ) * (Real.log V + r ^ 2 / V)) =
    (r ^ 2 / V * Real.exp (1 - r ^ 2 / V)) ^ k
  rw [mul_pow, div_pow, ← pow_mul, hvpow, div_eq_mul_inv (r ^ (2 * k)), ← Real.exp_neg,
    ← Real.exp_nat_mul]
  calc
    _ = r ^ (2 * k) * Real.exp ((k : ℝ) + -(k : ℝ) * (Real.log V + r ^ 2 / V)) := by
      rw [Real.exp_add]
      ring
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

private theorem shellProfile_bounds {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (k : ℕ) (r : ℝ) :
    0 ≤ shellProfile μ k r ∧ shellProfile μ k r ≤ 1 := by
  let _ : IsProbabilityMeasure μ := hμ.1
  rw [shellProfile_eq_integral hμ]
  have h (x : Space n) := shellKernel_bounds k (lt_of_lt_of_le zero_lt_one
    (radiusScale_one_le x)) r
  refine ⟨integral_nonneg fun x => (h x).1, ?_⟩
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (μ := μ) (C := 1) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (h x).1]
      exact (h x).2)

private theorem shellProfile_midpoint {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    (hnk : Real.exp (1200 * (k : ℝ)) ≤ n)
    {r s : ℝ} (hr : r ∈ Set.Icc 0 16) (hs : s ∈ Set.Icc 0 16) :
    Real.sqrt (shellProfile μ k r) * Real.sqrt (shellProfile μ k s) ≤
      4 * shellProfile μ k ((r + s) / 2) * Real.exp (-(k : ℝ) * (r - s) ^ 2 / 1024) := by
  let t := (r + s) / 2
  have ht : t ∈ Set.Icc (0 : ℝ) 16 :=
    ⟨by dsimp [t]; linarith [hr.1, hs.1], by dsimp [t]; linarith [hr.2, hs.2]⟩
  have hnonneg {u : ℝ} (hu : u ∈ Set.Icc 0 16) : 0 ≤ averagedProjection μ (2 * k) u :=
    le_trans (by positivity) (averagedProjection_lower hμ hn k hu)
  have hsqrt {u : ℝ} (hu : u ∈ Set.Icc 0 16) :
      Real.sqrt (shellProfile μ k u) =
        Real.sqrt (Real.exp k) * u ^ k * Real.sqrt (averagedProjection μ (2 * k) u) := by
    unfold shellProfile
    rw [Real.sqrt_mul (mul_nonneg (Real.exp_pos _).le (pow_nonneg hu.1 _)),
      Real.sqrt_mul (Real.exp_pos _).le, Nat.mul_comm 2 k, pow_mul,
      Real.sqrt_sq (pow_nonneg hu.1 _)]
  have hrs : r * s ≤ t ^ 2 * Real.exp (-(r - s) ^ 2 / 1024) := by
    have ht₂ : t ^ 2 ≤ 256 := by
      nlinarith [(sq_le_sq₀ ht.1 (by norm_num)).2 ht.2]
    have ht_eq : r * s = t ^ 2 - (r - s) ^ 2 / 4 := by dsimp [t]; ring
    calc
      r * s ≤ t ^ 2 * (1 + (-(r - s) ^ 2 / 1024)) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht₂) (sq_nonneg (r - s))]
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_add_le_exp _) (sq_nonneg _)
  have hpow := pow_le_pow_left₀ (mul_nonneg hr.1 hs.1) hrs k
  rw [mul_pow (t ^ 2), ← pow_mul, ← Real.exp_nat_mul] at hpow
  change _ ≤ 4 * shellProfile μ k t * _
  rw [hsqrt hr, hsqrt hs]
  calc
    _ = (Real.exp k * (r * s) ^ k) *
        (Real.sqrt (averagedProjection μ (2 * k) r) *
          Real.sqrt (averagedProjection μ (2 * k) s)) := by
      rw [mul_pow]
      calc
        _ = (Real.sqrt (Real.exp k)) ^ 2 * (r ^ k * s ^ k) *
            (Real.sqrt (averagedProjection μ (2 * k) r) *
              Real.sqrt (averagedProjection μ (2 * k) s)) := by ring
        _ = _ := by rw [Real.sq_sqrt (Real.exp_pos _).le]
    _ ≤ (Real.exp k * (t ^ (2 * k) * Real.exp ((k : ℝ) * (-(r - s) ^ 2 / 1024)))) *
        (4 * averagedProjection μ (2 * k) t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)
        (averagedProjection_midpoint hμ hn hk hnk hr hs)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (pow_nonneg ht.1 _) (Real.exp_pos _).le))
    _ = _ := by
      unfold shellProfile
      have he : (k : ℝ) * (-(r - s) ^ 2 / 1024) = -(k : ℝ) * (r - s) ^ 2 / 1024 := by ring
      rw [he]
      ring

private theorem shellProfile_concentration {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    (hnk : Real.exp (1200 * (k : ℝ)) ≤ n) :
    ∃ a ∈ Set.Icc (0 : ℝ) 16, ∀ r ∈ Set.Icc (0 : ℝ) 16,
      shellProfile μ k r ≤ 32 * Real.exp (-(k : ℝ) * (r - a) ^ 2 / 512) := by
  let S := shellProfile μ k '' Set.Icc (0 : ℝ) 16
  let M := sSup S
  have hs : ∀ y ∈ S, y ≤ 1 := by
    rintro _ ⟨r, _, rfl⟩
    exact (shellProfile_bounds hμ k r).2
  have hs' : BddAbove S := ⟨1, hs⟩
  have h1 : shellProfile μ k 1 ∈ S := ⟨1, by norm_num, rfl⟩
  have hne : S.Nonempty := ⟨_, h1⟩
  have hM₁ : M ≤ 1 := csSup_le hne hs
  have hM : 0 < M := by
    apply lt_of_lt_of_le _ (le_csSup hs' h1)
    have hg := averagedProjection_lower hμ hn k (r := 1) (by norm_num)
    unfold shellProfile
    have : 0 < averagedProjection μ (2 * k) 1 := (by positivity : 0 < 3 / 4 *
      Real.exp (-260 * (k : ℝ))).trans_le hg
    positivity
  obtain ⟨_, ⟨a, ha, rfl⟩, ham⟩ := exists_lt_of_lt_csSup hne (show M / 2 < M by linarith)
  refine ⟨a, ha, fun r hr => ?_⟩
  let t := (r + a) / 2
  have ht : t ∈ Set.Icc (0 : ℝ) 16 :=
    ⟨by dsimp [t]; linarith [hr.1, ha.1], by dsimp [t]; linarith [hr.2, ha.2]⟩
  have hm : shellProfile μ k t ≤ M := le_csSup hs' ⟨t, ht, rfl⟩
  have hr₀ := (shellProfile_bounds hμ k r).1
  have ha₀ := (shellProfile_bounds hμ k a).1
  let e := Real.exp (-(k : ℝ) * (r - a) ^ 2 / 1024)
  have he : 0 < e := Real.exp_pos _
  have hmid := shellProfile_midpoint hμ hn hk hnk hr ha
  have hhalf : 0 < M / 2 := by positivity
  have hsquare : shellProfile μ k r * (M / 2) ≤ (4 * M * e) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left ham.le hr₀).trans ?_
    have hmul := hmid.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (by norm_num)) he.le)
    have hh := (sq_le_sq₀ (by positivity) (by positivity)).2 hmul
    simpa only [mul_pow, Real.sq_sqrt hr₀, Real.sq_sqrt ha₀] using hh
  have hh : shellProfile μ k r ≤ 32 * M * e ^ 2 := by
    apply (mul_le_mul_iff_right₀ hhalf).mp
    calc
      _ ≤ (4 * M * e) ^ 2 := by simpa only [mul_comm (M / 2)] using hsquare
      _ = _ := by ring
  refine hh.trans ?_
  have heq : e ^ 2 = Real.exp (-(k : ℝ) * (r - a) ^ 2 / 512) := by
    dsimp [e]
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [← heq]
  nlinarith [mul_nonneg (sub_nonneg.mpr hM₁) (sq_nonneg e)]

private theorem shellKernel_local_lower {k : ℕ} (hk : 0 < k) {V : ℝ} (hV : 1 ≤ V)
    {r : ℝ} (hr : r ∈ Set.Icc (Real.sqrt V) (Real.sqrt V + (Real.sqrt (k : ℝ))⁻¹)) :
    Real.exp (-5) ≤ shellKernel k V r := by
  let b := Real.sqrt V
  let d := (Real.sqrt (k : ℝ))⁻¹
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hb : 1 ≤ b := by
    simpa [b] using Real.sqrt_le_sqrt hV
  have hb₂ : b ^ 2 = V := Real.sq_sqrt (by linarith)
  have hd : 0 < d := by positivity
  have hd₁ : d ≤ 1 := by
    simpa [d] using inv_anti₀ (by norm_num : (0 : ℝ) < 1)
      (by simpa using Real.sqrt_le_sqrt hk₁ : 1 ≤ Real.sqrt (k : ℝ))
  have hd₂ : (k : ℝ) * d ^ 2 = 1 := by
    dsimp [d]
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg k), mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne')]
  have hratio : 1 ≤ r / b ∧ r / b ≤ 1 + d := by
    constructor
    · apply (le_div_iff₀ (by positivity : 0 < b)).2
      simpa using hr.1
    · apply (div_le_iff₀ (by positivity : 0 < b)).2
      nlinarith [hr.2, mul_nonneg hd.le (sub_nonneg.mpr hb)]
  have hz : r ^ 2 / V = (r / b) ^ 2 := by rw [div_pow, hb₂]
  let u := r ^ 2 / V - 1
  have hu : 0 ≤ u := by
    dsimp [u]
    rw [hz]
    nlinarith [hratio.1]
  have hu' : u ≤ 3 * d := by
    dsimp [u]
    rw [hz]
    have hsq := (sq_le_sq₀ (by linarith [hratio.1] : 0 ≤ r / b) (by positivity)).2 hratio.2
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd₁)]
  have hlog : -(u ^ 2) / 2 ≤ Real.log (1 + u) - u := by
    have h := Real.le_log_one_add_of_nonneg hu
    refine le_trans ?_ (sub_le_sub_right h u)
    have h' : 2 * u / (u + 2) - u = -(u ^ 2) / (u + 2) := by
      field_simp
      ring
    rw [h']
    apply (le_div_iff₀ (by positivity : 0 < u + 2)).2
    nlinarith [mul_nonneg hu (sq_nonneg u)]
  have henergy : (k : ℝ) * (u ^ 2) ≤ 9 := by
    have h := (sq_le_sq₀ hu (by positivity)).2 hu'
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]
  have hu_eq : r ^ 2 / V = 1 + u := by dsimp [u]; ring
  unfold shellKernel
  rw [hu_eq, ← Real.exp_log (show 0 < 1 + u by positivity), ← Real.exp_add, ← Real.exp_nat_mul]
  rw [Real.exp_log (show 0 < 1 + u by positivity)]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) k)]

private theorem integral_sq_Icc_lower (a b d : ℝ) (hd : 0 ≤ d) :
    d * (b - a) ^ 2 / 4 ≤ ∫ r in Set.Icc b (b + d), (r - a) ^ 2 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : b ≤ b + d)]
  rw [intervalIntegral.integral_comp_sub_right (fun r : ℝ => r ^ 2) a, integral_pow]
  nlinarith [mul_nonneg hd (sq_nonneg (3 * (b - a) + 2 * d))]

private theorem integral_shellKernel_local {k : ℕ} (hk : 0 < k) {V : ℝ}
    (hV : 1 ≤ V) (hV' : V ≤ 145) (a : ℝ) :
    (Real.exp (-5) * (Real.sqrt (k : ℝ))⁻¹ / 4) * (Real.sqrt V - a) ^ 2 ≤
      ∫ r in Set.Icc (0 : ℝ) 16, (r - a) ^ 2 * shellKernel k V r := by
  let b := Real.sqrt V
  let d := (Real.sqrt (k : ℝ))⁻¹
  have hd : 0 ≤ d := by positivity
  have hd₁ : d ≤ 1 := by
    have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simpa [d] using inv_anti₀ (by norm_num : (0 : ℝ) < 1)
      (by simpa using Real.sqrt_le_sqrt hk₁ : 1 ≤ Real.sqrt (k : ℝ))
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb' : b ≤ 13 := by
    apply (Real.sqrt_le_iff).2
    norm_num
    linarith
  have hs : Set.Icc b (b + d) ⊆ Set.Icc (0 : ℝ) 16 := by
    intro x hx
    exact ⟨hb.trans hx.1, hx.2.trans (by linarith)⟩
  have hc : Continuous (fun r : ℝ => (r - a) ^ 2 * shellKernel k V r) := by
    unfold shellKernel
    fun_prop
  have hpos (r : ℝ) : 0 ≤ (r - a) ^ 2 * shellKernel k V r :=
    mul_nonneg (sq_nonneg _) (shellKernel_bounds k (by linarith) r).1
  calc
    _ = Real.exp (-5) * (d * (b - a) ^ 2 / 4) := by dsimp [b, d]; ring
    _ ≤ Real.exp (-5) * ∫ r in Set.Icc b (b + d), (r - a) ^ 2 :=
      mul_le_mul_of_nonneg_left (integral_sq_Icc_lower a b d hd) (Real.exp_pos _).le
    _ ≤ ∫ r in Set.Icc b (b + d), (r - a) ^ 2 * shellKernel k V r := by
      rw [← integral_const_mul]
      apply setIntegral_mono_on (by exact (by fun_prop : Continuous (fun r : ℝ =>
        Real.exp (-5) * (r - a) ^ 2)).integrableOn_Icc) hc.integrableOn_Icc measurableSet_Icc
      intro r hr
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (shellKernel_local_lower hk hV hr) (sq_nonneg _)
    _ ≤ _ := setIntegral_mono_set hc.integrableOn_Icc
      (Filter.Eventually.of_forall hpos) (Filter.Eventually.of_forall hs)

private theorem integral_gaussian_weight_upper {k : ℕ} (hk : 0 < k) (a : ℝ) :
    (∫ r in Set.Icc (0 : ℝ) 16, (r - a) ^ 2 * (32 *
        Real.exp (-(k : ℝ) * (r - a) ^ 2 / 512))) ≤
      (32768 * Real.sqrt (1024 * Real.pi)) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
  let b : ℝ := (k : ℝ) / 1024
  have hb : 0 < b := by positivity
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let g (r : ℝ) := 32 / b * Real.exp (-b * (r - a) ^ 2)
  have hgc : Continuous g := by unfold g; fun_prop
  have he : ∀ r : ℝ, (r - a) ^ 2 * (32 * Real.exp (-(k : ℝ) * (r - a) ^ 2 / 512)) ≤
      g r := by
    intro r
    let u := b * (r - a) ^ 2
    have hu : u ≤ Real.exp u := by linarith [one_add_le_exp u]
    have he₁ : -(k : ℝ) * (r - a) ^ 2 / 512 = -u + -u := by dsimp [u, b]; ring
    have he₂ : -b * (r - a) ^ 2 = -u := by dsimp [u]; ring
    dsimp only [g]
    rw [he₁, Real.exp_add, he₂]
    apply (mul_le_mul_iff_right₀ hb).mp
    have hcancel : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hdiv : 32 / b * b = 32 := div_mul_cancel₀ _ hb.ne'
    calc
      _ = u * (32 * Real.exp (-u) * Real.exp (-u)) := by dsimp [u]; ring
      _ ≤ Real.exp u * (32 * Real.exp (-u) * Real.exp (-u)) :=
        mul_le_mul_of_nonneg_right hu (by positivity)
      _ = (32 / b * b) * (Real.exp u * Real.exp (-u)) * Real.exp (-u) := by rw [hdiv]; ring
      _ = _ := by rw [hcancel, mul_one]; ring
  have hgi : Integrable g := by
    let f (r : ℝ) := Real.exp (-b * r ^ 2)
    have hi : Integrable f := integrable_exp_neg_mul_sq hb
    have hp := measurePreserving_add_right (volume : Measure ℝ) (-a)
    have h : Integrable (fun r => f (r + -a)) :=
      hp.integrable_comp_of_integrable hi
    simpa only [g, f, sub_eq_add_neg] using h.const_mul (32 / b)
  calc
    _ ≤ ∫ r in Set.Icc (0 : ℝ) 16, g r := by
      apply setIntegral_mono_on (by exact (by fun_prop : Continuous (fun r : ℝ =>
        (r - a) ^ 2 * (32 * Real.exp (-(k : ℝ) * (r - a) ^ 2 / 512)))).integrableOn_Icc)
        hgc.integrableOn_Icc measurableSet_Icc
      exact fun r _ => he r
    _ ≤ ∫ r, g r := setIntegral_le_integral hgi (Filter.Eventually.of_forall fun r => by
      unfold g
      positivity)
    _ = _ := by
      dsimp only [g]
      rw [integral_const_mul,
        integral_sub_right_eq_self (fun r : ℝ => Real.exp (-b * r ^ 2)) a,
        integral_gaussian]
      have h : Real.pi / b = (1024 * Real.pi) / (k : ℝ) := by dsimp [b]; ring
      rw [h, Real.sqrt_div (by positivity)]
      dsimp [b]
      ring

private theorem continuous_radiusScale (n : ℕ) : Continuous (radiusScale (n := n)) := by
  change Continuous (fun x : Space n => radiusScale x)
  simp_rw [radiusScale_eq]
  exact continuous_const.add ((continuous_normalizedRadius n).pow 2)

-- Integrate the kernel around its maximum to control the second moment for radii up to 12.
private theorem integral_shell_compact {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    (hnk : Real.exp (1200 * (k : ℝ)) ≤ n) :
    ∃ a ∈ Set.Icc (0 : ℝ) 16,
      (∫ x in {x | normalizedRadius x ≤ 12}, (Real.sqrt (radiusScale x) - a) ^ 2 ∂μ) ≤
        (4 * Real.exp 5 * (32768 * Real.sqrt (1024 * Real.pi))) / (k : ℝ) := by
  let _ : IsProbabilityMeasure μ := hμ.1
  obtain ⟨a, ha, h⟩ := shellProfile_concentration hμ hn hk hnk
  refine ⟨a, ha, ?_⟩
  let I := Set.Icc (0 : ℝ) 16
  let s : Set (Space n) := {x | normalizedRadius x ≤ 12}
  let G (p : ℝ × Space n) :=
    (p.1 - a) ^ 2 * shellKernel k (radiusScale p.2) p.1
  let ν := volume.restrict I
  let c : ℝ := Real.exp (-5) * (Real.sqrt (k : ℝ))⁻¹ / 4
  have hc : 0 < c := by positivity
  have hG : Continuous G := by
    unfold G shellKernel
    have hV := (continuous_radiusScale n).comp
      (continuous_snd : Continuous (Prod.snd : ℝ × Space n → _))
    have hd := (continuous_fst.pow 2).div hV
      (fun p => ne_of_gt (lt_of_lt_of_le zero_lt_one (radiusScale_one_le p.2)))
    exact ((continuous_fst.sub continuous_const).pow 2).mul
      ((hd.mul (Real.continuous_exp.comp (continuous_const.sub hd))).pow k)
  have hG₀ (p : ℝ × Space n) : 0 ≤ G p :=
    mul_nonneg (sq_nonneg _) (shellKernel_bounds k (by linarith [radiusScale_one_le p.2]) p.1).1
  have hGi : Integrable G (ν.prod μ) := by
    have hi : Integrable (fun r : ℝ => (r - a) ^ 2) ν :=
      (by fun_prop : Continuous (fun r : ℝ => (r - a) ^ 2)).integrableOn_Icc
    apply (hi.comp_fst μ).mono' hG.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_of_nonneg (hG₀ p)]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (shellKernel_bounds k (by linarith [radiusScale_one_le p.2]) p.1).2
  have hsm : MeasurableSet s :=
    measurableSet_le (continuous_normalizedRadius n).measurable measurable_const
  have hcomp :
      c * (∫ x in s, (Real.sqrt (radiusScale x) - a) ^ 2 ∂μ) ≤
        ∫ x, (∫ r, G (r, x) ∂ν) ∂μ := by
    rw [← integral_const_mul, ← integral_indicator hsm]
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun x => Set.indicator_nonneg
        (fun _ _ => mul_nonneg hc.le (sq_nonneg _)) x
    · exact hGi.integral_prod_right
    · refine Filter.Eventually.of_forall fun x => ?_
      classical
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        change normalizedRadius x ≤ 12 at hx
        have hV : radiusScale x ≤ 145 := by
          rw [radiusScale_eq]
          nlinarith [(sq_le_sq₀ (normalizedRadius_nonneg x) (by norm_num)).2 hx]
        exact integral_shellKernel_local hk (radiusScale_one_le x) hV a
      · rw [Set.indicator_of_notMem hx]
        exact integral_nonneg fun r => hG₀ (r, x)
  have hleft (r : ℝ) : (∫ x, G (r, x) ∂μ) = (r - a) ^ 2 * shellProfile μ k r := by
    simp only [G, integral_const_mul, shellProfile_eq_integral hμ]
  have hup :
      (∫ x, (∫ r, G (r, x) ∂ν) ∂μ) ≤
        (32768 * Real.sqrt (1024 * Real.pi)) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
    rw [← integral_integral_swap hGi]
    refine le_trans ?_ (integral_gaussian_weight_upper hk a)
    change (∫ r in I, (∫ x, G (r, x) ∂μ)) ≤ _
    apply setIntegral_mono_on hGi.integral_prod_left
      (by exact (by fun_prop : Continuous (fun r : ℝ =>
        (r - a) ^ 2 * (32 * Real.exp (-(k : ℝ) * (r - a) ^ 2 / 512)))).integrableOn_Icc)
      measurableSet_Icc
    intro r hr
    rw [hleft]
    exact mul_le_mul_of_nonneg_left (h r hr) (sq_nonneg _)
  have hmul := hcomp.trans hup
  apply (mul_le_mul_iff_right₀ hc).mp
  refine hmul.trans_eq ?_
  dsimp [c]
  rw [Real.exp_neg]
  field_simp

private def radiusTailSet {n : ℕ} (r : ℝ) : Set (Space n) :=
  {x | r < normalizedRadius x}

private theorem measurableSet_radiusTailSet (n : ℕ) (r : ℝ) :
    MeasurableSet (radiusTailSet (n := n) r) :=
  measurableSet_lt measurable_const (continuous_normalizedRadius n).measurable

private theorem radiusTailSet_anti {n : ℕ} {r s : ℝ} (h : r ≤ s) :
    radiusTailSet (n := n) s ⊆ radiusTailSet r :=
  fun _ hx => lt_of_le_of_lt h hx

private theorem normalizedRadius_tail_triple {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (hn : 0 < n) {r : ℝ} (hr : 4 ≤ r) :
    μ (radiusTailSet (3 * r)) ≤ (2 * μ (radiusTailSet 4)) * μ (radiusTailSet r) := by
  let _ : IsProbabilityMeasure μ := hμ.1
  let d := Real.sqrt (n : ℝ)
  have hd : 0 < d := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have htail (t : ℝ) : {x : Space n | t * d < ‖x‖} = radiusTailSet t := by
    ext x
    exact (lt_div_iff₀ hd).symm
  have hball : {x : Space n | ‖x‖ ≤ r * d} = (radiusTailSet r)ᶜ := by
    ext x
    change ‖x‖ ≤ r * d ↔ ¬ r < ‖x‖ / d
    rw [not_lt, div_le_iff₀ hd]
  have ih := norm_tail_interpolation hμ (a := 3) (by norm_num) (r * d)
  rw [← mul_assoc, htail, htail, hball] at ih
  have hReal : (μ.real (radiusTailSet (3 * r))) ^ (1 / 2 : ℝ) *
      ((1 - μ.real (radiusTailSet r)) ^ (1 / 2 : ℝ)) ≤ μ.real (radiusTailSet r) := by
    have h := ENNReal.toReal_mono (measure_ne_top μ _) ih
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h
    change (μ.real (radiusTailSet (3 * r))) ^ (1 - (3 - 1) / (3 + 1)) *
      (μ.real (radiusTailSet r)ᶜ) ^ ((3 - 1) / (3 + 1)) ≤ μ.real (radiusTailSet r) at h
    rw [measureReal_compl (measurableSet_radiusTailSet n r), probReal_univ] at h
    rw [show (1 : ℝ) - (3 - 1) / (3 + 1) = 1 / 2 by norm_num,
      show ((3 : ℝ) - 1) / (3 + 1) = 1 / 2 by norm_num] at h
    exact h
  have h4 := normalizedRadius_tail hμ hn (by norm_num : (0 : ℝ) ≤ 4)
  change (4 : ℝ) ^ 2 * μ.real (radiusTailSet 4) ≤ 1 at h4
  have hp := measureReal_mono (μ := μ) (radiusTailSet_anti (n := n) hr)
  have hp₀ : 0 ≤ μ.real (radiusTailSet r) := ENNReal.toReal_nonneg
  have hp₁ : 1 / 2 ≤ 1 - μ.real (radiusTailSet r) := by linarith
  have hw₀ : 0 ≤ μ.real (radiusTailSet (3 * r)) := ENNReal.toReal_nonneg
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hReal
  have hh := pow_le_pow_left₀
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hReal 2
  rw [mul_pow, Real.sq_sqrt hw₀, Real.sq_sqrt (by linarith)] at hh
  have hB : μ.real (radiusTailSet (3 * r)) ≤ 2 * μ.real (radiusTailSet r) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hp₁ hw₀]
  have hD : μ.real (radiusTailSet (3 * r)) ≤ 2 * μ.real (radiusTailSet 4) *
      μ.real (radiusTailSet r) := by
    nlinarith [mul_le_mul_of_nonneg_right hp hp₀]
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (by finiteness)).mp
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, measureReal_def] using hD

private theorem normalizedRadius_tail_integral {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (hn : 0 < n) :
    (∫ x in radiusTailSet 12, normalizedRadius x ^ 2 ∂μ) ≤ 18 * μ.real (radiusTailSet 4) := by
  let _ : IsProbabilityMeasure μ := hμ.1
  let s := radiusTailSet (n := n) 12
  let f (x : Space n) := normalizedRadius x ^ 2
  let g := s.indicator f
  have hs := measurableSet_radiusTailSet n 12
  have hf₀ : ∀ x : Space n, 0 ≤ f x := fun _ => sq_nonneg _
  have hf := (normalizedRadius_secondMoment hμ hn).1
  have hg : Integrable g μ := hf.indicator hs
  have hg₀ : ∀ x : Space n, 0 ≤ g x := fun x =>
    Set.indicator_nonneg (fun y _ => hf₀ y) x
  have h9f : Integrable (fun x => 9 * f x) μ := hf.const_mul 9
  have h9f₀ : ∀ x : Space n, 0 ≤ 9 * f x := fun x => mul_nonneg (by norm_num) (hf₀ x)
  have htail (t : ℝ) (ht : 0 < t) :
      μ {x | t < g x} ≤ (2 * μ (radiusTailSet 4)) * μ {x | t < 9 * f x} := by
    let r := max 4 (Real.sqrt t / 3)
    have hr : 4 ≤ r := le_max_left _ _
    have hr₂ : 3 * r = max 12 (Real.sqrt t) := by
      dsimp [r]
      rw [mul_max_of_nonneg 4 (Real.sqrt t / 3) (by norm_num : 0 ≤ (3 : ℝ))]
      congr 1 <;> ring
    have hsq (x : Space n) : t < f x ↔ Real.sqrt t < normalizedRadius x := by
      have h := sq_lt_sq₀ (Real.sqrt_nonneg t) (normalizedRadius_nonneg x)
      rwa [Real.sq_sqrt ht.le] at h
    have hsub : {x | t < g x} ⊆ radiusTailSet (3 * r) := by
      intro x hx
      classical
      have hm : x ∈ s := by
        by_contra h
        change t < s.indicator f x at hx
        rw [Set.indicator_of_notMem h] at hx
        linarith
      change t < s.indicator f x at hx
      rw [Set.indicator_of_mem hm] at hx
      change 3 * r < normalizedRadius x
      rw [hr₂, max_lt_iff]
      exact ⟨hm, (hsq x).1 hx⟩
    have hsup : radiusTailSet r ⊆ {x | t < 9 * f x} := by
      intro x hx
      have hx' := lt_of_le_of_lt (show Real.sqrt t / 3 ≤ r from le_max_right _ _) hx
      have H : Real.sqrt t < 3 * normalizedRadius x := by linarith
      have H' := (sq_lt_sq₀ (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num) (normalizedRadius_nonneg x))).2 H
      rw [Real.sq_sqrt ht.le] at H'
      change t < 9 * normalizedRadius x ^ 2
      nlinarith
    refine (measure_mono hsub).trans ((normalizedRadius_tail_triple hμ hn hr).trans ?_)
    gcongr
  have hl :
      (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤
        (2 * μ (radiusTailSet 4)) * ∫⁻ x, ENNReal.ofReal (9 * f x) ∂μ := by
    rw [lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall hg₀) hg.aemeasurable,
      lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall h9f₀) h9f.aemeasurable,
      ← lintegral_const_mul' _ _ (by finiteness)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact htail t ht
  rw [← ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall hg₀),
    ← ofReal_integral_eq_lintegral_ofReal h9f (Filter.Eventually.of_forall h9f₀),
    integral_const_mul, (normalizedRadius_secondMoment hμ hn).2, mul_one] at hl
  have h := ENNReal.toReal_mono (by finiteness) hl
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (9 : ℝ)),
    ENNReal.toReal_ofReal (integral_nonneg hg₀), integral_indicator hs] at h
  simp only [f, ENNReal.toReal_ofNat] at h
  rw [show (2 : ℝ) * (μ (radiusTailSet 4)).toReal * 9 =
    18 * (μ (radiusTailSet 4)).toReal by ring] at h
  exact h

private theorem integral_radiusScale {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (hn : 0 < n) :
    Integrable (radiusScale (n := n)) μ ∧ (∫ x, radiusScale x ∂μ) = 2 := by
  let _ : IsProbabilityMeasure μ := hμ.1
  obtain ⟨hi, hm⟩ := normalizedRadius_secondMoment hμ hn
  have he : radiusScale (n := n) = fun x => 1 + normalizedRadius x ^ 2 := funext radiusScale_eq
  rw [he]
  refine ⟨(integrable_const _).add hi, ?_⟩
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul, hm]
  norm_num

private theorem integral_sqrtScale_sub_sq {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (hn : 0 < n) (a : ℝ) :
    Integrable (fun x => (Real.sqrt (radiusScale x) - a) ^ 2) μ ∧
    (∫ x, (Real.sqrt (radiusScale x) - a) ^ 2 ∂μ) =
      2 + a ^ 2 - 2 * a * ∫ x, Real.sqrt (radiusScale x) ∂μ := by
  let _ : IsProbabilityMeasure μ := hμ.1
  obtain ⟨hi, hm⟩ := integral_radiusScale hμ hn
  have hS : Integrable (fun x => Real.sqrt (radiusScale x)) μ := by
    apply hi.mono' (Real.continuous_sqrt.comp (continuous_radiusScale n)).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun x => ?_
    change ‖Real.sqrt (radiusScale x)‖ ≤ radiusScale x
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_self_iff.mpr (Or.inr (radiusScale_one_le x))
  have he : (fun x : Space n => (Real.sqrt (radiusScale x) - a) ^ 2) =
      fun x => (radiusScale x + a ^ 2) - (2 * a) * Real.sqrt (radiusScale x) := by
    ext x
    nlinarith [Real.sq_sqrt (le_trans zero_le_one (radiusScale_one_le x))]
  rw [he]
  have h₁ : Integrable (fun x => radiusScale x + a ^ 2) μ := hi.add (integrable_const (a ^ 2))
  have h₂ := hS.const_mul (2 * a)
  refine ⟨h₁.sub h₂, ?_⟩
  rw [integral_sub h₁ h₂, integral_add hi (integrable_const _), integral_const, integral_const_mul,
    hm, probReal_univ, one_smul]

private theorem normalizedRadius_full_bound {n : ℕ} {μ : Measure (Space n)}
    (hμ : IsIsotropicLogConcave μ) (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    (hnk : Real.exp (1200 * (k : ℝ)) ≤ n) :
    (∫ x, (normalizedRadius x - 1) ^ 2 ∂μ) ≤
      (43200 * (4 * Real.exp 5 * (32768 * Real.sqrt (1024 * Real.pi)))) / (k : ℝ) := by
  let _ : IsProbabilityMeasure μ := hμ.1
  obtain ⟨a, ha, hcompact⟩ := integral_shell_compact hμ hn hk hnk
  let s := radiusTailSet (n := n) 12
  let H (b : ℝ) (x : Space n) := (Real.sqrt (radiusScale x) - b) ^ 2
  let e := (4 * Real.exp 5 * (32768 * Real.sqrt (1024 * Real.pi))) / (k : ℝ)
  have he : 0 ≤ e := by positivity
  have hs := measurableSet_radiusTailSet n 12
  have hcomp_eq : sᶜ = {x | normalizedRadius x ≤ 12} := by
    ext x
    simp [s, radiusTailSet]
  have hcomp : (∫ x in sᶜ, H a x ∂μ) ≤ e := by
    rw [hcomp_eq]
    exact hcompact
  let u := radiusTailSet (n := n) 4 \ s
  have hu : MeasurableSet u := (measurableSet_radiusTailSet n 4).diff hs
  have hmass : μ.real u ≤ 8 * e := by
    have hi := (integral_sqrtScale_sub_sq hμ hn a).1
    have hc (x : Space n) : 0 ≤ H a x := sq_nonneg _
    by_cases ha₃ : a ≤ 3
    · have hu' : u ⊆ sᶜ := fun _ hx => hx.2
      have hμu : (μ.restrict sᶜ).real u = μ.real u := by
        rw [measureReal_def, Measure.restrict_apply hu, Set.inter_eq_left.mpr hu']
        rfl
      have hbelow := integral_indicator_lower (μ := μ.restrict sᶜ) hu hi.integrableOn hc
        (c := 1) (by
          intro x hx
          have hR : 4 < normalizedRadius x := hx.1
          have hS : normalizedRadius x ≤ Real.sqrt (radiusScale x) := by
            apply (Real.le_sqrt (normalizedRadius_nonneg x) (by linarith [radiusScale_one_le x])).2
            rw [radiusScale_eq]
            linarith
          change 1 ≤ (Real.sqrt (radiusScale x) - a) ^ 2
          nlinarith [sq_nonneg (Real.sqrt (radiusScale x) - a - 1)])
      rw [hμu, one_mul] at hbelow
      linarith
    · let v : Set (Space n) := {x | normalizedRadius x ≤ 2}
      have hv : MeasurableSet v :=
        measurableSet_le (continuous_normalizedRadius n).measurable measurable_const
      have hv' : v ⊆ sᶜ := by
        rw [hcomp_eq]
        exact fun x hx => (show normalizedRadius x ≤ 2 from hx).trans (by norm_num)
      have hμv : (μ.restrict sᶜ).real v = μ.real v := by
        rw [measureReal_def, Measure.restrict_apply hv, Set.inter_eq_left.mpr hv']
        rfl
      have hbelow := integral_indicator_lower (μ := μ.restrict sᶜ) hv hi.integrableOn hc
        (c := 1 / 4) (by
          intro x hx
          have hR : normalizedRadius x ≤ 2 := hx
          have hV : radiusScale x ≤ 5 := by
            rw [radiusScale_eq]
            nlinarith [(sq_le_sq₀ (normalizedRadius_nonneg x) (by norm_num)).2 hR]
          have hS := Real.sqrt_le_sqrt (hV.trans (by norm_num : (5 : ℝ) ≤ (5 / 2) ^ 2))
          rw [Real.sqrt_sq (by norm_num : 0 ≤ (5 / 2 : ℝ))] at hS
          change 1 / 4 ≤ (Real.sqrt (radiusScale x) - a) ^ 2
          nlinarith [sq_nonneg (a - Real.sqrt (radiusScale x) - 1 / 2)])
      rw [hμv] at hbelow
      have hvB : 3 / 4 ≤ μ.real v := normalizedRadius_ball hμ hn
      have huB : μ.real u ≤ 1 := measureReal_le_one
      linarith
  let p := μ.real (radiusTailSet (n := n) 4)
  have hp₀ : 0 ≤ p := ENNReal.toReal_nonneg
  have hp₁ : 16 * p ≤ 1 := by
    have h := normalizedRadius_tail hμ hn (by norm_num : (0 : ℝ) ≤ 4)
    change (4 : ℝ) ^ 2 * p ≤ 1 at h
    norm_num at h
    exact h
  have htail := normalizedRadius_tail_triple hμ hn (r := 4) le_rfl
  norm_num at htail
  have htail' : μ.real s ≤ 2 * p ^ 2 := by
    have h := ENNReal.toReal_mono (by finiteness) htail
    simpa only [s, p, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofNat, pow_two, mul_assoc]
      using h
  have hdiff : μ.real u = p - μ.real s :=
    measureReal_sdiff (radiusTailSet_anti (by norm_num : (4 : ℝ) ≤ 12)) hs
  have hp : p ≤ 16 * e := by
    rw [hdiff] at hmass
    nlinarith [mul_nonneg hp₀ (show 0 ≤ 1 - 4 * p by linarith)]
  have ha₀ : 0 ≤ a := ha.1
  have ha₂ : a ^ 2 ≤ 256 := by nlinarith [(sq_le_sq₀ ha.1 (by norm_num)).2 ha.2]
  have hbig : (∫ x in s, H a x ∂μ) ≤ 4 * (18 * p) := by
    calc
      _ ≤ ∫ x in s, 4 * normalizedRadius x ^ 2 ∂μ := by
        apply setIntegral_mono_on (integral_sqrtScale_sub_sq hμ hn a).1.integrableOn
          (((normalizedRadius_secondMoment hμ hn).1.const_mul 4).integrableOn) hs
        intro x hx
        have hR : 12 < normalizedRadius x := hx
        have hR₂ : 144 ≤ normalizedRadius x ^ 2 := by
          nlinarith [(sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 12) (normalizedRadius_nonneg x)).2 hR.le]
        have hS₂ := Real.sq_sqrt (le_trans zero_le_one (radiusScale_one_le x))
        rw [radiusScale_eq] at hS₂
        change (Real.sqrt (radiusScale x) - a) ^ 2 ≤ 4 * normalizedRadius x ^ 2
        rw [radiusScale_eq]
        nlinarith [mul_nonneg ha₀ (Real.sqrt_nonneg (1 + normalizedRadius x ^ 2))]
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (normalizedRadius_tail_integral hμ hn) (by norm_num)
  have htot : (∫ x, H a x ∂μ) ≤ 1200 * e := by
    rw [← integral_add_compl hs (integral_sqrtScale_sub_sq hμ hn a).1]
    linarith
  let m := ∫ x, Real.sqrt (radiusScale x) ∂μ
  let b := Real.sqrt (2 : ℝ)
  have hb₂ : b ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hm₀ : 0 ≤ m := integral_nonneg fun _ => Real.sqrt_nonneg _
  have hmB : m ≤ b := by
    have h := (integral_sqrtScale_sub_sq hμ hn m).2
    have hn₀ : 0 ≤ ∫ x, H m x ∂μ := integral_nonneg fun _ => sq_nonneg _
    change (∫ x, H m x ∂μ) = 2 + m ^ 2 - 2 * m * m at h
    apply (sq_le_sq₀ hm₀ (Real.sqrt_nonneg _)).1
    nlinarith
  have hab : (b - a) ^ 2 ≤ ∫ x, H a x ∂μ := by
    have h := (integral_sqrtScale_sub_sq hμ hn a).2
    change (∫ x, H a x ∂μ) = 2 + a ^ 2 - 2 * a * m at h
    nlinarith [mul_nonneg ha₀ (sub_nonneg.mpr hmB)]
  have hcenter : (∫ x, H b x ∂μ) ≤ 4 * (1200 * e) := by
    calc
      _ ≤ ∫ x, (2 * H a x + 2 * (a - b) ^ 2) ∂μ := by
        apply integral_mono (integral_sqrtScale_sub_sq hμ hn b).1
          (((integral_sqrtScale_sub_sq hμ hn a).1.const_mul 2).add (integrable_const _))
        intro x
        change (Real.sqrt (radiusScale x) - b) ^ 2 ≤
          2 * (Real.sqrt (radiusScale x) - a) ^ 2 + 2 * (a - b) ^ 2
        nlinarith [sq_nonneg (Real.sqrt (radiusScale x) - 2 * a + b)]
      _ ≤ _ := by
        rw [integral_add ((integral_sqrtScale_sub_sq hμ hn a).1.const_mul 2) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
        nlinarith
  have Hpt (x : Space n) : (normalizedRadius x - 1) ^ 2 ≤ 9 * H b x := by
    let r := normalizedRadius x
    let z := Real.sqrt (radiusScale x)
    have hr : 0 ≤ r := normalizedRadius_nonneg x
    have hz₂ : z ^ 2 = 1 + r ^ 2 := by
      dsimp [z, r]
      rw [Real.sq_sqrt (le_trans zero_le_one (radiusScale_one_le x)), radiusScale_eq]
    have hz : z ≤ 1 + r := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).1
      nlinarith
    have hb' : b ≤ 2 := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
      nlinarith
    have hsum : (z + b) ^ 2 ≤ 9 * (r + 1) ^ 2 := by
      have hh : z + b ≤ 3 * (r + 1) := by linarith
      have h₀ : 0 ≤ z + b := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith [(sq_le_sq₀ h₀ (by linarith)).2 hh]
    change (r - 1) ^ 2 ≤ 9 * (z - b) ^ 2
    apply (mul_le_mul_iff_right₀ (show 0 < (r + 1) ^ 2 by positivity)).mp
    calc
      _ = (z - b) ^ 2 * (z + b) ^ 2 := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        nlinarith
      _ ≤ _ := by
        calc
          _ ≤ (z - b) ^ 2 * (9 * (r + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (sq_nonneg (z - b))
          _ = _ := by ring
  calc
    _ ≤ ∫ x, 9 * H b x ∂μ := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x => sq_nonneg (normalizedRadius x - 1))
      ((integral_sqrtScale_sub_sq hμ hn b).1.const_mul 9) (Filter.Eventually.of_forall Hpt)
    _ ≤ _ := by
      rw [integral_const_mul]
      calc
        _ ≤ 9 * (4 * (1200 * e)) := mul_le_mul_of_nonneg_left hcenter (by norm_num)
        _ = _ := by dsimp [e]; ring

/-- **Klartag's first thin-shell bound.** There are a real $C > 0$ and a natural number
$N \ge 3$ such that for every natural number $n \ge N$ the thin-shell width
$\sigma_n \in [0, \infty]$ of dimension $n$ satisfies $\sigma_n \le C \sqrt{n / \log n}$.

This is Klartag's first bound in the weaker form tabulated by the optimization catalogue.

Source: Klartag, Invent. Math. 168 (2007), 91--131; catalogue `constants/20a.md`. -/
public theorem klartag2007a_width_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      thinShellWidth n ≤ ENNReal.ofReal (C * Real.sqrt ((n : ℝ) / Real.log n))
    := by
  let B : ℝ := 43200 * (4 * Real.exp 5 * (32768 * Real.sqrt (1024 * Real.pi)))
  have hB : 0 < B := by positivity
  let N := max 3 ⌈Real.exp 2400⌉₊
  refine ⟨Real.sqrt (2400 * B), by positivity, N, le_max_left _ _, ?_⟩
  intro n hn
  have hn₀ : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) ((le_max_left 3 _).trans hn)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn₀
  have hn' : Real.exp 2400 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 _).trans hn)
  have hlog : 2400 ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le hnR).mpr hn'
  have hlog₀ : 0 < Real.log (n : ℝ) := by linarith
  let k : ℕ := ⌊Real.log (n : ℝ) / 1200⌋₊
  have hk₁ : (k : ℝ) ≤ Real.log (n : ℝ) / 1200 :=
    Nat.floor_le (by positivity)
  have hk₂ : Real.log (n : ℝ) / 1200 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : 0 < k := by
    by_contra h
    have h0 : k = 0 := Nat.eq_zero_of_not_pos h
    simp only [h0, Nat.cast_zero, zero_add] at hk₂
    linarith
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hkR₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnk : Real.exp (1200 * (k : ℝ)) ≤ n := (Real.le_log_iff_exp_le hnR).mp (by linarith)
  have hlk : Real.log (n : ℝ) ≤ 2400 * (k : ℝ) := by linarith
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 2400 * B)]
  apply width_le_sqrt_of_lintegral_bound (by positivity)
  intro μ hμ
  let _ : IsProbabilityMeasure μ := hμ.1
  have hi : Integrable (fun x => (normalizedRadius x - 1) ^ 2) μ := by
    have h := (normalizedRadius_secondMoment hμ hn₀).1.add (integrable_const (1 : ℝ))
    apply h.mono'
      (((continuous_normalizedRadius n).sub continuous_const).pow 2).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun x => ?_
    change ‖(normalizedRadius x - 1) ^ 2‖ ≤ normalizedRadius x ^ 2 + 1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [normalizedRadius_nonneg x]
  have hmul (x : Space n) : (‖x‖ - Real.sqrt (n : ℝ)) ^ 2 =
      (n : ℝ) * (normalizedRadius x - 1) ^ 2 := by
    have hh : Real.sqrt (n : ℝ) * (normalizedRadius x - 1) = ‖x‖ - Real.sqrt (n : ℝ) := by
      unfold normalizedRadius
      field_simp [(Real.sqrt_pos.2 hnR).ne']
    rw [← hh, mul_pow, Real.sq_sqrt hnR.le]
  simp_rw [hmul]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
    (Filter.Eventually.of_forall fun x => mul_nonneg hnR.le (sq_nonneg (normalizedRadius x - 1))),
    integral_const_mul]
  apply ENNReal.ofReal_le_ofReal
  have hb := normalizedRadius_full_bound hμ hn₀ hk hnk
  change (∫ x, (normalizedRadius x - 1) ^ 2 ∂μ) ≤ B / (k : ℝ) at hb
  calc
    _ ≤ (n : ℝ) * (B / (k : ℝ)) := mul_le_mul_of_nonneg_left hb hnR.le
    _ ≤ (n : ℝ) * (2400 * B / Real.log (n : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hnR.le
      apply (div_le_div_iff₀ hkR hlog₀).mpr
      nlinarith [mul_le_mul_of_nonneg_left hlk hB.le]
    _ = _ := by ring

end MathlibExt.Probability.ThinShell
