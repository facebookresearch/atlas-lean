/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.FourierDecay
public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.FourierSeries
public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.SmallDivisors

/-!
# The cohomological equation of the Weyl function

For coupling less than one and a frequency which is not well approximated by rational numbers, the
logarithm of the extended Weyl function at a real energy is, up to its mean, a coboundary of the
rotation.
-/

@[expose] public section

open Filter Topology Complex Set MeasureTheory Metric
open scoped ComplexConjugate

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- The product of the derivative in the energy of the Weyl function and the diagonal Green
function. -/
noncomputable def cterm (v : ℝ → ℝ) (α x : ℝ) (z : ℂ) : ℂ :=
  deriv (weylM v α x) z * greenG v α x z

section

variable {v : ℝ → ℝ} {B : ℝ}

private theorem hasDerivAt_log_weylM (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w ↦ Complex.log (weylM v α x w))
      (greenG v α (x + α) z + cterm v α (x + α) z - cterm v α x z) z := by
  have hd : ∀ y, HasDerivAt (weylM v α y) (deriv (weylM v α y) z) z := fun y ↦
    ((differentiableOn_weylM hB α y).differentiableAt (isOpen_upper.mem_nhds hz)).hasDerivAt
  have h1 := (hd x).clog (weylM_mem_slitPlane hB α x hz)
  have h2 := riccati_log_deriv (weylM_mul_eq hB α x hz) (weylStar_mul_eq hB α x hz)
    (deriv_weylM_eq hB α x hz) (weylStar_sub_weylM_ne_zero hB α (x + α) hz)
  rw [h2] at h1
  exact h1

private theorem cterm_add_one (hp : Function.Periodic v 1) (α x : ℝ) (z : ℂ) :
    cterm v α (x + 1) z = cterm v α x z := by
  have h1 : weylM v α (x + 1) = weylM v α x := by
    funext w; exact weylM_add_one hp α x w
  rw [cterm, cterm, h1, show greenG v α (x + 1) z = greenG v α x z from periodic_greenG hp α z x]

private theorem continuousOn_cterm (hv : Continuous v) (hB : ∀ x, |v x| ≤ B) (α : ℝ) :
    ContinuousOn (fun p : ℝ × ℂ ↦ cterm v α p.1 p.2) (univ ×ˢ {z | 0 < z.im}) :=
  (continuousOn_deriv_param isOpen_upper (continuousOn_weylM_prod hv hB α)
    fun x ↦ differentiableOn_weylM hB α x).mul (continuousOn_greenG_prod hv hB α)

/- Decay of the correction term far from the real axis. -/
private theorem norm_cterm_le (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖cterm v α x z‖ ≤ 4 / z.im ^ 3 := by
  have hsub : closedBall z (z.im / 2) ⊆ {w | z.im / 2 ≤ w.im} := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := (Complex.abs_im_le_norm (w - z)).trans hw
    rw [Complex.sub_im, abs_le] at h1
    change z.im / 2 ≤ w.im
    linarith [h1.1]
  have h1 : ‖deriv (weylM v α x) z‖ ≤ 1 / (z.im / 2) / (z.im / 2) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ fun w hw ↦ ?_
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by positivity)]
      exact (differentiableOn_weylM hB α x).mono fun w hw ↦
        (show 0 < w.im from (by positivity : 0 < z.im / 2).trans_le (hsub hw))
    · have h2 : z.im / 2 ≤ w.im := hsub (sphere_subset_closedBall hw)
      refine (norm_weylM_le hB α x ((by positivity : 0 < z.im / 2).trans_le h2)).trans ?_
      gcongr
  rw [cterm, norm_mul]
  calc _ ≤ 1 / (z.im / 2) / (z.im / 2) * (1 / z.im) :=
        mul_le_mul h1 (norm_greenG_le hB α x hz) (norm_nonneg _) (by positivity)
    _ = 4 / z.im ^ 3 := by field_simp; norm_num

/- Asymptotics of the Weyl function along vertical lines. -/
private theorem norm_mul_weylM_sub_I_le (hB : ∀ x, |v x| ≤ B) (α x E : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    ‖(t : ℂ) * weylM v α x (E + t * I) - I‖ ≤ (|E| + B + 1) / t := by
  have ht0 : 0 < t := by linarith
  have him : 0 < ((E : ℂ) + t * I).im := by simpa using ht0
  have him' : ((E : ℂ) + t * I).im = t := by simp
  have h1 := weylM_mul_eq hB α x him
  have h2 : (t : ℂ) * weylM v α x (E + t * I) - I =
      I * weylM v α x (E + t * I) * (E - v (x + α) + weylM v α (x + α) (E + t * I)) := by
    linear_combination (-I) * h1 + (t : ℂ) * weylM v α x (E + t * I) * I_sq
  have h3 : ∀ y, ‖weylM v α y (E + t * I)‖ ≤ 1 / t := fun y ↦ by
    have := norm_weylM_le hB α y him
    rwa [him'] at this
  have h4 : 1 / t ≤ 1 := by rw [div_le_one ht0]; exact ht
  rw [h2, norm_mul, norm_mul, Complex.norm_I, one_mul]
  calc _ ≤ 1 / t * (|E| + B + 1) := by
        refine mul_le_mul (h3 x) ?_ (norm_nonneg _) (by positivity)
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ((h3 _).trans h4))
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr
        exact hB _
    _ = _ := by ring

/- The logarithm of the Weyl function has the same asymptotics as its mean. -/
private theorem tendsto_log_weylM_sub_logMean (hv : Continuous v) (hB : ∀ x, |v x| ≤ B)
    (α x E : ℝ) :
    Tendsto (fun t : ℝ ↦ Complex.log (weylM v α x (E + t * I)) - logMean v α (E + t * I)) atTop
      (𝓝 0) := by
  have hI : (I : ℂ) ∈ slitPlane := by rw [mem_slitPlane_iff]; right; simp
  rw [Metric.tendsto_atTop]
  intro η hη
  have hcl : ContinuousAt Complex.log I := continuousAt_clog hI
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hcl (η / 4) (by positivity)
  set D : ℝ := |E| + B + 1 with hD
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hD0 : 0 < D := by positivity
  refine ⟨max 1 (2 * D / δ), fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht2 : 2 * D / δ ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := by linarith
  have him : 0 < ((E : ℂ) + t * I).im := by simpa using ht0
  have hclose : ∀ y, ‖Complex.log (weylM v α y (E + t * I)) + (Real.log t - Complex.log I)‖ ≤
      η / 4 := by
    intro y
    have h1 : dist ((t : ℂ) * weylM v α y (E + t * I)) I < δ := by
      rw [dist_eq_norm]
      refine (norm_mul_weylM_sub_I_le hB α y E ht1).trans_lt ?_
      rw [div_lt_iff₀ ht0]
      rw [div_le_iff₀ hδ] at ht2
      linarith
    have h2 := hδ' h1
    rw [Complex.log_ofReal_mul ht0 (weylM_ne_zero hB α y him), dist_eq_norm] at h2
    refine le_trans (le_of_eq ?_) h2.le
    congr 1
    ring
  have hc : Continuous fun y ↦ Complex.log (weylM v α y (E + t * I)) :=
    (continuous_weylM_left hv hB α him).clog fun y ↦ weylM_mem_slitPlane hB α y him
  have hmean : ‖logMean v α (E + t * I) + (Real.log t - Complex.log I)‖ ≤ η / 4 := by
    have h1 : logMean v α (E + t * I) + (Real.log t - Complex.log I) =
        ∫ y in (0 : ℝ)..1,
          (Complex.log (weylM v α y (E + t * I)) + (Real.log t - Complex.log I)) := by
      rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, logMean]
      simp
    rw [h1]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun y ↦ Complex.log (weylM v α y (E + t * I)) + (Real.log t - Complex.log I))
      (C := η / 4) fun y _ ↦ hclose y
    simpa using h2
  rw [dist_zero_right]
  calc _ = ‖(Complex.log (weylM v α x (E + t * I)) + (Real.log t - Complex.log I)) -
        (logMean v α (E + t * I) + (Real.log t - Complex.log I))‖ := by congr 1; ring
    _ ≤ η / 4 + η / 4 := (norm_sub_le _ _).trans (add_le_add (hclose x) hmean)
    _ < η := by linarith

end

private theorem hasDerivAt_vertical {f : ℂ → ℂ} {f' : ℂ} {E t : ℝ}
    (h : HasDerivAt f f' (E + t * I)) : HasDerivAt (fun s : ℝ ↦ f (E + s * I)) (f' * I) t := by
  have h2 : HasDerivAt (fun ε : ℂ ↦ (E : ℂ) + ε * I) I (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (E : ℂ)
  exact (HasDerivAt.comp (t : ℂ) h h2).comp_ofReal

private theorem continuousOn_vertical {F : Type*} [TopologicalSpace F] {f : ℂ → F}
    (h : ContinuousOn f {z | 0 < z.im}) (E : ℝ) :
    ContinuousOn (fun t : ℝ ↦ f (E + t * I)) (Ioi 0) :=
  h.comp (f := fun t : ℝ ↦ (E : ℂ) + t * I) (Continuous.continuousOn (by fun_prop))
    fun t ht ↦ by simpa using ht

private theorem two_mul_inv_ge {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : 1 ≤ 2 * (1 + t ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith

private theorem one_div_sq_le {t : ℝ} (h1 : 1 ≤ t) : 1 / t ^ 2 ≤ 2 * (1 + t ^ 2)⁻¹ := by
  have h0 : 0 < t := by linarith
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private theorem integrableOn_of_bound {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) {C : ℝ}
    (h : ∀ t, 0 < t → ‖f t‖ ≤ C * (1 + t ^ 2)⁻¹) : IntegrableOn f (Ioi 0) :=
  Integrable.mono' (integrable_inv_one_add_sq.const_mul C).integrableOn
    (hf.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ h t ht))

private theorem continuousOn_fgreen (lam α : ℝ) (k : ℤ) : ContinuousOn (fgreen lam α k)
    {z | 0 < z.im} := by
  intro z hz
  refine (hasDerivAt_intervalIntegral_param (F := fun x z ↦ ex (-(k * x)) * greenG (amoV lam) α x z)
    isOpen_upper ?_ (fun x ↦ ?_) 0 1 hz).continuousAt.continuousWithinAt
  · refine ContinuousOn.mul ?_ (continuousOn_greenG_prod (continuous_amoV lam) (abs_amoV_le lam) α)
    exact (continuous_ex.comp (by fun_prop : Continuous fun p : ℝ × ℂ ↦ -(k * p.1))).continuousOn
  · refine DifferentiableOn.const_mul ?_ _
    exact (differentiableOn_const _).div ((differentiableOn_weylStar (abs_amoV_le lam) α x).sub
      (differentiableOn_weylM (abs_amoV_le lam) α x)) fun w hw ↦
      weylStar_sub_weylM_ne_zero (abs_amoV_le lam) α x hw

/- Fourier series of the Green function. -/
private theorem hasSum_fgreen {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {α : ℝ} (hα : Irrational α)
    {z : ℂ} (hz : 0 < z.im) (y : ℝ) :
    HasSum (fun k : ℤ ↦ fgreen lam α k z * ex (k * y)) (greenG (amoV lam) α y z) := by
  have hc : Continuous fun x ↦ greenG (amoV lam) α x z :=
    continuous_of_continuousOn_prod (continuousOn_greenG_prod (continuous_amoV lam)
      (abs_amoV_le lam) α) hz
  refine hasSum_fc hc (periodic_greenG (amoV_add_one lam) α z) ?_ y
  obtain ⟨C, hC, h⟩ := exists_norm_fgreen_le h0 h1 hα (R := ‖z‖) hz
  have hΛ : 0 < Real.log (1 / lam) := Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  have hr1 : Real.exp (-(15 / 16 * Real.log (1 / lam))) < 1 := by
    rw [Real.exp_lt_one_iff, neg_neg_iff_pos]; positivity
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ h z le_rfl le_rfl k) ?_
  refine ((summable_pow_natAbs (Real.exp_pos _).le hr1).mul_left C).congr fun k ↦ ?_
  rw [← Real.exp_nat_mul]
  congr 2
  ring

namespace KotExt

variable {lam α E₀ ρ : ℝ} {M : ℝ → ℂ → ℂ}

private theorem mem_ball_vertical {E t : ℝ} (hE : |E - E₀| ≤ ρ / 4) (ht0 : 0 ≤ t)
    (ht : t ≤ ρ / 4) : (E : ℂ) + t * I ∈ closedBall (E₀ : ℂ) (ρ / 2) := by
  rw [mem_closedBall, dist_eq_norm,
    show (E : ℂ) + t * I - E₀ = ((E - E₀ : ℝ) : ℂ) + t * I by push_cast; ring]
  calc _ ≤ ‖((E - E₀ : ℝ) : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
    _ = |E - E₀| + t := by
      rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0]
    _ ≤ _ := by linarith

/- Uniform bound of the correction term on vertical half-lines. -/
private theorem exists_norm_cterm_le {v : ℝ → ℝ} {B : ℝ} (h : KotExt v α E₀ ρ M) (hρ : 0 < ρ)
    (hp : Function.Periodic v 1) (hB : ∀ x, |v x| ≤ B) :
    ∃ C, 0 < C ∧ ∀ E : ℝ, |E - E₀| ≤ ρ / 4 → ∀ x t : ℝ, 0 < t →
      ‖cterm v α x (E + t * I)‖ ≤ C * (1 + t ^ 2)⁻¹ := by
  have hsub : closedBall (E₀ : ℂ) (ρ / 2) ⊆ ball (E₀ : ℂ) ρ := closedBall_subset_ball (by linarith)
  have hcont : ContinuousOn (fun p : ℝ × ℂ ↦ deriv (M p.1) p.2 * extG M p.1 p.2)
      (univ ×ˢ ball (E₀ : ℂ) ρ) :=
    (continuousOn_deriv_param isOpen_ball h.cont h.diff).mul h.continuousOn_extG
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _) :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (E₀ : ℂ) (ρ / 2))).exists_bound_of_continuousOn
    (hcont.mono (prod_mono (subset_univ _) hsub))
  have hA' : ∀ x, ∀ z ∈ closedBall (E₀ : ℂ) (ρ / 2), 0 < z.im → ‖cterm v α x z‖ ≤ max A 0 := by
    refine forall_of_periodic (fun x ↦ by simp only [cterm_add_one hp]) fun x hx z hz hz0 ↦ ?_
    have h1 : deriv (weylM v α x) z = deriv (M x) z := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [isOpen_ball.mem_nhds (hsub hz), isOpen_upper.mem_nhds hz0] with w hw hw0
      exact (h.up x w hw hw0).symm
    rw [cterm, h1, ← h.extG_eq_greenG x (hsub hz) hz0]
    exact (hA (x, z) ⟨hx, hz⟩).trans (le_max_left _ _)
  set δ : ℝ := min (ρ / 4) 1 with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨2 * (max A 0) + (4 / δ ^ 3 + 4 / δ), by positivity, fun E hE x t ht ↦ ?_⟩
  have him : ((E : ℂ) + t * I).im = t := by simp
  have him0 : 0 < ((E : ℂ) + t * I).im := by rw [him]; exact ht
  rcases le_or_gt t δ with hle | hgt
  · have h1 := hA' x _ (mem_ball_vertical hE ht.le (hle.trans (min_le_left _ _))) him0
    have h2 := two_mul_inv_ge ht (hle.trans (min_le_right _ _))
    have h3 : 0 ≤ (4 / δ ^ 3 + 4 / δ) * (1 + t ^ 2)⁻¹ := by positivity
    have h4 : max A 0 ≤ max A 0 * (2 * (1 + t ^ 2)⁻¹) :=
      le_mul_of_one_le_right (le_max_right _ _) h2
    linarith
  · have h1 := norm_cterm_le hB α x him0
    rw [him] at h1
    have h2 : 4 / t ^ 3 ≤ (4 / δ ^ 3 + 4 / δ) * (1 + t ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have h3 : 4 / t ^ 3 * (1 + t ^ 2) = 4 / t ^ 3 + 4 / t := by field_simp
      rw [h3]
      gcongr
    have h3 : 0 ≤ 2 * max A 0 * (1 + t ^ 2)⁻¹ := by positivity
    linarith

/- Uniform bound of the Fourier coefficients on vertical half-lines. -/
private theorem exists_norm_fgreen_le_vertical (h : KotExt (amoV lam) α E₀ ρ M) (hρ : 0 < ρ)
    (h0 : 0 < lam) (h1 : lam < 1) (hα : Irrational α) :
    ∃ C, 0 < C ∧ ∀ E : ℝ, |E - E₀| ≤ ρ / 4 → ∀ k : ℤ, k ≠ 0 → ∀ t : ℝ, 0 < t →
      ‖fgreen lam α k (E + t * I)‖ ≤
        C * Real.exp (-(3 / 4 * Real.log (1 / lam) * k.natAbs)) * (1 + t ^ 2)⁻¹ := by
  have hΛ : 0 < Real.log (1 / lam) := Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  obtain ⟨C, hC, hnear⟩ := h.exists_norm_fgreen_le_near hρ h0 h1 hα
  refine ⟨2 * C + 2, by positivity, fun E hE k hk t ht ↦ ?_⟩
  set e : ℝ := Real.exp (-(3 / 4 * Real.log (1 / lam) * k.natAbs)) with he
  have he0 : 0 < e := Real.exp_pos _
  have him : ((E : ℂ) + t * I).im = t := by simp
  rcases le_or_gt t 1 with hle | hgt
  · have h2 := two_mul_inv_ge ht hle
    calc _ ≤ C * e := hnear E hE t ht hle k
      _ ≤ C * e * (2 * (1 + t ^ 2)⁻¹) := le_mul_of_one_le_right (by positivity) h2
      _ ≤ _ := by
        have : 0 ≤ 2 * e * (1 + t ^ 2)⁻¹ := by positivity
        linarith
  · have h2 := norm_fgreen_le_far (α := α) h0 (z := (E : ℂ) + t * I) (by rw [him]; exact hgt.le) hk
    rw [him] at h2
    have h3 : Real.exp (-(Real.log (1 / lam) * k.natAbs)) ≤ e := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have : 0 ≤ Real.log (1 / lam) * k.natAbs := by positivity
      linarith
    calc _ ≤ e * (2 * (1 + t ^ 2)⁻¹) := h2.trans
          (mul_le_mul h3 (one_div_sq_le hgt.le) (by positivity) he0.le)
      _ ≤ _ := by
        have : 0 ≤ 2 * C * e * (1 + t ^ 2)⁻¹ := by positivity
        linarith

/-- Let `M` extend the Weyl function to the disc of radius `ρ` around `E₀` (`KotExt`). At every
point `z` of this disc the mean `w ↦ ∫₀¹ log (M y w) dy` of the principal logarithm of `M` has a
complex derivative, which is the integral over `y ∈ [0, 1]` of the derivative of `w ↦ log (M y w)`
at `z`. -/
theorem hasDerivAt_mean_log {v : ℝ → ℝ} (h : KotExt v α E₀ ρ M) {z : ℂ}
    (hz : z ∈ ball (E₀ : ℂ) ρ) :
    HasDerivAt (fun w ↦ ∫ y in (0 : ℝ)..1, Complex.log (M y w))
      (∫ y in (0 : ℝ)..1, deriv (fun w ↦ Complex.log (M y w)) z) z := by
  have hsl : ∀ x, ∀ w ∈ ball (E₀ : ℂ) ρ, M x w ∈ slitPlane := fun x w hw ↦ by
    rw [mem_slitPlane_iff]; exact Or.inr (h.im_pos x w hw).ne'
  exact hasDerivAt_intervalIntegral_param (F := fun y w ↦ Complex.log (M y w)) isOpen_ball
    (h.cont.clog fun p hp ↦ hsl p.1 p.2 hp.2) (fun x ↦ (h.diff x).clog (hsl x)) 0 1 hz

/- Boundary values of the logarithm of the Weyl function minus its mean. -/
private theorem tendsto_log_sub_logMean {v : ℝ → ℝ} (h : KotExt v α E₀ ρ M) {E : ℝ}
    (hE : (E : ℂ) ∈ ball (E₀ : ℂ) ρ) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ Complex.log (weylM v α x (E + t * I)) - logMean v α (E + t * I)) (𝓝[>] 0)
      (𝓝 (Complex.log (M x E) - ∫ y in (0 : ℝ)..1, Complex.log (M y E))) := by
  have hz : Tendsto (fun t : ℝ ↦ (E : ℂ) + t * I) (𝓝[>] 0) (𝓝 (E : ℂ)) := by
    have h1 : Continuous fun t : ℝ ↦ (E : ℂ) + t * I := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h2
  have hsl : M x E ∈ slitPlane := by
    rw [mem_slitPlane_iff]; exact Or.inr (h.im_pos x E hE).ne'
  have hc : ContinuousAt (fun w ↦ Complex.log (M x w) - ∫ y in (0 : ℝ)..1, Complex.log (M y w))
      (E : ℂ) :=
    (((h.diff x).continuousOn.continuousAt (isOpen_ball.mem_nhds hE)).clog hsl).sub
      (h.hasDerivAt_mean_log hE).continuousAt
  refine (hc.tendsto.comp hz).congr' ?_
  filter_upwards [hz.eventually (isOpen_ball.mem_nhds hE), self_mem_nhdsWithin] with t ht ht0
  have ht0' : (0 : ℝ) < t := ht0
  have him : 0 < ((E : ℂ) + t * I).im := by simpa using ht0'
  simp only [Function.comp_apply, logMean, h.up _ _ ht him]

/-- **The cohomological equation.** Let `0 < λ < 1`, let `α` be irrational and not well approximated
in the sense of `WellApprox`, and let `M` extend the Weyl function of the almost Mathieu operator to
the disc of radius `ρ > 0` around `E₀` (`KotExt`). For every real `E` with `|E - E₀| ≤ ρ / 4` there
is a continuous `1`-periodic function `ψ` with `ψ (x + α) - ψ x = log (M x E) - ∫₀¹ log (M y E) dy`
for all `x`. -/
theorem exists_coboundary (h : KotExt (amoV lam) α E₀ ρ M) (hρ : 0 < ρ) (h0 : 0 < lam)
    (h1 : lam < 1) (hα : Irrational α) (hWA : ¬ WellApprox lam α) {E : ℝ}
    (hE : |E - E₀| ≤ ρ / 4) :
    ∃ ψ : ℝ → ℂ, Continuous ψ ∧ Function.Periodic ψ 1 ∧ ∀ x, ψ (x + α) - ψ x =
      Complex.log (M x E) - ∫ y in (0 : ℝ)..1, Complex.log (M y E) := by
  have hv : Continuous (amoV lam) := continuous_amoV lam
  have hp : Function.Periodic (amoV lam) 1 := amoV_add_one lam
  have hB : ∀ x, |amoV lam x| ≤ 2 * |lam| := abs_amoV_le lam
  have hΛ : 0 < Real.log (1 / lam) := Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  obtain ⟨C₁, hC₁, hG⟩ := h.exists_norm_fgreen_le_vertical hρ h0 h1 hα
  obtain ⟨C₂, hC₂, hct⟩ := h.exists_norm_cterm_le hρ hp hB
  obtain ⟨c, hc0, hdiv⟩ := exists_small_divisor_ge h0 h1 hα hWA
  have hEb : (E : ℂ) ∈ ball (E₀ : ℂ) ρ := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have him : ∀ t : ℝ, 0 < t → 0 < ((E : ℂ) + t * I).im := fun t ht ↦ by simpa using ht
  have hJ := integrable_inv_one_add_sq.integrableOn (s := Ioi (0 : ℝ))
  set J : ℝ := ∫ t in Ioi (0 : ℝ), (1 + t ^ 2)⁻¹ with hJdef
  have hJ0 : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun t _ ↦ by positivity
  -- the Fourier coefficients without the mean
  set g : ℤ → ℝ → ℂ := fun k t ↦ if k = 0 then 0 else fgreen lam α k (E + t * I) with hg
  set e : ℤ → ℝ := fun k ↦ Real.exp (-(3 / 4 * Real.log (1 / lam) * k.natAbs)) with he
  have hgb : ∀ k t, 0 < t → ‖g k t‖ ≤ C₁ * e k * (1 + t ^ 2)⁻¹ := by
    intro k t ht
    by_cases hk : k = 0
    · simp only [hg, hk, ite_eq_left, norm_zero]; positivity
    · simp only [hg]
      rw [ite_eq_right hk]
      exact hG E hE k hk t ht
  have hgc : ∀ k, ContinuousOn (g k) (Ioi 0) := by
    intro k
    by_cases hk : k = 0
    · simp only [hg, hk, ite_eq_left]; exact continuousOn_const
    · simp only [hg]
      simp only [ite_eq_right hk]
      exact continuousOn_vertical (continuousOn_fgreen lam α k) E
  have hgi : ∀ k, IntegrableOn (g k) (Ioi 0) := fun k ↦ integrableOn_of_bound (hgc k) (hgb k)
  set b : ℤ → ℂ := fun k ↦ ∫ t in Ioi (0 : ℝ), g k t with hb
  have hnormint : ∀ k, ∫ t in Ioi (0 : ℝ), ‖g k t‖ ≤ C₁ * e k * J := by
    intro k
    rw [hJdef, ← integral_const_mul]
    exact setIntegral_mono_on (hgi k).norm (hJ.const_mul _) measurableSet_Ioi fun t ht ↦ hgb k t ht
  have hbn : ∀ k, ‖b k‖ ≤ C₁ * e k * J := fun k ↦
    (norm_integral_le_integral_norm _).trans (hnormint k)
  have hes : Summable e := by
    have hr1 : Real.exp (-(3 / 4 * Real.log (1 / lam))) < 1 := by
      rw [Real.exp_lt_one_iff, neg_neg_iff_pos]; positivity
    refine (summable_pow_natAbs (Real.exp_pos _).le hr1).congr fun k ↦ ?_
    rw [he, ← Real.exp_nat_mul]
    congr 1
    ring
  -- the sum of the integrals of the Fourier modes
  have hsumb : ∀ y, HasSum (fun k : ℤ ↦ b k * ex (k * y))
      (∫ t in Ioi (0 : ℝ), (greenG (amoV lam) α y (E + t * I) - fgreen lam α 0 (E + t * I))) := by
    intro y
    have h2 := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun (k : ℤ) t ↦ g k t * ex (k * y)) (fun k ↦ (hgi k).mul_const _) (by
        simp only [norm_mul, norm_ex, mul_one]
        refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun t ↦ norm_nonneg _) hnormint ?_
        exact (hes.mul_left C₁).mul_right J)
    simp only [integral_mul_const] at h2
    convert h2 using 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have h3 := (hasSum_fgreen h0 h1 hα (him t ht) y).sub
      (hasSum_ite_eq (0 : ℤ) (fgreen lam α 0 (E + t * I)))
    refine (HasSum.tsum_eq (h3.congr_fun fun k ↦ ?_)).symm
    by_cases hk : k = 0
    · subst hk; simp [hg, ex_zero]
    · simp [hg, hk]
  -- integrability of the difference
  have hGi : ∀ y, IntegrableOn
      (fun t : ℝ ↦ greenG (amoV lam) α y (E + t * I) - fgreen lam α 0 (E + t * I)) (Ioi 0) := by
    intro y
    refine integrableOn_of_bound (C := C₁ * ∑' k, e k) ?_ fun t ht ↦ ?_
    · refine ContinuousOn.sub ?_ (continuousOn_vertical (continuousOn_fgreen lam α 0) E)
      refine continuousOn_vertical (f := greenG (amoV lam) α y) ?_ E
      exact (continuousOn_greenG_prod hv hB α).comp (f := fun w : ℂ ↦ ((y, w) : ℝ × ℂ))
        (Continuous.continuousOn (by fun_prop)) fun w hw ↦ ⟨mem_univ _, hw⟩
    · have h3 := (hasSum_fgreen h0 h1 hα (him t ht) y).sub
        (hasSum_ite_eq (0 : ℤ) (fgreen lam α 0 (E + t * I)))
      refine h3.norm_le_of_bounded (g := fun k ↦ C₁ * e k * (1 + t ^ 2)⁻¹)
        ((hes.hasSum.mul_left C₁).mul_right _) fun k ↦ ?_
      have h4 := hgb k t ht
      by_cases hk : k = 0
      · subst hk
        simp only [Int.cast_zero, zero_mul, ex_zero, mul_one, ite_eq_left, sub_self, norm_zero]
        positivity
      · simp only [hg] at h4
        rw [ite_eq_right hk] at h4
        rw [ite_eq_right hk, sub_zero, norm_mul, norm_ex, mul_one]
        exact h4
  have hcti : ∀ y, IntegrableOn (fun t : ℝ ↦ cterm (amoV lam) α y (E + t * I)) (Ioi 0) := by
    intro y
    refine integrableOn_of_bound ?_ fun t ht ↦ hct E hE y t ht
    refine continuousOn_vertical (f := cterm (amoV lam) α y) ?_ E
    exact (continuousOn_cterm hv hB α).comp (f := fun w : ℂ ↦ ((y, w) : ℝ × ℂ))
      (Continuous.continuousOn (by fun_prop)) fun w hw ↦ ⟨mem_univ _, hw⟩
  -- the solution
  have hb0 : b 0 = 0 := by simp [hb, hg]
  set a : ℤ → ℂ := fun k ↦ ex (k * α) / (ex (k * α) - 1) * b k with ha
  have ha0 : a 0 = 0 := by simp [ha, hb0]
  have hdiv0 : ∀ k : ℤ, k ≠ 0 → ex (k * α) - 1 ≠ 0 := by
    intro k hk h2
    have h3 := hdiv k hk
    rw [h2, norm_zero] at h3
    have : 0 < c * Real.exp (-(2 / 3 * Real.log (1 / lam) * k.natAbs)) := by positivity
    linarith
  set u : ℤ → ℝ := fun k ↦ C₁ * J / c * Real.exp (-(1 / 12 * Real.log (1 / lam))) ^ k.natAbs with hu
  have hus : Summable u := by
    refine (summable_pow_natAbs (Real.exp_pos _).le ?_).mul_left _
    rw [Real.exp_lt_one_iff, neg_neg_iff_pos]; positivity
  have hau : ∀ k y, ‖a k * ex (k * y)‖ ≤ u k := by
    intro k y
    rw [norm_mul, norm_ex, mul_one]
    by_cases hk : k = 0
    · rw [hk, ha0, norm_zero]; positivity
    · simp only [ha, hu]
      rw [norm_mul, norm_div, norm_ex, ← Real.exp_nat_mul]
      have h2 := hdiv k hk
      set K : ℝ := (k.natAbs : ℝ) with hK
      have h3 : 0 < c * Real.exp (-(2 / 3 * Real.log (1 / lam) * K)) := by positivity
      calc 1 / ‖ex (k * α) - 1‖ * ‖b k‖
          ≤ 1 / (c * Real.exp (-(2 / 3 * Real.log (1 / lam) * K))) * (C₁ * e k * J) := by
            gcongr
            exact hbn k
        _ = C₁ * J / c * (e k / Real.exp (-(2 / 3 * Real.log (1 / lam) * K))) := by field_simp
        _ = _ := by
            rw [he, ← Real.exp_sub]
            congr 2
            rw [hK]
            ring
  have hasum : ∀ y, Summable fun k : ℤ ↦ a k * ex (k * y) := fun y ↦
    Summable.of_norm_bounded hus fun k ↦ hau k y
  set A : ℝ → ℂ := fun y ↦ ∑' k : ℤ, a k * ex (k * y) with hA
  set Ct : ℝ → ℂ := fun y ↦ ∫ t in Ioi (0 : ℝ), cterm (amoV lam) α y (E + t * I) with hCt
  have hAc : Continuous A := by
    refine continuous_tsum (fun k ↦ ?_) hus hau
    exact continuous_const.mul (continuous_ex.comp (by fun_prop))
  have hCtc : Continuous Ct := by
    refine continuous_of_dominated (bound := fun t ↦ C₂ * (1 + t ^ 2)⁻¹)
      (fun y ↦ (hcti y).aestronglyMeasurable) (fun y ↦ ?_) (hJ.const_mul C₂) ?_
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun t ht ↦ hct E hE y t ht)
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦
        continuous_of_continuousOn_prod (continuousOn_cterm hv hB α) (him t ht))
  refine ⟨fun y ↦ -I * (A y + Ct y), continuous_const.mul (hAc.add hCtc), fun y ↦ ?_, fun x ↦ ?_⟩
  · have h2 : A (y + 1) = A y := by
      refine tsum_congr fun k ↦ ?_
      rw [show (k : ℝ) * (y + 1) = k * y + k by ring, ex_add_int]
    have h3 : Ct (y + 1) = Ct y := by simp only [hCt, cterm_add_one hp]
    simp only [h2, h3]
  · -- the difference of the Fourier sums
    have e1 : A (x + α) - A x =
        ∫ t in Ioi (0 : ℝ),
          (greenG (amoV lam) α (x + α) (E + t * I) - fgreen lam α 0 (E + t * I)) := by
      rw [← (hsumb (x + α)).tsum_eq, hA]
      beta_reduce
      rw [← (hasum (x + α)).tsum_sub (hasum x)]
      refine tsum_congr fun k ↦ ?_
      by_cases hk : k = 0
      · rw [hk, ha0, hb0]; simp
      · have h2 := hdiv0 k hk
        rw [mul_add, ex_add, ha]
        field_simp
    have e2 : Ct (x + α) - Ct x = ∫ t in Ioi (0 : ℝ),
        (cterm (amoV lam) α (x + α) (E + t * I) - cterm (amoV lam) α x (E + t * I)) :=
      (integral_sub (hcti (x + α)) (hcti x)).symm
    -- the fundamental theorem of calculus
    set f : ℝ → ℂ := Function.update (fun t : ℝ ↦ Complex.log (weylM (amoV lam) α x (E + t * I)) -
      logMean (amoV lam) α (E + t * I)) 0
      (Complex.log (M x E) - ∫ y in (0 : ℝ)..1, Complex.log (M y E)) with hf
    have hfd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f
        (((greenG (amoV lam) α (x + α) (E + t * I) - fgreen lam α 0 (E + t * I)) +
          (cterm (amoV lam) α (x + α) (E + t * I) - cterm (amoV lam) α x (E + t * I))) * I) t := by
      intro t ht
      have h2 := hasDerivAt_log_weylM hB α x (him t ht)
      have h3 := hasDerivAt_logMean hv hp hB α (him t ht)
      have h4 : ∫ y in (0 : ℝ)..1, greenG (amoV lam) α y (E + t * I) =
          fgreen lam α 0 (E + t * I) := by
        rw [fgreen]
        simp [ex_zero]
      rw [h4] at h3
      have h5 := hasDerivAt_vertical (h2.sub h3)
      have ht0 : (0 : ℝ) < t := ht
      refine (h5.congr_deriv (by ring)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht0] with s hs
      rw [hf, Function.update_of_ne hs.ne']
      rfl
    have hfc : ContinuousWithinAt f (Ici 0) 0 := by
      rw [hf, continuousWithinAt_update_same, Ici_sdiff_left]
      exact h.tendsto_log_sub_logMean hEb x
    have hft : Tendsto f atTop (𝓝 0) := by
      refine (tendsto_log_weylM_sub_logMean hv hB α x E).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [hf, Function.update_of_ne ht.ne']
    have hint := integral_Ioi_of_hasDerivAt_of_tendsto hfc hfd
      (((hGi (x + α)).add ((hcti (x + α)).sub (hcti x))).mul_const I) hft
    rw [integral_mul_const] at hint
    have e3 := integral_add (hGi (x + α)) ((hcti (x + α)).sub (hcti x))
    simp only [Pi.sub_apply] at e3
    rw [e3, ← e1, ← e2] at hint
    have hf0 : f 0 = Complex.log (M x E) - ∫ y in (0 : ℝ)..1, Complex.log (M y E) := by
      rw [hf, Function.update_self]
    rw [hf0, zero_sub] at hint
    linear_combination -hint

end KotExt

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
