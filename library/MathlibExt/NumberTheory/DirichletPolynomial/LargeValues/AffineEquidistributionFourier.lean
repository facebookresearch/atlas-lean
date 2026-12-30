/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistributionSmoothing
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistributionPoisson

/-!
# The Fourier transform of smoothed sums of affine images

Let $f$ satisfy the hypotheses of Section 9 of [Guth and Maynard, *New large value estimates for
Dirichlet polynomials*][guth2024largevalues]. Majorizing the condition $|m_3| \le M_3$ by
$\beta(m_3/M_3)$, the sum of affine images is bounded by
$$g(u) = \sum_{M_1 < |m_1| \le 2M_1} \sum_{M_2 < m_2 \le 2M_2} \sum_{|m_3| \le 2M_3}
\beta(m_3/M_3)\, f\Bigl(\frac{m_1 u + m_3}{m_2}\Bigr).$$
This file proves Plancherel's identity $\int g^2 = \int |\hat g|^2$ for continuous integrable
$g$ with integrable $\hat g$, and the formula
$$\hat g(\xi) = \sum_{m_1} \Bigl(\sum_{m_2} \frac{m_2}{|m_1|}
\hat f\Bigl(\frac{m_2 \xi}{m_1}\Bigr)\Bigr) P\Bigl(\frac{\xi}{m_1}\Bigr), \qquad
P(\alpha) = \sum_{|m_3| \le 2M_3} e(m_3 \alpha)\, \beta(m_3/M_3).$$

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Filter Topology
open scoped ContDiff FourierTransform Real

/-! ### Plancherel's identity -/

private theorem fourier_eq_integral_exp (F : ℝ → ℂ) (ξ : ℝ) :
    𝓕 F ξ = ∫ x : ℝ, cexp (((-2 * π * (x * ξ) : ℝ) : ℂ) * I) * F x := by
  rw [Real.fourier_eq']
  simp [mul_comm]

private theorem inversion_exp {F : ℝ → ℂ} (hc : Continuous F) (hi : Integrable F)
    (hF : Integrable (𝓕 F)) (x : ℝ) :
    ∫ ξ : ℝ, cexp (((2 * π * (ξ * x) : ℝ) : ℂ) * I) * 𝓕 F ξ = F x := by
  have := congrFun (Continuous.fourierInv_fourier_eq hc hi hF) x
  rw [← this, Real.fourierInv_eq']
  simp [mul_comm]

/-- **Plancherel's identity.** If $g$ is real, continuous and integrable and $\hat g$ is
integrable, then $\int g^2 = \int |\hat g|^2$. -/
public theorem integral_sq_eq_integral_norm_fourier_sq {g : ℝ → ℝ} (hc : Continuous g)
    (hi : Integrable g) (hF : Integrable (𝓕 (fun x : ℝ => (g x : ℂ)))) :
    ∫ x, g x ^ 2 = ∫ ξ, ‖𝓕 (fun x : ℝ => (g x : ℂ)) ξ‖ ^ 2 := by
  set G := 𝓕 (fun x : ℝ => (g x : ℂ)) with hG
  have hGc : Continuous G :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hi.ofReal
  have hcc : Continuous fun x : ℝ => (g x : ℂ) := continuous_ofReal.comp hc
  have hinv : ∀ x : ℝ, ∫ ξ : ℝ, cexp (((2 * π * (ξ * x) : ℝ) : ℂ) * I) * G ξ = g x :=
    inversion_exp hcc hi.ofReal hF
  set F : ℝ × ℝ → ℂ := fun p => starRingEnd ℂ (G p.1) *
    (cexp (((-2 * π * (p.2 * p.1) : ℝ) : ℂ) * I) * (g p.2 : ℂ)) with hFdef
  have hFint : Integrable F (volume.prod volume) := by
    refine (hF.norm.mul_prod hi.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      simp only [hFdef]
      fun_prop
    · simp only [hFdef, norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      exact le_rfl
  have key : ∫ ξ, starRingEnd ℂ (G ξ) * G ξ = ∫ x, ((g x ^ 2 : ℝ) : ℂ) := by
    calc ∫ ξ, starRingEnd ℂ (G ξ) * G ξ = ∫ ξ, ∫ x, F (ξ, x) := by
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          simp only [hFdef]
          rw [integral_const_mul, hG, fourier_eq_integral_exp]
      _ = ∫ x, ∫ ξ, F (ξ, x) := integral_integral_swap hFint
      _ = ∫ x, (g x : ℂ) * starRingEnd ℂ
            (∫ ξ : ℝ, cexp (((2 * π * (ξ * x) : ℝ) : ℂ) * I) * G ξ) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [← integral_conj, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          simp only [hFdef, map_mul]
          rw [← Complex.exp_conj]
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
          push_cast
          ring_nf
      _ = ∫ x, ((g x ^ 2 : ℝ) : ℂ) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [hinv x, Complex.conj_ofReal]
          push_cast
          ring
  have hre : ∀ ξ, ‖G ξ‖ ^ 2 = (starRingEnd ℂ (G ξ) * G ξ).re := by
    intro ξ
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hbd : ∀ ξ, ‖G ξ‖ ≤ ∫ x, ‖(g x : ℂ)‖ := fun ξ =>
    VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have hint2 : Integrable fun ξ => starRingEnd ℂ (G ξ) * G ξ := by
    refine (hF.norm.const_mul (∫ x, ‖(g x : ℂ)‖)).mono'
      ((hGc.star.mul hGc).aestronglyMeasurable) (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hbd ξ) (norm_nonneg _)
  calc ∫ x, g x ^ 2 = (∫ x, ((g x ^ 2 : ℝ) : ℂ)).re := by rw [integral_complex_ofReal]; rfl
    _ = (∫ ξ, starRingEnd ℂ (G ξ) * G ξ).re := by rw [key]
    _ = ∫ ξ, (starRingEnd ℂ (G ξ) * G ξ).re := (integral_re hint2).symm
    _ = ∫ ξ, ‖G ξ‖ ^ 2 := integral_congr_ae (Eventually.of_forall fun ξ => (hre ξ).symm)


/-! ### Fourier transforms of affine images and of finite sums -/

private theorem fourier_const_mul (c : ℂ) (h : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (fun u => c * h u) ξ = c * 𝓕 h ξ := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  ring

private theorem fourier_finset_sum {ι : Type*} (s : Finset ι) (h : ι → ℝ → ℂ)
    (hi : ∀ i ∈ s, Integrable (h i)) (ξ : ℝ) :
    𝓕 (fun u => ∑ i ∈ s, h i u) ξ = ∑ i ∈ s, 𝓕 (h i) ξ := by
  simp only [Real.fourier_real_eq, Finset.smul_sum]
  refine integral_finsetSum s fun i hi' => ?_
  simp only [Circle.smul_def, smul_eq_mul]
  exact (hi i hi').bdd_mul (c := 1)
    (by
      have : Continuous fun v : ℝ => ((𝐞 (-(v * ξ)) : Circle) : ℂ) :=
        continuous_induced_rng.mp (Real.continuous_fourierChar.comp (by fun_prop))
      exact this.aestronglyMeasurable)
    (Eventually.of_forall fun v => by simp)

/-- **Fourier transform of an affine image.** For integers $m_1 \ne 0$, $m_3$, a natural number
$m_2 \ne 0$ and an integrable $F$, the Fourier transform of
$u \mapsto F\bigl(\frac{m_1 u + m_3}{m_2}\bigr)$ at $\xi$ is
$\frac{m_2}{|m_1|} e\bigl(m_3 \frac{\xi}{m_1}\bigr) \hat F\bigl(\frac{m_2 \xi}{m_1}\bigr)$. -/
public theorem fourier_comp_affine (F : ℝ → ℂ) {m₁ m₃ : ℤ} {m₂ : ℕ} (hm₁ : m₁ ≠ 0)
    (hm₂ : m₂ ≠ 0) (ξ : ℝ) :
    𝓕 (fun u : ℝ => F ((m₁ * u + m₃) / m₂)) ξ =
      (((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) * ((𝐞 (m₃ * (ξ / m₁)) : ℂ) * 𝓕 F (m₂ * ξ / m₁)) := by
  have h1 : (m₁ : ℝ) ≠ 0 := by exact_mod_cast hm₁
  have h2 : (m₂ : ℝ) ≠ 0 := by exact_mod_cast hm₂
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℂ,
      H = fun y : ℝ => 𝐞 (-((y * (m₂ / m₁) - m₃ / m₁) * ξ)) • F y := ⟨_, rfl⟩
  have e : (fun u : ℝ => 𝐞 (-(u * ξ)) • F ((m₁ * u + m₃) / m₂)) =
      fun u => (fun v => H ((m₁ / m₂) * v)) (u + m₃ / m₁) := by
    funext u
    have a1 : (m₁ : ℝ) / m₂ * (u + m₃ / m₁) = (m₁ * u + m₃) / m₂ := by field_simp
    have a2 : (m₁ : ℝ) / m₂ * (u + m₃ / m₁) * (m₂ / m₁) - m₃ / m₁ = u := by field_simp; ring
    simp only [hH]
    rw [a2, a1]
  have e2 : ∫ y : ℝ, H y = (𝐞 (m₃ * (ξ / m₁)) : ℂ) * ∫ y : ℝ, 𝐞 (-(y * (m₂ * ξ / m₁))) • F y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hH, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    have h1c : (m₁ : ℂ) ≠ 0 := by exact_mod_cast hm₁
    have h2c : (m₂ : ℂ) ≠ 0 := by exact_mod_cast hm₂
    push_cast
    field_simp
    ring
  rw [e, integral_add_right_eq_self (fun v => H ((m₁ / m₂) * v)) ((m₃ : ℝ) / m₁),
    Measure.integral_comp_mul_left H ((m₁ : ℝ) / m₂), e2, inv_div, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < m₂), Complex.real_smul]

/-! ### The smoothed sum of affine images -/

/-- **Smoothed sum of affine images.** For a function $f$ and natural numbers $M_1, M_2, M_3$,
$u \mapsto \sum_{M_1 < |m_1| \le 2M_1} \sum_{M_2 < m_2 \le 2M_2} \sum_{|m_3| \le 2M_3}
\beta(m_3/M_3)\, f\bigl(\frac{m_1 u + m_3}{m_2}\bigr)$, with $\beta$ the symmetric bump. -/
@[expose] public def smoothAffineSum (f : ℝ → ℝ) (M₁ M₂ M₃ : ℕ) (u : ℝ) : ℝ :=
  ∑ m₁ ∈ (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁)).filter (fun m => (M₁ : ℤ) < |m|),
    ∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), ∑ m₃ ∈ Finset.Icc (-(2 * M₃ : ℤ)) (2 * M₃),
      symBump (m₃ / M₃) * f ((m₁ * u + m₃) / m₂)

/-- **The smoothed sum majorizes the sum of affine images.** For a function $f \ge 0$, natural
$M_1, M_2$, natural $M_3 \ge 1$ and real $u$,
$$\sum_{M_1 < |m_1| \le 2M_1} \sum_{M_2 < m_2 \le 2M_2} \sum_{|m_3| \le M_3}
f\Bigl(\frac{m_1 u + m_3}{m_2}\Bigr) \le \sum_{M_1 < |m_1| \le 2M_1} \sum_{M_2 < m_2 \le 2M_2}
\sum_{|m_3| \le 2M_3} \beta(m_3/M_3)\, f\Bigl(\frac{m_1 u + m_3}{m_2}\Bigr),$$
where $\beta$ is the symmetric bump. -/
public theorem affineSum_le_smoothAffineSum {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (M₁ M₂ : ℕ)
    {M₃ : ℕ} (hM₃ : 1 ≤ M₃) (u : ℝ) :
    affineSum f M₁ M₂ M₃ u ≤ smoothAffineSum f M₁ M₂ M₃ u := by
  unfold affineSum smoothAffineSum
  refine Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => ?_
  calc ∑ m₃ ∈ Finset.Icc (-(M₃ : ℤ)) M₃, f ((m₁ * u + m₃) / m₂)
      = ∑ m₃ ∈ Finset.Icc (-(M₃ : ℤ)) M₃, symBump (m₃ / M₃) * f ((m₁ * u + m₃) / m₂) := by
        refine Finset.sum_congr rfl fun m₃ hm₃ => ?_
        rw [symBump_eq_one, one_mul]
        rw [Finset.mem_Icc] at hm₃
        have hM : (0 : ℝ) < M₃ := by exact_mod_cast hM₃
        rw [abs_div, abs_of_pos hM, div_le_one hM]
        have : |m₃| ≤ M₃ := abs_le.mpr hm₃
        exact_mod_cast this
    _ ≤ ∑ m₃ ∈ Finset.Icc (-(2 * M₃ : ℤ)) (2 * M₃),
          symBump (m₃ / M₃) * f ((m₁ * u + m₃) / m₂) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) (by omega))
          fun _ _ _ => mul_nonneg (symBump_nonneg _) (hf _)

private theorem smoothAffineSum_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (M₁ M₂ M₃ : ℕ)
    (u : ℝ) : 0 ≤ smoothAffineSum f M₁ M₂ M₃ u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (symBump_nonneg _) (hf _)

private theorem smoothAffineSum_le {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (M₁ M₂ M₃ : ℕ) (u : ℝ) :
    smoothAffineSum f M₁ M₂ M₃ u ≤ affineSum f M₁ M₂ (2 * M₃) u := by
  unfold affineSum smoothAffineSum
  refine Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ =>
    Finset.sum_le_sum fun m₃ _ => ?_
  exact mul_le_of_le_one_left (hf _) (symBump_le_one _)

/-- **Continuity of the smoothed sum.** For a continuous function $f$ and natural $M_1, M_2, M_3$,
the smoothed sum of affine images $u \mapsto \sum_{M_1 < |m_1| \le 2M_1} \sum_{M_2 < m_2 \le 2M_2}
\sum_{|m_3| \le 2M_3} \beta(m_3/M_3)\, f\bigl(\frac{m_1 u + m_3}{m_2}\bigr)$ is continuous. -/
public theorem continuous_smoothAffineSum {f : ℝ → ℝ} (hf : Continuous f) (M₁ M₂ M₃ : ℕ) :
    Continuous (smoothAffineSum f M₁ M₂ M₃) := by
  unfold smoothAffineSum
  fun_prop

/-- **Bounded support of the smoothed sum.** Let $R \ge 0$ and let $f \ge 0$ vanish outside
$[-R, R]$. For natural $M_1, M_2, M_3$, the smoothed sum of affine images $u \mapsto
\sum_{M_1 < |m_1| \le 2M_1} \sum_{M_2 < m_2 \le 2M_2} \sum_{|m_3| \le 2M_3} \beta(m_3/M_3)\,
f\bigl(\frac{m_1 u + m_3}{m_2}\bigr)$ vanishes at every $u$ with $|u| > 2RM_2 + 2M_3$. -/
public theorem smoothAffineSum_eq_zero {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ x, R < |x| → f x = 0) (M₁ M₂ M₃ : ℕ) {u : ℝ}
    (hu : 2 * R * M₂ + 2 * M₃ < |u|) : smoothAffineSum f M₁ M₂ M₃ u = 0 := by
  have h1 := smoothAffineSum_le hf M₁ M₂ M₃ u
  rw [affineSum_eq_zero hR0 hR M₁ M₂ (2 * M₃) (by push_cast; exact hu)] at h1
  exact le_antisymm h1 (smoothAffineSum_nonneg hf M₁ M₂ M₃ u)

/-- **Integrability of the smoothed sum and of its square.** Let $R \ge 0$ and let $f \ge 0$ be
continuous and vanish outside $[-R, R]$. For natural $M_1, M_2, M_3$, the smoothed sum of affine
images $u \mapsto \sum_{M_1 < |m_1| \le 2M_1} \sum_{M_2 < m_2 \le 2M_2} \sum_{|m_3| \le 2M_3}
\beta(m_3/M_3)\, f\bigl(\frac{m_1 u + m_3}{m_2}\bigr)$ and its square are integrable on
$\mathbb{R}$. -/
public theorem integrable_smoothAffineSum {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hc : Continuous f)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ x, R < |x| → f x = 0) (M₁ M₂ M₃ : ℕ) :
    Integrable (smoothAffineSum f M₁ M₂ M₃) ∧
      Integrable fun u => smoothAffineSum f M₁ M₂ M₃ u ^ 2 := by
  have hcs : HasCompactSupport (smoothAffineSum f M₁ M₂ M₃) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * R * M₂ + 2 * M₃))
      (b := 2 * R * M₂ + 2 * M₃)) fun u hu => ?_
    refine smoothAffineSum_eq_zero hf hR0 hR M₁ M₂ M₃ ?_
    by_contra h
    push Not at h
    exact hu (abs_le.mp h)
  have hcont := continuous_smoothAffineSum hc M₁ M₂ M₃
  exact ⟨hcont.integrable_of_hasCompactSupport hcs,
    ((continuous_pow 2).comp hcont).integrable_of_hasCompactSupport
      (hcs.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))⟩


private theorem integrable_comp_affine' {F : ℝ → ℂ} (hF : Integrable F) {m₁ m₃ : ℤ} {m₂ : ℕ}
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) : Integrable fun u : ℝ => F ((m₁ * u + m₃) / m₂) := by
  have h1 : (m₁ : ℝ) ≠ 0 := by exact_mod_cast hm₁
  have h2 : (m₂ : ℝ) ≠ 0 := by exact_mod_cast hm₂
  have e : (fun u : ℝ => F ((m₁ * u + m₃) / m₂)) =
      fun u => (fun y => F (y + m₃ / m₂)) ((m₁ / m₂) * u) := by
    funext u
    congr 1
    field_simp
  rw [e]
  exact (hF.comp_add_right ((m₃ : ℝ) / m₂)).comp_mul_left' (div_ne_zero h1 h2)

private theorem mem_shell_ne_zero {M₁ : ℕ} {m₁ : ℤ}
    (hm : m₁ ∈ (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁)).filter (fun m => (M₁ : ℤ) < |m|)) :
    m₁ ≠ 0 := by
  rintro rfl
  simp at hm
  omega

private theorem mem_Ioc_ne_zero {M₂ m₂ : ℕ} (hm : m₂ ∈ Finset.Ioc M₂ (2 * M₂)) : m₂ ≠ 0 := by
  rw [Finset.mem_Ioc] at hm
  omega

namespace AffineHyp

variable {c θ T S : ℝ} {A : ℕ → ℝ} {f : ℝ → ℝ}

private theorem abs_gt_eq_zero (h : AffineHyp c θ A T S f) (hc : 0 < c) (x : ℝ)
    (hx : c < |x|) : f x = 0 := by
  refine h.eq_zero_of_notMem fun hm => ?_
  have hx0 : 0 < x := lt_of_lt_of_le (inv_pos.mpr hc) hm.1
  rw [abs_of_pos hx0] at hx
  linarith [hm.2]

/-- **Formula for the Fourier transform of the smoothed sum.** Under the hypotheses on $f$, for
natural $M_1, M_2, M_3$ and real $\xi$, the Fourier transform at $\xi$ of the smoothed sum of affine
images $u \mapsto \sum \beta(m_3/M_3)\, f\bigl(\frac{m_1 u + m_3}{m_2}\bigr)$ is
$$\sum_{M_1 < |m_1| \le 2M_1} \sum_{M_2 < m_2 \le 2M_2} \sum_{|m_3| \le 2M_3} \beta(m_3/M_3)\,
\frac{m_2}{|m_1|}\, e\Bigl(\frac{m_3 \xi}{m_1}\Bigr)\, \hat f\Bigl(\frac{m_2 \xi}{m_1}\Bigr),$$
where $e(x) = e^{2\pi i x}$. -/
public theorem fourier_smoothAffineSum (h : AffineHyp c θ A T S f) (M₁ M₂ M₃ : ℕ) (ξ : ℝ) :
    𝓕 (fun u : ℝ => (smoothAffineSum f M₁ M₂ M₃ u : ℂ)) ξ =
      ∑ m₁ ∈ (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁)).filter (fun m => (M₁ : ℤ) < |m|),
        ∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), ∑ m₃ ∈ Finset.Icc (-(2 * M₃ : ℤ)) (2 * M₃),
          (symBump (m₃ / M₃) : ℂ) * ((((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) *
            ((𝐞 (m₃ * (ξ / m₁)) : ℂ) * 𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ξ / m₁))) := by
  have hint : ∀ (m₁ : ℤ) (m₂ : ℕ) (m₃ : ℤ), m₁ ≠ 0 → m₂ ≠ 0 →
      Integrable fun u : ℝ => (symBump (m₃ / M₃) : ℂ) * (f ((m₁ * u + m₃) / m₂) : ℂ) :=
    fun m₁ m₂ m₃ h1 h2 => (integrable_comp_affine' (F := fun x => (f x : ℂ))
      h.integrable_ofReal h1 h2).const_mul _
  have e : (fun u : ℝ => (smoothAffineSum f M₁ M₂ M₃ u : ℂ)) = fun u =>
      ∑ m₁ ∈ (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁)).filter (fun m => (M₁ : ℤ) < |m|),
        ∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), ∑ m₃ ∈ Finset.Icc (-(2 * M₃ : ℤ)) (2 * M₃),
          (symBump (m₃ / M₃) : ℂ) * (f ((m₁ * u + m₃) / m₂) : ℂ) := by
    funext u
    unfold smoothAffineSum
    push_cast
    rfl
  rw [e, fourier_finset_sum _ _ fun m₁ hm₁ => integrable_finsetSum _ fun m₂ hm₂ =>
    integrable_finsetSum _ fun m₃ _ => hint m₁ m₂ m₃ (mem_shell_ne_zero hm₁)
      (mem_Ioc_ne_zero hm₂)]
  refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
  rw [fourier_finset_sum _ _ fun m₂ hm₂ => integrable_finsetSum _ fun m₃ _ =>
    hint m₁ m₂ m₃ (mem_shell_ne_zero hm₁) (mem_Ioc_ne_zero hm₂)]
  refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
  rw [fourier_finset_sum _ _ fun m₃ _ =>
    hint m₁ m₂ m₃ (mem_shell_ne_zero hm₁) (mem_Ioc_ne_zero hm₂)]
  refine Finset.sum_congr rfl fun m₃ _ => ?_
  rw [fourier_const_mul, fourier_comp_affine (fun x => (f x : ℂ)) (mem_shell_ne_zero hm₁)
    (mem_Ioc_ne_zero hm₂)]

/-- **Bound for the Fourier transform of the smoothed sum.** With
$P(\alpha) = \sum_{|m_3| \le 2M_3} e(m_3\alpha) \beta(m_3/M_3)$,
$|\hat g(\xi)| \le \sum_{m_1} \bigl|\sum_{m_2} \frac{m_2}{|m_1|}
\hat f\bigl(\frac{m_2\xi}{m_1}\bigr)\bigr|\, |P(\xi/m_1)|$. -/
public theorem norm_fourier_smoothAffineSum_le (h : AffineHyp c θ A T S f) (M₁ M₂ M₃ : ℕ)
    (ξ : ℝ) :
    ‖𝓕 (fun u : ℝ => (smoothAffineSum f M₁ M₂ M₃ u : ℂ)) ξ‖ ≤
      ∑ m₁ ∈ (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁)).filter (fun m => (M₁ : ℤ) < |m|),
        ‖∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), (((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) *
            𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ξ / m₁)‖ *
          ‖∑ m₃ ∈ Finset.Icc (-(2 * M₃ : ℤ)) (2 * M₃),
            (𝐞 (m₃ * (ξ / m₁)) : ℂ) * (symBump (m₃ / M₃) : ℂ)‖ := by
  rw [h.fourier_smoothAffineSum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m₁ _ => le_of_eq ?_)
  rw [← norm_mul, Finset.sum_mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₃ _ => ?_
  ring

/-- **Integrability of the Fourier transform of the smoothed sum.** Under the hypotheses on $f$, for
natural $M_1, M_2, M_3$, the Fourier transform of the smoothed sum of affine images $u \mapsto \sum
\beta(m_3/M_3)\, f\bigl(\frac{m_1 u + m_3}{m_2}\bigr)$ is integrable on $\mathbb{R}$. -/
public theorem integrable_fourier_smoothAffineSum (h : AffineHyp c θ A T S f)
    (M₁ M₂ M₃ : ℕ) :
    Integrable (𝓕 (fun u : ℝ => (smoothAffineSum f M₁ M₂ M₃ u : ℂ))) := by
  have e := funext (h.fourier_smoothAffineSum M₁ M₂ M₃)
  rw [e]
  refine integrable_finsetSum _ fun m₁ hm₁ => integrable_finsetSum _ fun m₂ hm₂ =>
    integrable_finsetSum _ fun m₃ _ => ?_
  have h1 : (m₁ : ℝ) ≠ 0 := by exact_mod_cast mem_shell_ne_zero hm₁
  have h2 : (m₂ : ℝ) ≠ 0 := by exact_mod_cast mem_Ioc_ne_zero hm₂
  have hF : Integrable fun ξ : ℝ => 𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ξ / m₁) := by
    have := h.integrable_fourier.comp_mul_left' (div_ne_zero h2 h1)
    refine this.congr (Eventually.of_forall fun ξ => ?_)
    change 𝓕 (fun u : ℝ => (f u : ℂ)) ((m₂ : ℝ) / m₁ * ξ) = 𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ξ / m₁)
    rw [show (m₂ : ℝ) / m₁ * ξ = m₂ * ξ / m₁ by ring]
  have hmeas : Continuous fun ξ : ℝ => ((𝐞 (m₃ * (ξ / m₁)) : Circle) : ℂ) :=
    continuous_induced_rng.mp (Real.continuous_fourierChar.comp (by fun_prop))
  exact ((Integrable.bdd_mul (f := fun ξ : ℝ => ((𝐞 (m₃ * (ξ / m₁)) : Circle) : ℂ)) (c := 1) hF
    hmeas.aestronglyMeasurable (Eventually.of_forall fun ξ => by simp)).const_mul
    ((symBump (m₃ / M₃) : ℂ) * (((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ))).congr
      (Eventually.of_forall fun ξ => by ring)

/-- **Reduction to the Fourier side.** For $c \ge 1$ and $M_3 \ge 1$, the integral of the
squared sums of affine images is at most $\int |\hat g|^2$, $g$ the smoothed sum. -/
public theorem affineIntegral_le_integral_fourier (h : AffineHyp c θ A T S f) (hc : 1 ≤ c)
    (M₁ M₂ : ℕ) {M₃ : ℕ} (hM₃ : 1 ≤ M₃) :
    affineIntegral f M₁ M₂ M₃ ≤
      ∫ ξ, ‖𝓕 (fun u : ℝ => (smoothAffineSum f M₁ M₂ M₃ u : ℂ)) ξ‖ ^ 2 := by
  have hR : ∀ x, c < |x| → f x = 0 := h.abs_gt_eq_zero (by linarith)
  obtain ⟨hi1, hi2⟩ := integrable_smoothAffineSum h.nonneg h.cont (by linarith) hR M₁ M₂ M₃
  rw [← integral_sq_eq_integral_norm_fourier_sq (continuous_smoothAffineSum h.cont M₁ M₂ M₃)
    hi1 (h.integrable_fourier_smoothAffineSum M₁ M₂ M₃), affineIntegral_eq]
  refine integral_mono_of_nonneg (Eventually.of_forall fun u => sq_nonneg _) hi2
    (Eventually.of_forall fun u => ?_)
  exact pow_le_pow_left₀ (affineSum_nonneg h.nonneg M₁ M₂ M₃ u)
    (affineSum_le_smoothAffineSum h.nonneg M₁ M₂ hM₃ u) 2

end AffineHyp

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
