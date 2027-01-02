/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistributionFourier

/-!
# The dual form of the frequency integral near the integers

This file carries out the second Fourier-analytic step of the proof of Lemma 9.2 of
[Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues].
For $L, M_3 > 0$ and $k \ge 2$ let $\chi(t) = (1 + M_3|t|)^{-k}$ and
$$\Omega(\zeta) = \sum_{|\ell| \le \lceil 4L \rceil} \beta\Bigl(\frac{\ell}{2L}\Bigr)
\chi(\zeta - \ell),$$
a smooth weight concentrated near the integers $|\ell| \lesssim L$. For integrable $f$, with
$\hat f$ its Fourier transform, and natural numbers $m_2, m_2'$,
$$\int \Omega(\zeta)\, \hat f(m_2 \zeta)\, \overline{\hat f(m_2'\zeta)}\, d\zeta
= \iint f(u) f(u')\, \hat\Omega(m_2 u - m_2' u')\, du'\, du,$$
and $|\hat\Omega(x)| \le \|\chi\|_1\, |Z(x)|$ with
$Z(x) = \sum_{\ell} e(-\ell x)\, \beta(\ell/2L)$, which Poisson summation controls.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Filter Topology
open scoped ContDiff FourierTransform Real

/-- **The profile $\chi$.** $\chi(t) = (1 + M_3 |t|)^{-k}$. -/
@[expose] public def chiFun (M₃ : ℝ) (k : ℕ) (t : ℝ) : ℝ := ((1 + M₃ * |t|) ^ k)⁻¹

/-- **The weight $\Omega$.** $\Omega(\zeta) = \sum_{|\ell| \le \lceil 4L \rceil}
\beta(\ell/2L)\, \chi(\zeta - \ell)$. -/
@[expose] public def omegaFun (L M₃ : ℝ) (k : ℕ) (ζ : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc (-⌈4 * L⌉) ⌈4 * L⌉, symBump (ℓ / (2 * L)) * chiFun M₃ k (ζ - ℓ)

/-- **The sum $Z$.** $Z(x) = \sum_{|\ell| \le \lceil 4L \rceil} e(-\ell x)\, \beta(\ell/2L)$. -/
@[expose] public def zFun (L x : ℝ) : ℂ :=
  ∑ ℓ ∈ Finset.Icc (-⌈4 * L⌉) ⌈4 * L⌉, (𝐞 (ℓ * (-x)) : ℂ) * (symBump (ℓ / (2 * L)) : ℂ)

section

variable {M₃ L : ℝ} {k : ℕ}

/-- **Nonnegativity of $\chi$.** For $M_3 \ge 0$, natural $k$ and real $t$,
$\chi(t) = (1 + M_3 |t|)^{-k} \ge 0$. -/
public theorem chiFun_nonneg (hM : 0 ≤ M₃) (t : ℝ) : 0 ≤ chiFun M₃ k t := by
  unfold chiFun
  positivity

/-- **$\chi$ is at most one.** For $M_3 \ge 0$, natural $k$ and real $t$,
$\chi(t) = (1 + M_3 |t|)^{-k} \le 1$. -/
public theorem chiFun_le_one (hM : 0 ≤ M₃) (t : ℝ) : chiFun M₃ k t ≤ 1 := by
  unfold chiFun
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by have := abs_nonneg t; nlinarith))

/-- **Continuity of $\chi$.** For $M_3 \ge 0$ and natural $k$, the function
$\chi(t) = (1 + M_3 |t|)^{-k}$ is continuous. -/
public theorem continuous_chiFun (hM : 0 ≤ M₃) : Continuous (chiFun M₃ k) := by
  unfold chiFun
  refine Continuous.inv₀ (by fun_prop) fun t => ?_
  have := abs_nonneg t
  positivity

private theorem chiFun_le_rat (hM : 0 < M₃) (hk : 2 ≤ k) (t : ℝ) :
    chiFun M₃ k t ≤ M₃⁻¹ ^ 2 * (1 / (M₃⁻¹ ^ 2 + t ^ 2)) := by
  unfold chiFun
  have h1 : 1 + M₃ ^ 2 * t ^ 2 ≤ (1 + M₃ * |t|) ^ k := by
    calc 1 + M₃ ^ 2 * t ^ 2 ≤ (1 + M₃ * |t|) ^ 2 := by
          have := abs_nonneg t
          nlinarith [sq_abs t]
      _ ≤ (1 + M₃ * |t|) ^ k :=
          pow_le_pow_right₀ (by have := abs_nonneg t; nlinarith) hk
  have e : M₃⁻¹ ^ 2 * (1 / (M₃⁻¹ ^ 2 + t ^ 2)) = (1 + M₃ ^ 2 * t ^ 2)⁻¹ := by
    field_simp
  rw [e]
  exact inv_anti₀ (by positivity) h1

/-- **Integrability of $\chi$ and its mass.** For $M_3 > 0$ and $k \ge 2$, $\chi$ is integrable
with $\int \chi \le \pi/M_3$. -/
public theorem integrable_chiFun (hM : 0 < M₃) (hk : 2 ≤ k) :
    Integrable (chiFun M₃ k) ∧ ∫ t, chiFun M₃ k t ≤ π / M₃ := by
  have hr := (integrable_one_div_sq_add_sq (inv_pos.mpr hM)).const_mul (M₃⁻¹ ^ 2)
  have hi : Integrable (chiFun M₃ k) :=
    hr.mono' (continuous_chiFun hM.le).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (chiFun_nonneg hM.le t)]
        exact chiFun_le_rat hM hk t)
  refine ⟨hi, (integral_mono hi hr fun t => chiFun_le_rat hM hk t).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, integral_one_div_sq_add_sq (inv_pos.mpr hM)]
  field_simp

/-- **Continuity and integrability of $\Omega$.** For real $L$, $M_3 > 0$ and natural $k \ge 2$, the
weight $\Omega(\zeta) = \sum_{|\ell| \le \lceil 4L \rceil} \beta(\ell/2L)\, \chi(\zeta - \ell)$,
with $\chi(t) = (1 + M_3 |t|)^{-k}$, is continuous and integrable on $\mathbb{R}$. -/
public theorem integrable_omegaFun (hM : 0 < M₃) (hk : 2 ≤ k) :
    Continuous (omegaFun L M₃ k) ∧ Integrable (omegaFun L M₃ k) := by
  have hc := continuous_chiFun (k := k) hM.le
  refine ⟨?_, ?_⟩
  · unfold omegaFun
    exact continuous_finsetSum _ fun ℓ _ => continuous_const.mul
      (hc.comp (continuous_id.sub continuous_const))
  · unfold omegaFun
    exact integrable_finsetSum _ fun ℓ _ =>
      ((integrable_chiFun hM hk).1.comp_sub_right (ℓ : ℝ)).const_mul _

/-- **Nonnegativity of $\Omega$.** For real $L$, $M_3 \ge 0$, natural $k$ and real $\zeta$, the
weight $\Omega(\zeta) = \sum_{|\ell| \le \lceil 4L \rceil} \beta(\ell/2L)\, \chi(\zeta - \ell)$ is
nonnegative. -/
public theorem omegaFun_nonneg (hM : 0 ≤ M₃) (ζ : ℝ) : 0 ≤ omegaFun L M₃ k ζ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (symBump_nonneg _) (chiFun_nonneg hM _)

/-- **Fourier transform of $\Omega$.** For $M_3 > 0$ and $k \ge 2$,
$\bigl|\int \Omega(\zeta) e(-\zeta x)\, d\zeta\bigr| \le (\pi / M_3)\, |Z(x)|$. -/
public theorem norm_fourier_omegaFun_le (hM : 0 < M₃) (hk : 2 ≤ k) (x : ℝ) :
    ‖∫ ζ : ℝ, (omegaFun L M₃ k ζ : ℂ) * (𝐞 (-(ζ * x)) : ℂ)‖ ≤ π / M₃ * ‖zFun L x‖ := by
  obtain ⟨hχi, hχ⟩ := integrable_chiFun (k := k) hM hk
  set χh : ℂ := ∫ t : ℝ, (chiFun M₃ k t : ℂ) * (𝐞 (-(t * x)) : ℂ) with hχh
  have hint : ∀ ℓ : ℤ, Integrable fun ζ : ℝ =>
      (chiFun M₃ k (ζ - ℓ) : ℂ) * (𝐞 (-(ζ * x)) : ℂ) := by
    intro ℓ
    refine (hχi.comp_sub_right (ℓ : ℝ)).ofReal.mul_bdd (c := 1) ?_
      (Eventually.of_forall fun ζ => by simp)
    have : Continuous fun ζ : ℝ => ((𝐞 (-(ζ * x)) : Circle) : ℂ) :=
      continuous_induced_rng.mp (Real.continuous_fourierChar.comp (by fun_prop))
    exact this.aestronglyMeasurable
  have hshift : ∀ ℓ : ℤ, ∫ ζ : ℝ, (chiFun M₃ k (ζ - ℓ) : ℂ) * (𝐞 (-(ζ * x)) : ℂ) =
      (𝐞 (ℓ * (-x)) : ℂ) * χh := by
    intro ℓ
    rw [hχh, ← integral_const_mul,
      ← integral_sub_right_eq_self (fun t : ℝ => (𝐞 (ℓ * (-x)) : ℂ) *
        ((chiFun M₃ k t : ℂ) * (𝐞 (-(t * x)) : ℂ))) (ℓ : ℝ)]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [Real.fourierChar_apply]
    have hexp : cexp (((2 * π * -(ζ * x) : ℝ) : ℂ) * I) =
        cexp (((2 * π * ((ℓ : ℝ) * -x) : ℝ) : ℂ) * I) *
          cexp (((2 * π * -((ζ - ℓ) * x) : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  have e : ∫ ζ : ℝ, (omegaFun L M₃ k ζ : ℂ) * (𝐞 (-(ζ * x)) : ℂ) = χh * zFun L x := by
    have : (fun ζ : ℝ => (omegaFun L M₃ k ζ : ℂ) * (𝐞 (-(ζ * x)) : ℂ)) = fun ζ =>
        ∑ ℓ ∈ Finset.Icc (-⌈4 * L⌉) ⌈4 * L⌉, (symBump (ℓ / (2 * L)) : ℂ) *
          ((chiFun M₃ k (ζ - ℓ) : ℂ) * (𝐞 (-(ζ * x)) : ℂ)) := by
      funext ζ
      unfold omegaFun
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      ring
    rw [this, integral_finsetSum _ fun ℓ _ => (hint ℓ).const_mul _]
    unfold zFun
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [integral_const_mul, hshift]
    ring
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖χh‖ ≤ ∫ t : ℝ, ‖(chiFun M₃ k t : ℂ) * (𝐞 (-(t * x)) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t, chiFun M₃ k t := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp [abs_of_nonneg (chiFun_nonneg hM.le t)]
    _ ≤ π / M₃ := hχ

end


/-! ### The dual identity -/

namespace AffineHyp

variable {c θ T S : ℝ} {A : ℕ → ℝ} {f : ℝ → ℝ}

private theorem fourier_eq_int (f : ℝ → ℝ) (y : ℝ) :
    𝓕 (fun u : ℝ => (f u : ℂ)) y = ∫ u : ℝ, (𝐞 (-(u * y)) : ℂ) * (f u : ℂ) := by
  rw [Real.fourier_real_eq]
  rfl

private theorem conj_fourier_eq_int (f : ℝ → ℝ) (y : ℝ) :
    starRingEnd ℂ (𝓕 (fun u : ℝ => (f u : ℂ)) y) = ∫ u : ℝ, (𝐞 (u * y) : ℂ) * (f u : ℂ) := by
  rw [fourier_eq_int, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [map_mul, Complex.conj_ofReal, Real.fourierChar_apply, ← Complex.exp_conj,
    Complex.conj_I]
  congr 2
  push_cast
  ring

/-- **The dual identity.** For $M_3 > 0$, $k \ge 2$ and natural numbers $m_2, m_2'$,
$\int \Omega(\zeta) \hat f(m_2\zeta) \overline{\hat f(m_2'\zeta)}\, d\zeta
= \int f(u) \int f(u') \hat\Omega(m_2 u - m_2' u')\, du'\, du$, where
$\hat\Omega(x) = \int \Omega(\zeta) e(-\zeta x)\, d\zeta$. -/
public theorem integral_omega_fourier_eq (h : AffineHyp c θ A T S f) {L M₃ : ℝ} {k : ℕ}
    (hM : 0 < M₃) (hk : 2 ≤ k) (m₂ m₂' : ℕ) :
    ∫ ζ : ℝ, (omegaFun L M₃ k ζ : ℂ) * (𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ζ) *
        starRingEnd ℂ (𝓕 (fun u : ℝ => (f u : ℂ)) (m₂' * ζ))) =
      ∫ u : ℝ, (f u : ℂ) * ∫ u' : ℝ, (f u' : ℂ) *
        ∫ ζ : ℝ, (omegaFun L M₃ k ζ : ℂ) * (𝐞 (-(ζ * (m₂ * u - m₂' * u'))) : ℂ) := by
  obtain ⟨hΩc, hΩi⟩ := integrable_omegaFun (L := L) (k := k) hM hk
  set F := 𝓕 (fun u : ℝ => (f u : ℂ)) with hF
  have hFc : Continuous F :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop)
      h.integrable_ofReal
  have hFb : ∀ y, ‖F y‖ ≤ ∫ u, f u := h.norm_fourier_le
  have hec : ∀ g : ℝ × ℝ → ℝ, Continuous g → Continuous fun p => ((𝐞 (g p) : Circle) : ℂ) :=
    fun g hg => continuous_induced_rng.mp (Real.continuous_fourierChar.comp hg)
  -- first swap
  have hint1 : Integrable (fun p : ℝ × ℝ => (omegaFun L M₃ k p.1 : ℂ) *
      (starRingEnd ℂ (F (m₂' * p.1)) * ((𝐞 (-(p.2 * (m₂ * p.1))) : ℂ) * (f p.2 : ℂ))))
      (volume.prod volume) := by
    refine ((hΩi.mul_prod h.integrable).const_mul (∫ u, f u)).mono' ?_
      (Eventually.of_forall fun p => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have h1 := hec (fun p : ℝ × ℝ => -(p.2 * (m₂ * p.1))) (by fun_prop)
      have h2 : Continuous fun p : ℝ × ℝ => F (m₂' * p.1) := hFc.comp (by fun_prop)
      have h3 : Continuous fun p : ℝ × ℝ => (omegaFun L M₃ k p.1 : ℂ) :=
        continuous_ofReal.comp (hΩc.comp continuous_fst)
      have h4 : Continuous fun p : ℝ × ℝ => (f p.2 : ℂ) :=
        continuous_ofReal.comp (h.cont.comp continuous_snd)
      exact h3.mul ((continuous_star.comp h2).mul (h1.mul h4))
    · simp only [norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (omegaFun_nonneg hM.le _), abs_of_nonneg (h.nonneg _)]
      have h0 := omegaFun_nonneg (L := L) (k := k) hM.le p.1
      have h0' := h.nonneg p.2
      nlinarith [mul_le_mul_of_nonneg_left (hFb (m₂' * p.1)) (mul_nonneg h0 h0')]
  have step1 : ∫ ζ : ℝ, (omegaFun L M₃ k ζ : ℂ) * (F (m₂ * ζ) * starRingEnd ℂ (F (m₂' * ζ))) =
      ∫ u : ℝ, (f u : ℂ) * ∫ ζ : ℝ, (omegaFun L M₃ k ζ : ℂ) *
        (starRingEnd ℂ (F (m₂' * ζ)) * (𝐞 (-(u * (m₂ * ζ))) : ℂ)) := by
    calc ∫ ζ : ℝ, (omegaFun L M₃ k ζ : ℂ) * (F (m₂ * ζ) * starRingEnd ℂ (F (m₂' * ζ)))
        = ∫ ζ : ℝ, ∫ u : ℝ, (omegaFun L M₃ k ζ : ℂ) * (starRingEnd ℂ (F (m₂' * ζ)) *
            ((𝐞 (-(u * (m₂ * ζ))) : ℂ) * (f u : ℂ))) := by
          refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
          beta_reduce
          rw [integral_const_mul, integral_const_mul, hF, fourier_eq_int]
          ring
      _ = ∫ u : ℝ, ∫ ζ : ℝ, (omegaFun L M₃ k ζ : ℂ) * (starRingEnd ℂ (F (m₂' * ζ)) *
            ((𝐞 (-(u * (m₂ * ζ))) : ℂ) * (f u : ℂ))) := integral_integral_swap hint1
      _ = _ := by
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          beta_reduce
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
          ring
  rw [step1]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  beta_reduce
  congr 1
  -- second swap
  have hint2 : Integrable (fun p : ℝ × ℝ => (omegaFun L M₃ k p.1 : ℂ) *
      (((𝐞 (p.2 * (m₂' * p.1))) : ℂ) * (f p.2 : ℂ) * (𝐞 (-(u * (m₂ * p.1))) : ℂ)))
      (volume.prod volume) := by
    refine (hΩi.mul_prod h.integrable).mono' ?_ (Eventually.of_forall fun p => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have h1 := hec (fun p : ℝ × ℝ => p.2 * (m₂' * p.1)) (by fun_prop)
      have h1' := hec (fun p : ℝ × ℝ => -(u * (m₂ * p.1))) (by fun_prop)
      have h3 : Continuous fun p : ℝ × ℝ => (omegaFun L M₃ k p.1 : ℂ) :=
        continuous_ofReal.comp (hΩc.comp continuous_fst)
      have h4 : Continuous fun p : ℝ × ℝ => (f p.2 : ℂ) :=
        continuous_ofReal.comp (h.cont.comp continuous_snd)
      exact h3.mul ((h1.mul h4).mul h1')
    · simp only [norm_mul, Circle.norm_coe, one_mul, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (omegaFun_nonneg hM.le _), abs_of_nonneg (h.nonneg _)]
      exact le_rfl
  calc ∫ ζ : ℝ, (omegaFun L M₃ k ζ : ℂ) *
        (starRingEnd ℂ (F (m₂' * ζ)) * (𝐞 (-(u * (m₂ * ζ))) : ℂ))
      = ∫ ζ : ℝ, ∫ u' : ℝ, (omegaFun L M₃ k ζ : ℂ) *
          (((𝐞 (u' * (m₂' * ζ))) : ℂ) * (f u' : ℂ) * (𝐞 (-(u * (m₂ * ζ))) : ℂ)) := by
        refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
        beta_reduce
        rw [hF, conj_fourier_eq_int, ← integral_mul_const, ← integral_const_mul]
    _ = ∫ u' : ℝ, ∫ ζ : ℝ, (omegaFun L M₃ k ζ : ℂ) *
          (((𝐞 (u' * (m₂' * ζ))) : ℂ) * (f u' : ℂ) * (𝐞 (-(u * (m₂ * ζ))) : ℂ)) :=
        integral_integral_swap hint2
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun u' => ?_)
        beta_reduce
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
        simp only [Real.fourierChar_apply]
        have hexp : cexp (((2 * π * (u' * (m₂' * ζ)) : ℝ) : ℂ) * I) *
            cexp (((2 * π * -(u * (m₂ * ζ)) : ℝ) : ℂ) * I) =
            cexp (((2 * π * -(ζ * (m₂ * u - m₂' * u')) : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [← hexp]
        ring

end AffineHyp


/-! ### Concentration near the integers and the union bound -/

private theorem abs_neg_sub_round (x : ℝ) : |-x - round (-x)| = |x - round x| := by
  apply le_antisymm
  · have := round_le (-x) (-round x)
    rwa [show -x - ((-round x : ℤ) : ℝ) = -(x - round x) by push_cast; ring, abs_neg] at this
  · have := round_le x (-round (-x))
    rwa [show x - ((-round (-x) : ℤ) : ℝ) = -(-x - round (-x)) by push_cast; ring, abs_neg]
      at this

/-- **Poisson bound for $Z$.** For every $k \ge 0$ there is $C \ge 0$ such that for $L \ge 1/2$
and real $x$, $(1 + 2L\|x\|)^k |Z(x)| \le C \cdot 2L$. -/
public theorem exists_zFun_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L x : ℝ, 1 / 2 ≤ L →
      (1 + 2 * L * |x - round x|) ^ k * ‖zFun L x‖ ≤ C * (2 * L) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sum_exp_symBump_le k
  refine ⟨C, hC0, fun L x hL => ?_⟩
  have h := hC (2 * L) (-x) (Finset.Icc (-⌈4 * L⌉) ⌈4 * L⌉) (by linarith) (fun m hm => ?_)
  · rw [abs_neg_sub_round] at h
    exact h
  · refine symBump_eq_zero ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
    have hL0 : 0 < 2 * L := by linarith
    rw [abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
    have h4 : 4 * L < |(m : ℝ)| := by
      rcases hm with hm | hm
      · have : (m : ℝ) < -⌈4 * L⌉ := by exact_mod_cast hm
        rw [abs_of_neg (by linarith [Int.le_ceil (4 * L)])]
        linarith [Int.le_ceil (4 * L)]
      · have : (⌈4 * L⌉ : ℝ) < m := by exact_mod_cast hm
        rw [abs_of_pos (by linarith [Int.le_ceil (4 * L)])]
        linarith [Int.le_ceil (4 * L)]
    linarith

namespace AffineHyp

variable {c θ T S : ℝ} {A : ℕ → ℝ} {f : ℝ → ℝ}

-- The near/far split of `Z` and the union bound over `j`, pointwise.
private theorem pointwise_near_far (h : AffineHyp c θ A T S f) (hc : 1 ≤ c) {L η δ CZ : ℝ}
    {k : ℕ} (hL : 1 / 2 ≤ L)
    (hCZ : ∀ x : ℝ, (1 + 2 * L * |x - round x|) ^ k * ‖zFun L x‖ ≤ CZ * (2 * L))
    {M₂ m₂ m₂' J : ℕ} (hM₂ : 1 ≤ M₂) (hm₂ : m₂ ∈ Finset.Ioc M₂ (2 * M₂))
    (hm₂' : m₂' ∈ Finset.Ioc M₂ (2 * M₂)) (hJ : 5 * c * M₂ ≤ J)
    (hr : T ^ η / (2 * L) ≤ M₂ * T ^ (δ - 1)) {u : ℝ} (hu : u ∈ Set.Icc c⁻¹ c) (u' : ℝ) :
    f u' * ‖zFun L (m₂ * u - m₂' * u')‖ ≤ CZ * (2 * L) *
      (∑ j ∈ Finset.Icc (-(J : ℤ)) J, (Set.Icc ((m₂ * u + j) / m₂' - T ^ (δ - 1))
        ((m₂ * u + j) / m₂' + T ^ (δ - 1))).indicator f u' + ((1 + T ^ η) ^ k)⁻¹ * f u') := by
  have hT : 0 < T := by linarith [h.one_le]
  have hL0 : 0 < 2 * L := by linarith
  have hCZ0 : 0 ≤ CZ * (2 * L) := le_trans (by positivity) (hCZ 0)
  have hf := h.nonneg u'
  rw [Finset.mem_Ioc] at hm₂ hm₂'
  have hm2r : (0 : ℝ) < m₂' := by exact_mod_cast (by omega : 0 < m₂')
  have hm2r1 : (1 : ℝ) ≤ m₂' := by exact_mod_cast (by omega : 1 ≤ m₂')
  by_cases hfu : f u' = 0
  · rw [hfu, zero_mul]
    refine mul_nonneg hCZ0 (add_nonneg (Finset.sum_nonneg fun j _ => ?_) (by simp))
    exact Set.indicator_nonneg (fun x _ => h.nonneg x) _
  have hu' := h.supp u' hfu
  set x := (m₂ : ℝ) * u - m₂' * u' with hx
  set n := round x with hn
  have hZ := hCZ x
  have hind0 : ∀ j ∈ Finset.Icc (-(J : ℤ)) J, 0 ≤ (Set.Icc ((m₂ * u + j) / m₂' - T ^ (δ - 1))
      ((m₂ * u + j) / m₂' + T ^ (δ - 1))).indicator f u' :=
    fun j _ => Set.indicator_nonneg (fun x _ => h.nonneg x) _
  have hq0 : 0 ≤ ((1 + T ^ η) ^ k)⁻¹ * f u' := by
    have := Real.rpow_pos_of_pos hT η
    positivity
  by_cases hnear : |x - n| ≤ T ^ η / (2 * L)
  · -- the term `j = -n` of the union bound contains `u'`
    have hZ1 : ‖zFun L x‖ ≤ CZ * (2 * L) := by
      have h1 : 1 ≤ (1 + 2 * L * |x - n|) ^ k :=
        one_le_pow₀ (by have := abs_nonneg (x - n); nlinarith)
      exact le_trans (le_mul_of_one_le_left (norm_nonneg _) h1) hZ
    have hj : -n ∈ Finset.Icc (-(J : ℤ)) J := by
      have hc0 : 0 < c := by linarith
      have hux : |x| ≤ 4 * c * M₂ := by
        rw [hx]
        have hm2 : (m₂ : ℝ) ≤ 2 * M₂ := by exact_mod_cast hm₂.2
        have hm2' : (m₂' : ℝ) ≤ 2 * M₂ := by exact_mod_cast hm₂'.2
        have hm20 : (0 : ℝ) ≤ m₂ := Nat.cast_nonneg _
        have hu0 : 0 ≤ u := le_trans (inv_nonneg.mpr hc0.le) hu.1
        have hu0' : 0 ≤ u' := le_trans (inv_nonneg.mpr hc0.le) hu'.1
        rw [abs_le]
        constructor <;> nlinarith [hu.2, hu'.2]
      have hn1 : |(n : ℝ)| ≤ |x| + 1 / 2 := by
        have h1 : |x - n| ≤ 1 / 2 := by rw [hn]; exact abs_sub_round x
        have h2 := abs_sub_abs_le_abs_sub (n : ℝ) x
        rw [abs_sub_comm (n : ℝ) x] at h2
        linarith
      have hcM : (1 : ℝ) ≤ c * M₂ := by
        have : (1 : ℝ) ≤ M₂ := by exact_mod_cast hM₂
        nlinarith
      have : |(n : ℝ)| ≤ J := by
        have hJr : 5 * c * M₂ ≤ (J : ℝ) := hJ
        linarith
      have h2 : |n| ≤ (J : ℤ) := by exact_mod_cast this
      rw [Finset.mem_Icc]
      constructor <;> linarith [abs_le.mp h2]
    have hmem : u' ∈ Set.Icc ((m₂ * u + ((-n : ℤ) : ℝ)) / m₂' - T ^ (δ - 1))
        ((m₂ * u + ((-n : ℤ) : ℝ)) / m₂' + T ^ (δ - 1)) := by
      have hd : |u' - (m₂ * u + ((-n : ℤ) : ℝ)) / m₂'| ≤ T ^ (δ - 1) := by
        have e : u' - (m₂ * u + ((-n : ℤ) : ℝ)) / m₂' = -(x - n) / m₂' := by
          rw [hx]
          push_cast
          field_simp
          ring
        rw [e, abs_div, abs_neg, abs_of_pos hm2r]
        have hM2m : (M₂ : ℝ) ≤ m₂' := by exact_mod_cast hm₂'.1.le
        rw [div_le_iff₀ hm2r]
        calc |x - n| ≤ T ^ η / (2 * L) := hnear
          _ ≤ M₂ * T ^ (δ - 1) := hr
          _ ≤ T ^ (δ - 1) * m₂' := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left hM2m (Real.rpow_pos_of_pos hT _).le
      rw [abs_le] at hd
      exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
    have hsum : f u' ≤ ∑ j ∈ Finset.Icc (-(J : ℤ)) J, (Set.Icc ((m₂ * u + j) / m₂' - T ^ (δ - 1))
        ((m₂ * u + j) / m₂' + T ^ (δ - 1))).indicator f u' := by
      have := Finset.single_le_sum hind0 hj
      rw [Set.indicator_of_mem hmem] at this
      exact this
    calc f u' * ‖zFun L x‖ ≤ f u' * (CZ * (2 * L)) := mul_le_mul_of_nonneg_left hZ1 hf
      _ = CZ * (2 * L) * f u' := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hCZ0
  · -- far from the integers `Z` is small
    push Not at hnear
    have hpow : (1 + T ^ η) ^ k ≤ (1 + 2 * L * |x - n|) ^ k := by
      refine pow_le_pow_left₀ (by have := Real.rpow_pos_of_pos hT η; positivity) ?_ k
      have : T ^ η = 2 * L * (T ^ η / (2 * L)) := by field_simp
      nlinarith
    have hZ2 : ‖zFun L x‖ ≤ CZ * (2 * L) * ((1 + T ^ η) ^ k)⁻¹ := by
      have hp0 : 0 < (1 + T ^ η) ^ k := by have := Real.rpow_pos_of_pos hT η; positivity
      rw [← div_eq_mul_inv, le_div_iff₀ hp0]
      calc ‖zFun L x‖ * (1 + T ^ η) ^ k ≤ ‖zFun L x‖ * (1 + 2 * L * |x - n|) ^ k :=
            mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ ≤ CZ * (2 * L) := by rw [mul_comm]; exact hZ
    calc f u' * ‖zFun L x‖ ≤ f u' * (CZ * (2 * L) * ((1 + T ^ η) ^ k)⁻¹) :=
          mul_le_mul_of_nonneg_left hZ2 hf
      _ = CZ * (2 * L) * (((1 + T ^ η) ^ k)⁻¹ * f u') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Finset.sum_nonneg hind0]) hCZ0

end AffineHyp


namespace AffineHyp

variable {c θ T S : ℝ} {A : ℕ → ℝ} {f : ℝ → ℝ}

/-- **Bound for the dual integrals.** Under the hypotheses on $f$, with $c \ge 1$, $M_3 > 0$,
$k \ge 2$, $L \ge 1/2$, $C_Z$ the Poisson constant of $Z$, $M_2 < m_2, m_2' \le 2M_2$,
$5cM_2 \le J$ and $T^{\eta}/(2L) \le M_2 T^{\delta - 1}$,
$$\Bigl|\int \Omega(\zeta) \hat f(m_2\zeta) \overline{\hat f(m_2'\zeta)}\, d\zeta\Bigr|
\le \frac{\pi}{M_3} C_Z 2L \Bigl(\frac1T \int f(u) \sum_{|j| \le J}
\tilde f\Bigl(\frac{m_2 u + j}{m_2'}\Bigr) du + (1 + T^{\eta})^{-k} \Bigl(\int f\Bigr)^2\Bigr),$$
where $\tilde f$ is the smoothing of $f$ at scale $T^{\delta}/T$. -/
public theorem norm_integral_omega_fourier_le (h : AffineHyp c θ A T S f) (hc : 1 ≤ c)
    {L M₃ η δ CZ : ℝ} {k : ℕ} (hM : 0 < M₃) (hk : 2 ≤ k) (hL : 1 / 2 ≤ L)
    (hCZ : ∀ x : ℝ, (1 + 2 * L * |x - round x|) ^ k * ‖zFun L x‖ ≤ CZ * (2 * L))
    {M₂ m₂ m₂' J : ℕ} (hM₂ : 1 ≤ M₂) (hm₂ : m₂ ∈ Finset.Ioc M₂ (2 * M₂))
    (hm₂' : m₂' ∈ Finset.Ioc M₂ (2 * M₂)) (hJ : 5 * c * M₂ ≤ J)
    (hr : T ^ η / (2 * L) ≤ M₂ * T ^ (δ - 1)) :
    ‖∫ ζ : ℝ, (omegaFun L M₃ k ζ : ℂ) * (𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ζ) *
        starRingEnd ℂ (𝓕 (fun u : ℝ => (f u : ℂ)) (m₂' * ζ)))‖ ≤
      π / M₃ * (CZ * (2 * L)) * ((1 / T) * (∫ u, f u * ∑ j ∈ Finset.Icc (-(J : ℤ)) J,
        scaleSmoothing f T δ ((m₂ * u + j) / m₂')) + ((1 + T ^ η) ^ k)⁻¹ * (∫ u, f u) ^ 2) := by
  have hT : 0 < T := by linarith [h.one_le]
  have hCZ0 : 0 ≤ CZ * (2 * L) := le_trans (by positivity) (hCZ 0)
  have hq0 : 0 ≤ ((1 + T ^ η) ^ k)⁻¹ := by
    have := Real.rpow_pos_of_pos hT η
    positivity
  have hm2r : (0 : ℝ) < m₂' := by
    rw [Finset.mem_Ioc] at hm₂'
    exact_mod_cast (by omega : 0 < m₂')
  set K := π / M₃ * (CZ * (2 * L)) with hK
  have hK0 : 0 ≤ K := by positivity
  set ρ := T ^ (δ - 1) with hρ
  set y : ℤ → ℝ → ℝ := fun j u => ((m₂ : ℝ) * u + j) / m₂' with hy
  set Ωh : ℝ → ℂ := fun x => ∫ ζ : ℝ, (omegaFun L M₃ k ζ : ℂ) * (𝐞 (-(ζ * x)) : ℂ) with hΩh
  have hΩb : ∀ x, ‖Ωh x‖ ≤ π / M₃ * ‖zFun L x‖ := norm_fourier_omegaFun_le hM hk
  have hfs : Continuous (scaleSmoothing f T δ) := h.continuous_scaleSmoothing δ
  -- the bound for the inner integral, for `u` in the support
  have hinner : ∀ u ∈ Set.Icc c⁻¹ c,
      ‖∫ u' : ℝ, (f u' : ℂ) * Ωh (m₂ * u - m₂' * u')‖ ≤
        K * ((1 / T) * (∑ j ∈ Finset.Icc (-(J : ℤ)) J, scaleSmoothing f T δ (y j u)) +
          ((1 + T ^ η) ^ k)⁻¹ * ∫ u, f u) := by
    intro u hu
    set G : ℝ → ℝ := fun u' => K * ((∑ j ∈ Finset.Icc (-(J : ℤ)) J,
      (Set.Icc (y j u - ρ) (y j u + ρ)).indicator f u') + ((1 + T ^ η) ^ k)⁻¹ * f u') with hG
    have hGi : Integrable G := by
      refine ((integrable_finsetSum _ fun j _ => ?_).add (h.integrable.const_mul _)).const_mul K
      exact h.integrable.indicator measurableSet_Icc
    have hpt : ∀ u', ‖(f u' : ℂ) * Ωh (m₂ * u - m₂' * u')‖ ≤ G u' := by
      intro u'
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.nonneg u')]
      calc f u' * ‖Ωh (m₂ * u - m₂' * u')‖
          ≤ f u' * (π / M₃ * ‖zFun L (m₂ * u - m₂' * u')‖) :=
            mul_le_mul_of_nonneg_left (hΩb _) (h.nonneg u')
        _ = π / M₃ * (f u' * ‖zFun L (m₂ * u - m₂' * u')‖) := by ring
        _ ≤ π / M₃ * (CZ * (2 * L) * ((∑ j ∈ Finset.Icc (-(J : ℤ)) J,
              (Set.Icc (y j u - ρ) (y j u + ρ)).indicator f u') +
                ((1 + T ^ η) ^ k)⁻¹ * f u')) :=
            mul_le_mul_of_nonneg_left (h.pointwise_near_far hc hL hCZ hM₂ hm₂ hm₂' hJ hr hu u')
              (by positivity)
        _ = G u' := by rw [hG]; ring
    have hGint : ∫ u', G u' = K * ((∑ j ∈ Finset.Icc (-(J : ℤ)) J,
        (∫ u' in Set.Icc (y j u - ρ) (y j u + ρ), f u')) + ((1 + T ^ η) ^ k)⁻¹ * ∫ u, f u) := by
      rw [hG, integral_const_mul, integral_add (integrable_finsetSum _ fun j _ =>
        h.integrable.indicator measurableSet_Icc) (h.integrable.const_mul _),
        integral_finsetSum _ fun j _ => h.integrable.indicator measurableSet_Icc,
        integral_const_mul]
      congr 2
      exact Finset.sum_congr rfl fun j _ => integral_indicator measurableSet_Icc
    calc ‖∫ u' : ℝ, (f u' : ℂ) * Ωh (m₂ * u - m₂' * u')‖
        ≤ ∫ u', ‖(f u' : ℂ) * Ωh (m₂ * u - m₂' * u')‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u', G u' := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          hGi (Eventually.of_forall hpt)
      _ = K * ((∑ j ∈ Finset.Icc (-(J : ℤ)) J,
            (∫ u' in Set.Icc (y j u - ρ) (y j u + ρ), f u')) + ((1 + T ^ η) ^ k)⁻¹ * ∫ u, f u) :=
          hGint
      _ ≤ K * ((1 / T) * (∑ j ∈ Finset.Icc (-(J : ℤ)) J, scaleSmoothing f T δ (y j u)) +
            ((1 + T ^ η) ^ k)⁻¹ * ∫ u, f u) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hK0
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have := h.le_scaleSmoothing δ (y j u)
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hT]
          linarith
  -- the outer integral
  set B : ℝ → ℝ := fun u => K * ((1 / T) * (f u * ∑ j ∈ Finset.Icc (-(J : ℤ)) J,
    scaleSmoothing f T δ (y j u)) + ((1 + T ^ η) ^ k)⁻¹ * (∫ u, f u) * f u) with hB
  have hsumc : Continuous fun u => ∑ j ∈ Finset.Icc (-(J : ℤ)) J, scaleSmoothing f T δ (y j u) :=
    continuous_finsetSum _ fun j _ => hfs.comp (by simp only [hy]; fun_prop)
  have hfsum : Integrable fun u => f u * ∑ j ∈ Finset.Icc (-(J : ℤ)) J,
      scaleSmoothing f T δ (y j u) :=
    (h.cont.mul hsumc).integrable_of_hasCompactSupport (h.hasCompactSupport.mul_right)
  have hBi : Integrable B :=
    ((hfsum.const_mul _).add (h.integrable.const_mul _)).const_mul K
  rw [h.integral_omega_fourier_eq hM hk]
  calc ‖∫ u : ℝ, (f u : ℂ) * ∫ u' : ℝ, (f u' : ℂ) * Ωh (m₂ * u - m₂' * u')‖
      ≤ ∫ u, ‖(f u : ℂ) * ∫ u' : ℝ, (f u' : ℂ) * Ωh (m₂ * u - m₂' * u')‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u, B u := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hBi
          (Eventually.of_forall fun u => ?_)
        beta_reduce
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.nonneg u)]
        by_cases hfu : f u = 0
        · simp only [hfu, zero_mul, hB, mul_zero, add_zero]
          rfl
        · calc f u * ‖∫ u' : ℝ, (f u' : ℂ) * Ωh (m₂ * u - m₂' * u')‖
              ≤ f u * (K * ((1 / T) * (∑ j ∈ Finset.Icc (-(J : ℤ)) J,
                  scaleSmoothing f T δ (y j u)) + ((1 + T ^ η) ^ k)⁻¹ * ∫ u, f u)) :=
                mul_le_mul_of_nonneg_left (hinner u (h.supp u hfu)) (h.nonneg u)
            _ = B u := by rw [hB]; ring
    _ = K * ((1 / T) * (∫ u, f u * ∑ j ∈ Finset.Icc (-(J : ℤ)) J,
          scaleSmoothing f T δ (y j u)) + ((1 + T ^ η) ^ k)⁻¹ * (∫ u, f u) ^ 2) := by
        rw [hB, integral_const_mul, integral_add (hfsum.const_mul _) (h.integrable.const_mul _),
          integral_const_mul, integral_const_mul]
        simp only [hy]
        ring

end AffineHyp

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
