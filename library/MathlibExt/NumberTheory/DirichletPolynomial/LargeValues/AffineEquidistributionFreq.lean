/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistributionPointwise

/-!
# Integrals in the frequency variable

For the proof of Lemma 9.2 of [Guth and Maynard, *New large value estimates for Dirichlet
polynomials*][guth2024largevalues] this file integrates the pointwise bounds for $|\hat g(\xi)|^2$:
with $\Phi_{m_1}(\xi) = \sum_{M_2 < m_2 \le 2M_2} \frac{m_2}{|m_1|} \hat f(\frac{m_2\xi}{m_1})$ and
$\Phi(\zeta) = \sum_{M_2 < m_2 \le 2M_2} m_2 \hat f(m_2\zeta)$,

* $|\Phi_{m_1}|^2$ is integrable and $\int w(\xi/m_1) |\Phi_{m_1}(\xi)|^2\, d\xi
  = \frac{1}{|m_1|} \int w |\Phi|^2$ for bounded continuous $w$;
* the tails $\int_{|\xi| > Y} |\Phi_{m_1}|^2$ are bounded through the decay of $\hat f$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Filter Topology
open scoped ContDiff FourierTransform Real

/-- **The frequency sums $\Phi_{m_1}$.** For a function $f$, natural $M_2$, an integer $m_1$ and
real $\xi$,
$$\Phi_{m_1}(\xi) = \sum_{M_2 < m_2 \le 2M_2} \frac{m_2}{|m_1|}\,
\hat f\Bigl(\frac{m_2 \xi}{m_1}\Bigr),$$
where $\hat f$ is the Fourier transform of $f$. -/
@[expose] public def phiSum (f : ℝ → ℝ) (M₂ : ℕ) (m₁ : ℤ) (ξ : ℝ) : ℂ :=
  ∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), (((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) *
    𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ξ / m₁)

/-- **The frequency sum $\Phi$.** For a function $f$, natural $M_2$ and real $\zeta$, $\Phi(\zeta) =
\sum_{M_2 < m_2 \le 2M_2} m_2\, \hat f(m_2 \zeta)$, where $\hat f$ is the Fourier transform of $f$.
-/
@[expose] public def phiFull (f : ℝ → ℝ) (M₂ : ℕ) (ζ : ℝ) : ℂ :=
  ∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), (m₂ : ℂ) * 𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ζ)

/-- **$\Phi_{m_1}$ is a rescaling of $\Phi$.** For a function $f$, natural $M_2$, an integer $m_1$
and real $\xi$, $\Phi_{m_1}(\xi) = \frac{1}{|m_1|} \Phi(\xi/m_1)$ (both sides vanish when
$m_1 = 0$). -/
public theorem phiSum_eq (f : ℝ → ℝ) (M₂ : ℕ) (m₁ : ℤ) (ξ : ℝ) :
    phiSum f M₂ m₁ ξ = ((1 / |(m₁ : ℝ)| : ℝ) : ℂ) * phiFull f M₂ (ξ / m₁) := by
  unfold phiSum phiFull
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [mul_div_assoc]
  push_cast
  ring

/-- **Change of variables for the frequency sums.** For an integer $m_1 \ne 0$ and a function
$w$, $\int w(\xi/m_1) |\Phi_{m_1}(\xi)|^2\, d\xi = \frac{1}{|m_1|} \int w |\Phi|^2$. -/
public theorem integral_weight_normSq_phiSum {f : ℝ → ℝ} (w : ℝ → ℝ) (M₂ : ℕ) {m₁ : ℤ}
    (hm₁ : m₁ ≠ 0) :
    ∫ ξ, w (ξ / m₁) * ‖phiSum f M₂ m₁ ξ‖ ^ 2 =
      1 / |(m₁ : ℝ)| * ∫ ζ, w ζ * ‖phiFull f M₂ ζ‖ ^ 2 := by
  have h1 : 0 < |(m₁ : ℝ)| := abs_pos.mpr (by exact_mod_cast hm₁)
  have e : (fun ξ => w (ξ / m₁) * ‖phiSum f M₂ m₁ ξ‖ ^ 2) =
      fun ξ => (fun ζ => (1 / |(m₁ : ℝ)|) ^ 2 * (w ζ * ‖phiFull f M₂ ζ‖ ^ 2)) (ξ / m₁) := by
    funext ξ
    rw [phiSum_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  rw [e, Measure.integral_comp_div (fun ζ => (1 / |(m₁ : ℝ)|) ^ 2 *
    (w ζ * ‖phiFull f M₂ ζ‖ ^ 2)) (m₁ : ℝ), integral_const_mul, smul_eq_mul]
  field_simp

namespace AffineHyp

variable {c θ T S : ℝ} {A : ℕ → ℝ} {f : ℝ → ℝ}

private theorem continuous_F (h : AffineHyp c θ A T S f) :
    Continuous (𝓕 (fun u : ℝ => (f u : ℂ))) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop)
    h.integrable_ofReal

/-- **Continuity of $\Phi$.** Under the hypotheses on $f$, for natural $M_2$ the frequency sum
$\Phi$ is continuous. -/
public theorem continuous_phiFull (h : AffineHyp c θ A T S f) (M₂ : ℕ) :
    Continuous (phiFull f M₂) := by
  unfold phiFull
  exact continuous_finsetSum _ fun m₂ _ =>
    continuous_const.mul (h.continuous_F.comp (by fun_prop))

/-- **Continuity of $\Phi_{m_1}$.** Under the hypotheses on $f$, for natural $M_2$ and every integer
$m_1$ the frequency sum $\Phi_{m_1}$ is continuous. -/
public theorem continuous_phiSum (h : AffineHyp c θ A T S f) (M₂ : ℕ) (m₁ : ℤ) :
    Continuous (phiSum f M₂ m₁) := by
  unfold phiSum
  exact continuous_finsetSum _ fun m₂ _ =>
    continuous_const.mul (h.continuous_F.comp (by fun_prop))

/-- **Boundedness of $\Phi_{m_1}$.** For $M_1 < |m_1|$,
$|\Phi_{m_1}(\xi)| \le M_2 \cdot \frac{2M_2}{M_1 + 1} \int f$. -/
public theorem norm_phiSum_le (h : AffineHyp c θ A T S f) {M₁ M₂ : ℕ} {m₁ : ℤ}
    (hm₁ : (M₁ : ℝ) + 1 ≤ |(m₁ : ℝ)|) (ξ : ℝ) :
    ‖phiSum f M₂ m₁ ξ‖ ≤ M₂ * (2 * M₂ / (M₁ + 1) * ∫ u, f u) := by
  unfold phiSum
  have hc2 : ((Finset.Ioc M₂ (2 * M₂)).card : ℝ) = M₂ := by
    rw [Nat.card_Ioc]
    push_cast [show 2 * M₂ - M₂ = M₂ by omega]
    rfl
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (2 * M₂ / (M₁ + 1) * ∫ u, f u) fun m₂ hm₂ => ?_).trans
    (by rw [nsmul_eq_mul, hc2])
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [Finset.mem_Ioc] at hm₂
  have h1 : (m₂ : ℝ) ≤ 2 * M₂ := by exact_mod_cast hm₂.2
  refine mul_le_mul ?_ (h.norm_fourier_le _) (norm_nonneg _) (by positivity)
  gcongr

/-- **Integrability of $|\Phi_{m_1}|^2$.** Under the hypotheses on $f$, for natural $M_2$ and an
integer $m_1 \ne 0$, the function $|\Phi_{m_1}|^2$ is integrable on $\mathbb{R}$. -/
public theorem integrable_normSq_phiSum (h : AffineHyp c θ A T S f) (M₂ : ℕ) {m₁ : ℤ}
    (hm₁ : m₁ ≠ 0) : Integrable fun ξ => ‖phiSum f M₂ m₁ ξ‖ ^ 2 := by
  have h1 : (m₁ : ℝ) ≠ 0 := by exact_mod_cast hm₁
  set B := ∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), (m₂ : ℝ) / |(m₁ : ℝ)| * ∫ u, f u with hB
  have hbd : ∀ ξ, ‖phiSum f M₂ m₁ ξ‖ ≤ B := by
    intro ξ
    unfold phiSum
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m₂ _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (h.norm_fourier_le _) (by positivity)
  have hv : Integrable fun ξ => ∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), (m₂ : ℝ) / |(m₁ : ℝ)| *
      ‖𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ξ / m₁)‖ := by
    refine integrable_finsetSum _ fun m₂ hm₂ => ?_
    rw [Finset.mem_Ioc] at hm₂
    have h2 : (m₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : m₂ ≠ 0)
    have := (h.integrable_fourier.norm.comp_mul_left' (div_ne_zero h2 h1)).const_mul
      ((m₂ : ℝ) / |(m₁ : ℝ)|)
    refine this.congr (Eventually.of_forall fun ξ => ?_)
    change (m₂ : ℝ) / |(m₁ : ℝ)| * ‖𝓕 (fun u : ℝ => (f u : ℂ)) ((m₂ : ℝ) / m₁ * ξ)‖ = _
    rw [show (m₂ : ℝ) / m₁ * ξ = m₂ * ξ / m₁ by ring]
  refine (hv.const_mul B).mono' ((h.continuous_phiSum M₂ m₁).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity), sq]
  have hn : ‖phiSum f M₂ m₁ ξ‖ ≤ ∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), (m₂ : ℝ) / |(m₁ : ℝ)| *
      ‖𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ξ / m₁)‖ := by
    unfold phiSum
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m₂ _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (hbd ξ) hn (norm_nonneg _) ((norm_nonneg _).trans (hbd ξ))

/-- **Tail integrals of the frequency sums.** Under the hypotheses on $f$, for natural
$M_2 \ge 1$, an integer $m_1 \ne 0$, natural $j$ and $Y > 0$, with
$D = |A_{j+1}| T^{\theta} T^{j+1} S$,
$\int_{|\xi| > Y} |\Phi_{m_1}(\xi)|^2\, d\xi \le 2M_2^2 D^2
\bigl(\frac{|m_1|}{M_2 Y}\bigr)^{2j} \frac{\pi}{Y}$. -/
public theorem integral_tail_phiSum_le (h : AffineHyp c θ A T S f) {M₂ : ℕ} (hM₂ : 1 ≤ M₂)
    {m₁ : ℤ} (hm₁ : m₁ ≠ 0) (j : ℕ) {Y : ℝ} (hY : 0 < Y) :
    ∫ ξ, {ξ : ℝ | Y < |ξ|}.indicator (fun ξ => ‖phiSum f M₂ m₁ ξ‖ ^ 2) ξ ≤
      2 * (M₂ : ℝ) ^ 2 * (|A (j + 1)| * T ^ θ * T ^ (j + 1) * S) ^ 2 *
        (|(m₁ : ℝ)| / (M₂ * Y)) ^ (2 * j) * (π / Y) := by
  set E := 2 * (M₂ : ℝ) ^ 2 * (|A (j + 1)| * T ^ θ * T ^ (j + 1) * S) ^ 2 *
    (|(m₁ : ℝ)| / (M₂ * Y)) ^ (2 * j) with hE
  have hE0 : 0 ≤ E := by
    rw [hE]
    have : 0 ≤ |(m₁ : ℝ)| / (M₂ * Y) := by positivity
    positivity
  have hmeas : MeasurableSet {ξ : ℝ | Y < |ξ|} :=
    measurableSet_lt measurable_const measurable_norm
  have hpt : ∀ ξ, {ξ : ℝ | Y < |ξ|}.indicator (fun ξ => ‖phiSum f M₂ m₁ ξ‖ ^ 2) ξ ≤
      E * (1 / (Y ^ 2 + ξ ^ 2)) := by
    intro ξ
    by_cases hξ : Y < |ξ|
    · rw [Set.indicator_of_mem (show ξ ∈ {ξ : ℝ | Y < |ξ|} from hξ), mul_one_div,
        le_div_iff₀ (by positivity)]
      exact h.normSq_phi_tail_le hM₂ hm₁ j hY hξ.le
    · rw [Set.indicator_of_notMem (show ξ ∉ {ξ : ℝ | Y < |ξ|} from hξ)]
      positivity
  calc ∫ ξ, {ξ : ℝ | Y < |ξ|}.indicator (fun ξ => ‖phiSum f M₂ m₁ ξ‖ ^ 2) ξ
      ≤ ∫ ξ, E * (1 / (Y ^ 2 + ξ ^ 2)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun ξ =>
          Set.indicator_nonneg (fun _ _ => by positivity) _)
          ((integrable_one_div_sq_add_sq hY).const_mul E) (Eventually.of_forall hpt)
    _ = E * (π / Y) := by rw [integral_const_mul, integral_one_div_sq_add_sq hY]

end AffineHyp

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
