/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistributionDual

/-!
# The frequency integral near the integers is controlled by the smoothing

Let $\Phi(\zeta) = \sum_{M_2 < m_2 \le 2M_2} m_2 \hat f(m_2\zeta)$. Combining the dual
identity, the Poisson bound for $Z$, the union bound and Cauchy–Schwarz, this file proves the
bound for the part of $\int |\hat g|^2$ near the non-zero frequencies in the proof of Lemma 9.2
of [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]:
$$\int \Omega(\zeta) |\Phi(\zeta)|^2\, d\zeta \le \frac{\pi}{M_3} C_Z 2L \cdot 4M_2^2
\Bigl(\frac1T \Bigl(\int f^2\Bigr)^{1/2} K^{1/2} + M_2^2 (1 + T^{\eta})^{-k}
\Bigl(\int f\Bigr)^2\Bigr),$$
where $K$ bounds the integrals of squared sums of affine images of the smoothing $\tilde f$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Filter Topology
open scoped ContDiff FourierTransform Real

-- Cauchy–Schwarz for integrals.
private theorem sq_integral_mul_le' {f g : ℝ → ℝ} (h1 : Integrable fun x => f x ^ 2)
    (h2 : Integrable fun x => f x * g x) (h3 : Integrable fun x => g x ^ 2) :
    (∫ x, f x * g x) ^ 2 ≤ (∫ x, f x ^ 2) * ∫ x, g x ^ 2 := by
  have key : ∀ t : ℝ, 0 ≤ (∫ x, g x ^ 2) * (t * t) + (-2 * ∫ x, f x * g x) * t +
      ∫ x, f x ^ 2 := by
    intro t
    have e : (∫ x, g x ^ 2) * (t * t) + (-2 * ∫ x, f x * g x) * t + ∫ x, f x ^ 2 =
        ∫ x, (f x - t * g x) ^ 2 := by
      have : (fun x => (f x - t * g x) ^ 2) =
          fun x => (f x ^ 2 + (-2 * t) * (f x * g x)) + (t * t) * g x ^ 2 := by
        funext x
        ring
      rw [this, integral_add (f := fun x => f x ^ 2 + (-2 * t) * (f x * g x))
        (g := fun x => (t * t) * g x ^ 2) (h1.add (h2.const_mul _)) (h3.const_mul _),
        integral_add (f := fun x => f x ^ 2) (g := fun x => (-2 * t) * (f x * g x)) h1
          (h2.const_mul _), integral_const_mul, integral_const_mul]
      ring
    rw [e]
    exact integral_nonneg fun x => sq_nonneg _
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

namespace AffineHyp

variable {c θ T S : ℝ} {A : ℕ → ℝ} {f : ℝ → ℝ}

/-- **Expansion of the square.** With $\Phi(\zeta) = \sum_{M_2 < m_2 \le 2M_2} m_2
\hat f(m_2 \zeta)$, $\int \Omega |\Phi|^2 \le \sum_{m_2, m_2'} m_2 m_2'
\bigl|\int \Omega(\zeta) \hat f(m_2\zeta) \overline{\hat f(m_2'\zeta)}\, d\zeta\bigr|$. -/
public theorem integral_omega_normSq_le (h : AffineHyp c θ A T S f) {L M₃ : ℝ} {k : ℕ}
    (hM : 0 < M₃) (hk : 2 ≤ k) (M₂ : ℕ) :
    ∫ ζ, omegaFun L M₃ k ζ *
        ‖∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), (m₂ : ℂ) * 𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ζ)‖ ^ 2 ≤
      ∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), ∑ m₂' ∈ Finset.Ioc M₂ (2 * M₂), (m₂ : ℝ) * m₂' *
        ‖∫ ζ : ℝ, (omegaFun L M₃ k ζ : ℂ) * (𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ζ) *
          starRingEnd ℂ (𝓕 (fun u : ℝ => (f u : ℂ)) (m₂' * ζ)))‖ := by
  obtain ⟨hΩc, hΩi⟩ := integrable_omegaFun (L := L) (k := k) hM hk
  set F := 𝓕 (fun u : ℝ => (f u : ℂ)) with hF
  have hFc : Continuous F :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop)
      h.integrable_ofReal
  have hFb : ∀ y, ‖F y‖ ≤ ∫ u, f u := h.norm_fourier_le
  set I₂ := Finset.Ioc M₂ (2 * M₂)
  have hint : ∀ m₂ m₂' : ℕ, Integrable fun ζ : ℝ => (omegaFun L M₃ k ζ : ℂ) *
      (F (m₂ * ζ) * starRingEnd ℂ (F (m₂' * ζ))) := by
    intro m₂ m₂'
    refine hΩi.ofReal.mul_bdd (c := (∫ u, f u) * (∫ u, f u)) ?_
      (Eventually.of_forall fun ζ => ?_)
    · exact ((hFc.comp (by fun_prop)).mul (continuous_star.comp
        (hFc.comp (by fun_prop)))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hFb _) (hFb _) (norm_nonneg _) h.integral_nonneg
  have hpt : ∀ ζ, omegaFun L M₃ k ζ * ‖∑ m₂ ∈ I₂, (m₂ : ℂ) * F (m₂ * ζ)‖ ^ 2 =
      (∑ m₂ ∈ I₂, ∑ m₂' ∈ I₂, (m₂ : ℂ) * m₂' * ((omegaFun L M₃ k ζ : ℂ) *
        (F (m₂ * ζ) * starRingEnd ℂ (F (m₂' * ζ))))).re := by
    intro ζ
    have e1 : (‖∑ m₂ ∈ I₂, (m₂ : ℂ) * F (m₂ * ζ)‖ ^ 2 : ℝ) =
        ((∑ m₂ ∈ I₂, (m₂ : ℂ) * F (m₂ * ζ)) *
          starRingEnd ℂ (∑ m₂ ∈ I₂, (m₂ : ℂ) * F (m₂ * ζ))).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [e1, ← Complex.re_ofReal_mul, map_sum, Finset.sum_mul_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂' _ => ?_
    simp only [map_mul, Complex.conj_natCast]
    ring
  calc ∫ ζ, omegaFun L M₃ k ζ * ‖∑ m₂ ∈ I₂, (m₂ : ℂ) * F (m₂ * ζ)‖ ^ 2
      = ∫ ζ, (∑ m₂ ∈ I₂, ∑ m₂' ∈ I₂, (m₂ : ℂ) * m₂' * ((omegaFun L M₃ k ζ : ℂ) *
          (F (m₂ * ζ) * starRingEnd ℂ (F (m₂' * ζ))))).re :=
        integral_congr_ae (Eventually.of_forall hpt)
    _ = (∫ ζ, ∑ m₂ ∈ I₂, ∑ m₂' ∈ I₂, (m₂ : ℂ) * m₂' * ((omegaFun L M₃ k ζ : ℂ) *
          (F (m₂ * ζ) * starRingEnd ℂ (F (m₂' * ζ))))).re :=
        integral_re (integrable_finsetSum _ fun m₂ _ => integrable_finsetSum _ fun m₂' _ =>
          (hint m₂ m₂').const_mul _)
    _ ≤ ‖∫ ζ, ∑ m₂ ∈ I₂, ∑ m₂' ∈ I₂, (m₂ : ℂ) * m₂' * ((omegaFun L M₃ k ζ : ℂ) *
          (F (m₂ * ζ) * starRingEnd ℂ (F (m₂' * ζ))))‖ := Complex.re_le_norm _
    _ = ‖∑ m₂ ∈ I₂, ∑ m₂' ∈ I₂, (m₂ : ℂ) * m₂' * ∫ ζ, (omegaFun L M₃ k ζ : ℂ) *
          (F (m₂ * ζ) * starRingEnd ℂ (F (m₂' * ζ)))‖ := by
        rw [integral_finsetSum _ fun m₂ _ => integrable_finsetSum _ fun m₂' _ =>
          (hint m₂ m₂').const_mul _]
        congr 1
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [integral_finsetSum _ fun m₂' _ => (hint m₂ m₂').const_mul _]
        refine Finset.sum_congr rfl fun m₂' _ => ?_
        rw [integral_const_mul]
    _ ≤ ∑ m₂ ∈ I₂, ∑ m₂' ∈ I₂, (m₂ : ℝ) * m₂' * ‖∫ ζ, (omegaFun L M₃ k ζ : ℂ) *
          (F (m₂ * ζ) * starRingEnd ℂ (F (m₂' * ζ)))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m₂ _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m₂' _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]

end AffineHyp


namespace AffineHyp

variable {c θ T S : ℝ} {A : ℕ → ℝ} {f : ℝ → ℝ}

-- The sum over `(m₂, m₂', j)` is part of a sum of affine images.
private theorem sum_le_affineSum {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (M₂ J : ℕ) (u : ℝ) :
    ∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), ∑ m₂' ∈ Finset.Ioc M₂ (2 * M₂),
      ∑ j ∈ Finset.Icc (-(J : ℤ)) J, g ((m₂ * u + j) / m₂') ≤ affineSum g M₂ M₂ J u := by
  unfold affineSum
  have e : ∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), ∑ m₂' ∈ Finset.Ioc M₂ (2 * M₂),
      ∑ j ∈ Finset.Icc (-(J : ℤ)) J, g ((m₂ * u + j) / m₂') =
      ∑ m ∈ (Finset.Ioc M₂ (2 * M₂)).map (Nat.castEmbedding : ℕ ↪ ℤ),
        ∑ m₂' ∈ Finset.Ioc M₂ (2 * M₂),
        ∑ j ∈ Finset.Icc (-(J : ℤ)) J, g (((m : ℝ) * u + j) / m₂') := by
    rw [Finset.sum_map]
    simp
  rw [e]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_)
    fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg _
  simp only [Finset.mem_map, Finset.mem_Ioc, Nat.castEmbedding_apply] at hm
  obtain ⟨n, ⟨h1, h2⟩, rfl⟩ := hm
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rw [Nat.abs_cast]
  exact_mod_cast h1

/-- **The frequency integral near the integers.** Under the hypotheses on $f$, with $c \ge 1$,
$M_3 > 0$, $k \ge 2$, $L \ge 1/2$, $C_Z$ the Poisson constant of $Z$, natural
$1 \le M_2 \le M$, $T^{\eta}/(2L) \le M_2 T^{\delta - 1}$ and $K$ bounding the integrals of
squared sums of affine images of the smoothing $\tilde f$ for $M_1, M_2 \le M$ and
$M_3 \le 8cM$,
$$\int \Omega |\Phi|^2 \le \frac{\pi}{M_3} C_Z 2L \cdot 4M_2^2 \Bigl(\frac1T
\Bigl(\int f^2\Bigr)^{1/2} K^{1/2} + M_2^2 (1 + T^{\eta})^{-k} \Bigl(\int f\Bigr)^2\Bigr).$$ -/
public theorem integral_omega_normSq_le_K (h : AffineHyp c θ A T S f) (hc : 1 ≤ c)
    {L M₃ η δ CZ K : ℝ} {k : ℕ} (hM : 0 < M₃) (hk : 2 ≤ k) (hL : 1 / 2 ≤ L)
    (hCZ : ∀ x : ℝ, (1 + 2 * L * |x - round x|) ^ k * ‖zFun L x‖ ≤ CZ * (2 * L))
    {M M₂ : ℕ} (hM₂ : 1 ≤ M₂) (hM₂M : M₂ ≤ M) (hr : T ^ η / (2 * L) ≤ M₂ * T ^ (δ - 1))
    (hK : ∀ M₁ M₂ M₃ : ℕ, M₁ ≤ M → M₂ ≤ M → (M₃ : ℝ) ≤ 8 * c * M →
      affineIntegral (fun u => scaleSmoothing f T δ u) M₁ M₂ M₃ ≤ K) :
    ∫ ζ, omegaFun L M₃ k ζ *
        ‖∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), (m₂ : ℂ) * 𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ζ)‖ ^ 2 ≤
      π / M₃ * (CZ * (2 * L)) * (4 * (M₂ : ℝ) ^ 2) *
        ((1 / T) * (Real.sqrt (∫ u, f u ^ 2) * Real.sqrt K) +
          (M₂ : ℝ) ^ 2 * (((1 + T ^ η) ^ k)⁻¹ * (∫ u, f u) ^ 2)) := by
  have hT : 0 < T := by linarith [h.one_le]
  have hc0 : 0 < c := by linarith
  have hCZ0 : 0 ≤ CZ * (2 * L) := le_trans (by positivity) (hCZ 0)
  have hq0 : 0 ≤ ((1 + T ^ η) ^ k)⁻¹ := by
    have := Real.rpow_pos_of_pos hT η
    positivity
  set J := ⌊8 * c * M⌋₊ with hJdef
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM₂.trans hM₂M
  have hJ : 5 * c * M₂ ≤ J := by
    have h1 : 8 * c * M - 1 < J := by
      have := Nat.lt_floor_add_one (8 * c * M)
      rw [hJdef]
      linarith
    have : (M₂ : ℝ) ≤ M := by exact_mod_cast hM₂M
    nlinarith
  have hJ8 : (J : ℝ) ≤ 8 * c * M := Nat.floor_le (by positivity)
  set Kc := π / M₃ * (CZ * (2 * L)) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set g := scaleSmoothing f T δ with hgdef
  have hg0 : ∀ x, 0 ≤ g x := h.scaleSmoothing_nonneg δ
  have hgc : Continuous g := h.continuous_scaleSmoothing δ
  set Aj : ℕ → ℕ → ℝ := fun m₂ m₂' => ∫ u, f u * ∑ j ∈ Finset.Icc (-(J : ℤ)) J,
    g ((m₂ * u + j) / m₂') with hAj
  have hAj0 : ∀ m₂ m₂', 0 ≤ Aj m₂ m₂' := fun m₂ m₂' =>
    MeasureTheory.integral_nonneg fun u => mul_nonneg (h.nonneg u)
      (Finset.sum_nonneg fun _ _ => hg0 _)
  have hAjint : ∀ m₂ m₂' : ℕ, Integrable fun u => f u * ∑ j ∈ Finset.Icc (-(J : ℤ)) J,
      g ((m₂ * u + j) / m₂') := fun m₂ m₂' =>
    (h.cont.mul (continuous_finsetSum _ fun j _ =>
      hgc.comp (by fun_prop))).integrable_of_hasCompactSupport h.hasCompactSupport.mul_right
  set I₂ := Finset.Ioc M₂ (2 * M₂) with hI₂
  have hc2 : (I₂.card : ℝ) = M₂ := by
    rw [hI₂, Nat.card_Ioc]
    push_cast [show 2 * M₂ - M₂ = M₂ by omega]
    rfl
  -- the bound for each pair `(m₂, m₂')`
  have hpair : ∀ m₂ ∈ I₂, ∀ m₂' ∈ I₂, (m₂ : ℝ) * m₂' *
      ‖∫ ζ : ℝ, (omegaFun L M₃ k ζ : ℂ) * (𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ζ) *
        starRingEnd ℂ (𝓕 (fun u : ℝ => (f u : ℂ)) (m₂' * ζ)))‖ ≤
      4 * (M₂ : ℝ) ^ 2 * (Kc * ((1 / T) * Aj m₂ m₂' + ((1 + T ^ η) ^ k)⁻¹ * (∫ u, f u) ^ 2)) := by
    intro m₂ hm₂ m₂' hm₂'
    have hb := h.norm_integral_omega_fourier_le hc hM hk hL hCZ hM₂ hm₂ hm₂' hJ hr
    have hmm : (m₂ : ℝ) * m₂' ≤ 4 * (M₂ : ℝ) ^ 2 := by
      rw [hI₂, Finset.mem_Ioc] at hm₂ hm₂'
      have h1 : (m₂ : ℝ) ≤ 2 * M₂ := by exact_mod_cast hm₂.2
      have h2 : (m₂' : ℝ) ≤ 2 * M₂ := by exact_mod_cast hm₂'.2
      nlinarith [Nat.cast_nonneg (α := ℝ) m₂, Nat.cast_nonneg (α := ℝ) m₂']
    have hbr : 0 ≤ Kc * ((1 / T) * Aj m₂ m₂' + ((1 + T ^ η) ^ k)⁻¹ * (∫ u, f u) ^ 2) := by
      have := hAj0 m₂ m₂'
      positivity
    calc (m₂ : ℝ) * m₂' * ‖_‖ ≤ (m₂ : ℝ) * m₂' *
          (Kc * ((1 / T) * Aj m₂ m₂' + ((1 + T ^ η) ^ k)⁻¹ * (∫ u, f u) ^ 2)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hmm hbr
  -- the sum of the `Aj` is an integral against a sum of affine images
  set Sg := affineSum g M₂ M₂ J with hSg
  have hR : ∀ x, c + 2 * T ^ (δ - 1) < |x| → g x = 0 := by
    intro x hx
    by_contra hne
    have hm := h.scaleSmoothing_supp δ x hne
    have : |x| ≤ c + 2 * T ^ (δ - 1) := by
      rw [abs_le]
      have : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
      constructor <;> linarith [hm.1, hm.2]
    linarith
  have hR0 : 0 ≤ c + 2 * T ^ (δ - 1) := by
    have := Real.rpow_pos_of_pos hT (δ - 1)
    linarith
  have hSgc : Continuous Sg := continuous_affineSum hgc M₂ M₂ J
  have hSg2 : Integrable fun u => Sg u ^ 2 := integrable_affineSum_sq hgc hR0 hR M₂ M₂ J
  have hfSg : Integrable fun u => f u * Sg u :=
    (h.cont.mul hSgc).integrable_of_hasCompactSupport h.hasCompactSupport.mul_right
  have hsumA : ∑ m₂ ∈ I₂, ∑ m₂' ∈ I₂, Aj m₂ m₂' ≤ Real.sqrt (∫ u, f u ^ 2) * Real.sqrt K := by
    have e1 : ∀ m₂ : ℕ, ∑ m₂' ∈ I₂, Aj m₂ m₂' = ∫ u, ∑ m₂' ∈ I₂, f u *
        ∑ j ∈ Finset.Icc (-(J : ℤ)) J, g ((m₂ * u + j) / m₂') := fun m₂ =>
      (integral_finsetSum _ fun m₂' _ => hAjint m₂ m₂').symm
    have e : ∑ m₂ ∈ I₂, ∑ m₂' ∈ I₂, Aj m₂ m₂' = ∫ u, f u * ∑ m₂ ∈ I₂, ∑ m₂' ∈ I₂,
        ∑ j ∈ Finset.Icc (-(J : ℤ)) J, g ((m₂ * u + j) / m₂') := by
      simp_rw [e1]
      rw [← integral_finsetSum _ fun m₂ _ => integrable_finsetSum _ fun m₂' _ => hAjint m₂ m₂']
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [Finset.mul_sum]
    have hle : ∫ u, f u * ∑ m₂ ∈ I₂, ∑ m₂' ∈ I₂,
        ∑ j ∈ Finset.Icc (-(J : ℤ)) J, g ((m₂ * u + j) / m₂') ≤ ∫ u, f u * Sg u := by
      refine integral_mono ?_ hfSg fun u => mul_le_mul_of_nonneg_left
        (sum_le_affineSum hg0 M₂ J u) (h.nonneg u)
      have := integrable_finsetSum I₂ fun m₂ _ => integrable_finsetSum I₂ fun m₂' _ =>
        hAjint m₂ m₂'
      refine this.congr (Eventually.of_forall fun u => ?_)
      simp only [Finset.mul_sum]
    have hCS := sq_integral_mul_le' h.integrable_sq hfSg hSg2
    have hSgK : ∫ u, Sg u ^ 2 ≤ K := by
      have := hK M₂ M₂ J hM₂M hM₂M hJ8
      rw [affineIntegral_eq] at this
      exact this
    have hf2 : 0 ≤ ∫ u, f u ^ 2 := MeasureTheory.integral_nonneg fun u => sq_nonneg _
    have hS2 : 0 ≤ ∫ u, Sg u ^ 2 := MeasureTheory.integral_nonneg fun u => sq_nonneg _
    calc ∑ m₂ ∈ I₂, ∑ m₂' ∈ I₂, Aj m₂ m₂' ≤ ∫ u, f u * Sg u := e ▸ hle
      _ ≤ |∫ u, f u * Sg u| := le_abs_self _
      _ ≤ Real.sqrt ((∫ u, f u ^ 2) * ∫ u, Sg u ^ 2) := Real.abs_le_sqrt hCS
      _ = Real.sqrt (∫ u, f u ^ 2) * Real.sqrt (∫ u, Sg u ^ 2) := Real.sqrt_mul hf2 _
      _ ≤ Real.sqrt (∫ u, f u ^ 2) * Real.sqrt K :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSgK) (Real.sqrt_nonneg _)
  set Q := ((1 + T ^ η) ^ k)⁻¹ * (∫ u, f u) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hsplit : ∀ m₂ m₂' : ℕ, 4 * (M₂ : ℝ) ^ 2 * (Kc * ((1 / T) * Aj m₂ m₂' + Q)) =
      4 * (M₂ : ℝ) ^ 2 * Kc * (1 / T) * Aj m₂ m₂' + 4 * (M₂ : ℝ) ^ 2 * Kc * Q := by
    intro m₂ m₂'
    ring
  calc ∫ ζ, omegaFun L M₃ k ζ *
        ‖∑ m₂ ∈ I₂, (m₂ : ℂ) * 𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ζ)‖ ^ 2
      ≤ ∑ m₂ ∈ I₂, ∑ m₂' ∈ I₂, (m₂ : ℝ) * m₂' *
          ‖∫ ζ : ℝ, (omegaFun L M₃ k ζ : ℂ) * (𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ζ) *
            starRingEnd ℂ (𝓕 (fun u : ℝ => (f u : ℂ)) (m₂' * ζ)))‖ :=
        h.integral_omega_normSq_le hM hk M₂
    _ ≤ ∑ m₂ ∈ I₂, ∑ m₂' ∈ I₂, 4 * (M₂ : ℝ) ^ 2 * (Kc * ((1 / T) * Aj m₂ m₂' + Q)) :=
        Finset.sum_le_sum fun m₂ hm₂ => Finset.sum_le_sum fun m₂' hm₂' => hpair m₂ hm₂ m₂' hm₂'
    _ = 4 * (M₂ : ℝ) ^ 2 * Kc * (1 / T) * (∑ m₂ ∈ I₂, ∑ m₂' ∈ I₂, Aj m₂ m₂') +
          (I₂.card : ℝ) * (I₂.card * (4 * (M₂ : ℝ) ^ 2 * Kc * Q)) := by
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ 4 * (M₂ : ℝ) ^ 2 * Kc * (1 / T) * (Real.sqrt (∫ u, f u ^ 2) * Real.sqrt K) +
          (M₂ : ℝ) * (M₂ * (4 * (M₂ : ℝ) ^ 2 * Kc * Q)) := by
        rw [hc2]
        have : 0 ≤ 4 * (M₂ : ℝ) ^ 2 * Kc * (1 / T) := by positivity
        linarith [mul_le_mul_of_nonneg_left hsumA this]
    _ = π / M₃ * (CZ * (2 * L)) * (4 * (M₂ : ℝ) ^ 2) *
          ((1 / T) * (Real.sqrt (∫ u, f u ^ 2) * Real.sqrt K) + (M₂ : ℝ) ^ 2 * Q) := by
        rw [hKc]
        ring

end AffineHyp

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
