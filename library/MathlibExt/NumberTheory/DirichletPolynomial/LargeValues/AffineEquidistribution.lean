/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistributionBound
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistributionLarge
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistributionInduction

/-!
# The iterative bound for sums of affine images

This file proves Lemma 9.2 of [Guth and Maynard, *New large value estimates for Dirichlet
polynomials*][guth2024largevalues], the iterative bound
$$\int \Bigl(\sum_{m_1, m_2, m_3} f\Bigl(\frac{m_1 u + m_3}{m_2}\Bigr)\Bigr)^2 du
\le C T^{\delta} \Bigl(M^6 \Bigl(\int f\Bigr)^2
+ \Bigl(M^4 \int f^2\Bigr)^{1/2} K^{1/2}\Bigr),$$
and with it Proposition 9.1. The loss $T^{\theta}$ in the Fourier decay hypothesis can be taken
to be $T^{1/2}$: it only enters negligible terms. The proof distinguishes three cases.

* $\delta \ge 3$: the trivial bound $\int \Sigma_f^2 \le 576 M^6 \int f^2$ with
  $\int f^2 \le S \int f$ and $S \ll T^{5/2} \int f$.
* $M \ge T^5$: the bound by Riemann sums.
* Otherwise the Fourier-analytic argument: with $t = T^{\delta/8}$, the frequency scales
  $L = T t^2/M_2$ and $\Xi = 2MTt^2$ and the threshold $t/M_3$ for the distance to the integers,
  the four pieces of the integrated pointwise bound are estimated.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Filter Topology
open scoped ContDiff FourierTransform Real

private theorem rpow_half_mul_self {T : ℝ} (hT : 0 < T) :
    T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
  rw [← Real.rpow_add hT]
  norm_num

namespace AffineHyp

variable {c T S : ℝ} {A : ℕ → ℝ} {f : ℝ → ℝ}

-- The trivial bound in the form used for `δ ≥ 3`.
private theorem trivial_case (h : AffineHyp c (1 / 2) A T S f) {M : ℕ} (hM : 1 ≤ M)
    {M₁ M₂ M₃ : ℕ} (h₁ : M₁ ≤ M) (h₂ : M₂ ≤ M) (h₃ : M₃ ≤ M) :
    affineIntegral f M₁ M₂ M₃ ≤ 1152 * (2 * π ^ 2 * (|A 1| + |A 3|) + 1) * T ^ 3 *
      ((M : ℝ) ^ 6 * (∫ u, f u) ^ 2) := by
  have hT : 0 < T := by linarith [h.one_le]
  have hJ := h.affineIntegral_le_trivial hM h₁ h₂ h₃
  have hsq := h.integral_sq_le
  have hS := h.sup_le_mul_integral (by norm_num)
  have hI := h.integral_nonneg
  have hTh : T ^ (1 / 2 : ℝ) ≤ T := by
    simpa using Real.rpow_le_rpow_of_exponent_le h.one_le (by norm_num : (1 / 2 : ℝ) ≤ 1)
  set K := 2 * π ^ 2 * (|A 1| + |A 3|) with hK
  have hK0 : 0 ≤ K := by positivity
  have hM6 : (0 : ℝ) ≤ (M : ℝ) ^ 6 := by positivity
  have hS' : S ≤ 2 * (K + 1) * T ^ 3 * ∫ u, f u := by
    refine hS.trans ?_
    have : T ^ (1 / 2 : ℝ) * T ^ 2 ≤ T ^ 3 := by
      calc T ^ (1 / 2 : ℝ) * T ^ 2 ≤ T * T ^ 2 :=
            mul_le_mul_of_nonneg_right hTh (by positivity)
        _ = T ^ 3 := by ring
    have h2 : 0 ≤ 2 * (K + 1) := by positivity
    calc 2 * (K + 1) * T ^ (1 / 2 : ℝ) * T ^ 2 * ∫ u, f u
        = 2 * (K + 1) * (T ^ (1 / 2 : ℝ) * T ^ 2) * ∫ u, f u := by ring
      _ ≤ 2 * (K + 1) * T ^ 3 * ∫ u, f u := by gcongr
  calc affineIntegral f M₁ M₂ M₃ ≤ 576 * (M : ℝ) ^ 6 * ∫ u, f u ^ 2 := hJ
    _ ≤ 576 * (M : ℝ) ^ 6 * (S * ∫ u, f u) := by gcongr
    _ ≤ 576 * (M : ℝ) ^ 6 * ((2 * (K + 1) * T ^ 3 * ∫ u, f u) * ∫ u, f u) := by gcongr
    _ = 1152 * (K + 1) * T ^ 3 * ((M : ℝ) ^ 6 * (∫ u, f u) ^ 2) := by ring

-- The bound by Riemann sums in the form used for `M ≥ T⁵`.
private theorem large_case (h : AffineHyp c (1 / 2) A T S f) (hc : 1 ≤ c) {M : ℕ}
    (hM : 1 ≤ M) (hMT : T ^ 5 ≤ (M : ℝ)) {M₁ M₂ M₃ : ℕ} (h₁ : M₁ ≤ M) (h₂ : M₂ ≤ M)
    (h₃ : M₃ ≤ M) :
    affineIntegral f M₁ M₂ M₃ ≤ 400 * (1 + c * (2 * (2 * π ^ 2 * (|A 1| + |A 3|)) *
      (2 * π ^ 2 * (|A 1| + |A 3|) + 1))) * ((M : ℝ) ^ 6 * (∫ u, f u) ^ 2) := by
  have hT : 0 < T := by linarith [h.one_le]
  have hJ := h.affineIntegral_le_large hc hM h₁ h₂ h₃
  have hS := h.sup_le_mul_integral (by norm_num)
  have hI := h.integral_nonneg
  set K := 2 * π ^ 2 * (|A 1| + |A 3|) with hK
  have hK0 : 0 ≤ K := by positivity
  have hc0 : 0 ≤ c := by linarith
  have hhalf := rpow_half_mul_self hT
  have hΛ : K * T ^ (1 / 2 : ℝ) * T ^ 2 * S ≤ 2 * K * (K + 1) * M * ∫ u, f u := by
    have h1 : K * T ^ (1 / 2 : ℝ) * T ^ 2 * S ≤
        K * T ^ (1 / 2 : ℝ) * T ^ 2 * (2 * (K + 1) * T ^ (1 / 2 : ℝ) * T ^ 2 * ∫ u, f u) :=
      mul_le_mul_of_nonneg_left hS (by have := Real.rpow_pos_of_pos hT (1 / 2 : ℝ); positivity)
    have e : K * T ^ (1 / 2 : ℝ) * T ^ 2 * (2 * (K + 1) * T ^ (1 / 2 : ℝ) * T ^ 2 * ∫ u, f u) =
        2 * K * (K + 1) * (T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ)) * T ^ 4 * ∫ u, f u := by ring
    rw [e, hhalf] at h1
    refine h1.trans ?_
    have : T * T ^ 4 ≤ (M : ℝ) := by
      calc T * T ^ 4 = T ^ 5 := by ring
        _ ≤ (M : ℝ) := hMT
    have h2 : 0 ≤ 2 * K * (K + 1) := by positivity
    calc 2 * K * (K + 1) * T * T ^ 4 * ∫ u, f u = 2 * K * (K + 1) * (T * T ^ 4) * ∫ u, f u := by
          ring
      _ ≤ 2 * K * (K + 1) * M * ∫ u, f u := by gcongr
  refine hJ.trans ?_
  have hM5 : (0 : ℝ) ≤ (M : ℝ) ^ 5 := by positivity
  have hin : (M : ℝ) * (∫ u, f u) + c * (K * T ^ (1 / 2 : ℝ) * T ^ 2 * S) ≤
      (1 + c * (2 * K * (K + 1))) * (M * ∫ u, f u) := by
    have := mul_le_mul_of_nonneg_left hΛ hc0
    nlinarith
  calc 400 * (M : ℝ) ^ 5 * (∫ u, f u) * ((M : ℝ) * (∫ u, f u) +
        c * (K * T ^ (1 / 2 : ℝ) * T ^ 2 * S))
      ≤ 400 * (M : ℝ) ^ 5 * (∫ u, f u) * ((1 + c * (2 * K * (K + 1))) * (M * ∫ u, f u)) :=
        mul_le_mul_of_nonneg_left hin (by positivity)
    _ = 400 * (1 + c * (2 * K * (K + 1))) * ((M : ℝ) ^ 6 * (∫ u, f u) ^ 2) := by ring

end AffineHyp


/-! ### Numerical estimates for the main case -/

-- The frequencies near zero.
private theorem term1_le {CP I M M₁ M₂ M₃ : ℝ} (h1 : 1 ≤ M₁) (h2 : 1 ≤ M₂) (h3 : 1 ≤ M₃)
    (hM₁ : M₁ ≤ M) (hM₂ : M₂ ≤ M) (hM₃ : M₃ ≤ M) :
    2 * CP ^ 2 * M₃ ^ 2 * ((4 * M₁ + 1) ^ 2 * (M₂ * (2 * M₂ / (M₁ + 1) * I)) ^ 2 *
      (2 * M₁ * π / M₃)) ≤ 256 * π * CP ^ 2 * (M ^ 6 * I ^ 2) := by
  have hM10 : 0 < M₁ + 1 := by linarith
  have hM30 : 0 < M₃ := by linarith
  have e : 2 * CP ^ 2 * M₃ ^ 2 * ((4 * M₁ + 1) ^ 2 * (M₂ * (2 * M₂ / (M₁ + 1) * I)) ^ 2 *
      (2 * M₁ * π / M₃)) = 16 * π * CP ^ 2 * ((4 * M₁ + 1) / (M₁ + 1)) ^ 2 *
        (M₁ * M₂ ^ 4 * M₃) * I ^ 2 := by
    field_simp
    ring
  have hr : ((4 * M₁ + 1) / (M₁ + 1)) ^ 2 ≤ 16 := by
    have : (4 * M₁ + 1) / (M₁ + 1) ≤ 4 := by rw [div_le_iff₀ hM10]; linarith
    have h0 : 0 ≤ (4 * M₁ + 1) / (M₁ + 1) := by positivity
    nlinarith
  have hm : M₁ * M₂ ^ 4 * M₃ ≤ M ^ 6 := by
    have h4 : M₂ ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (by linarith) hM₂ 4
    have hM0 : 0 ≤ M := by linarith
    calc M₁ * M₂ ^ 4 * M₃ ≤ M * M ^ 4 * M :=
          mul_le_mul (mul_le_mul hM₁ h4 (by positivity) hM0) hM₃ (by linarith) (by positivity)
      _ = M ^ 6 := by ring
  rw [e]
  have hc : 0 ≤ 16 * π * CP ^ 2 := by positivity
  calc 16 * π * CP ^ 2 * ((4 * M₁ + 1) / (M₁ + 1)) ^ 2 * (M₁ * M₂ ^ 4 * M₃) * I ^ 2
      ≤ 16 * π * CP ^ 2 * 16 * M ^ 6 * I ^ 2 := by gcongr
    _ = 256 * π * CP ^ 2 * (M ^ 6 * I ^ 2) := by ring

-- The main term.
private theorem term2_le {CP CZ Cε T t M M₂ M₃ u W₀ Q₀ P q I : ℝ}
    (hCZ : 0 ≤ CZ) (hCε : 0 ≤ Cε) (hT : 1 ≤ T) (ht : 1 ≤ t) (htT : t ^ 2 ≤ T) (hM : 1 ≤ M)
    (h2 : 1 ≤ M₂) (h3 : 1 ≤ M₃) (hM₂ : M₂ ≤ M) (hu : u = M₃ * W₀)
    (hub : u ≤ (40 * Cε + 5) * M * t ^ 2) (hW₀ : 0 ≤ W₀)
    (hQb : Q₀ ≤ π / M₃ * (CZ * (2 * (T * t ^ 2 / M₂))) * (4 * M₂ ^ 2) *
      ((1 / T) * P + M₂ ^ 2 * (q * I ^ 2)))
    (hP : 0 ≤ P) (hq0 : 0 ≤ q) (hq : q * T ^ 10 ≤ 1) :
    2 * CP ^ 2 * M₃ ^ 2 * (4 * W₀ * Q₀) ≤
      64 * π * CP ^ 2 * CZ * (40 * Cε + 5) * (t ^ 4 * M ^ 2 * P + M ^ 4 * I ^ 2) := by
  have hM30 : 0 < M₃ := by linarith
  have hM20 : 0 < M₂ := by linarith
  have hT0 : 0 < T := by linarith
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have e1 : 2 * CP ^ 2 * M₃ ^ 2 * (4 * W₀ * Q₀) = 8 * CP ^ 2 * u * (M₃ * Q₀) := by
    rw [hu]
    ring
  have hMQ : M₃ * Q₀ ≤ 8 * π * CZ * (t ^ 2 * M₂ * P + T * t ^ 2 * M₂ ^ 3 * (q * I ^ 2)) := by
    have := mul_le_mul_of_nonneg_left hQb hM30.le
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  have hA : u * (t ^ 2 * M₂ * P) ≤ (40 * Cε + 5) * (t ^ 4 * M ^ 2 * P) := by
    calc u * (t ^ 2 * M₂ * P) ≤ ((40 * Cε + 5) * M * t ^ 2) * (t ^ 2 * M * P) := by
          refine mul_le_mul hub ?_ (by positivity) (by positivity)
          gcongr
      _ = (40 * Cε + 5) * (t ^ 4 * M ^ 2 * P) := by ring
  have hB : u * (T * t ^ 2 * M₂ ^ 3 * (q * I ^ 2)) ≤ (40 * Cε + 5) * (M ^ 4 * I ^ 2) := by
    have h3' : M₂ ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by linarith) hM₂ 3
    have hTq : T * T * T * q ≤ 1 := by
      have : T * T * T ≤ T ^ 10 := by
        calc T * T * T = T ^ 3 := by ring
          _ ≤ T ^ 10 := pow_le_pow_right₀ hT (by norm_num)
      nlinarith
    calc u * (T * t ^ 2 * M₂ ^ 3 * (q * I ^ 2))
        ≤ ((40 * Cε + 5) * M * t ^ 2) * (T * t ^ 2 * M ^ 3 * (q * I ^ 2)) := by
          refine mul_le_mul hub ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ ((40 * Cε + 5) * M * T) * (T * T * M ^ 3 * (q * I ^ 2)) := by
          gcongr
      _ = (40 * Cε + 5) * (M ^ 4 * I ^ 2) * (T * T * T * q) := by ring
      _ ≤ (40 * Cε + 5) * (M ^ 4 * I ^ 2) * 1 := by gcongr
      _ = (40 * Cε + 5) * (M ^ 4 * I ^ 2) := mul_one _
  rw [e1]
  calc 8 * CP ^ 2 * u * (M₃ * Q₀)
      ≤ 8 * CP ^ 2 * u * (8 * π * CZ * (t ^ 2 * M₂ * P + T * t ^ 2 * M₂ ^ 3 * (q * I ^ 2))) :=
        mul_le_mul_of_nonneg_left hMQ (by positivity)
    _ = 64 * π * CP ^ 2 * CZ * (u * (t ^ 2 * M₂ * P) +
          u * (T * t ^ 2 * M₂ ^ 3 * (q * I ^ 2))) := by ring
    _ ≤ 64 * π * CP ^ 2 * CZ * ((40 * Cε + 5) * (t ^ 4 * M ^ 2 * P) +
          (40 * Cε + 5) * (M ^ 4 * I ^ 2)) := by gcongr
    _ = 64 * π * CP ^ 2 * CZ * (40 * Cε + 5) * (t ^ 4 * M ^ 2 * P + M ^ 4 * I ^ 2) := by ring


private theorem rat_pow_le {T t : ℝ} (hT : 1 ≤ T) (ht : 1 ≤ t) {j : ℕ} (htj : T ^ 10 ≤ t ^ j)
    (n : ℕ) (hn : n ≤ 40) : (1 / (T * t ^ 2)) ^ (2 * j) * T ^ (2 * j + n) ≤ 1 := by
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have e : (1 / (T * t ^ 2)) ^ (2 * j) * T ^ (2 * j + n) = T ^ n / (t ^ j) ^ 4 := by
    rw [div_pow, mul_pow, pow_add, ← pow_mul, ← pow_mul]
    field_simp
    ring
  rw [e, div_le_one (by positivity)]
  calc T ^ n ≤ T ^ 40 := pow_le_pow_right₀ hT hn
    _ = (T ^ 10) ^ 4 := by ring
    _ ≤ (t ^ j) ^ 4 := pow_le_pow_left₀ (by positivity) htj 4

-- The tail beyond `L |m₁|`.
private theorem term3_le {CP Cε A' T t M M₁ M₂ M₃ u W₀ D I : ℝ} {j : ℕ} (hT : 1 ≤ T)
    (ht : 1 ≤ t) (htj : T ^ 10 ≤ t ^ j) (hM : 1 ≤ M) (h1 : 1 ≤ M₁)
    (h2 : 1 ≤ M₂) (h3 : 1 ≤ M₃) (hM₁ : M₁ ≤ M) (hM₂ : M₂ ≤ M) (hM₃ : M₃ ≤ M)
    (hCε : 0 ≤ Cε) (hu : u = M₃ * W₀) (hub : u ≤ (40 * Cε + 5) * M * t ^ 2) (hW₀ : 0 ≤ W₀)
    (hD0 : 0 ≤ D) (hD : D ≤ A' * T ^ (j + 4) * I) :
    2 * CP ^ 2 * M₃ ^ 2 * (W₀ * (4 * M₁ + 1) * (2 * M₂ ^ 2 * D ^ 2 *
      (1 / (M₂ * (T * t ^ 2 / M₂))) ^ (2 * j) * (π / (T * t ^ 2 / M₂)))) ≤
      20 * π * CP ^ 2 * (40 * Cε + 5) * A' ^ 2 * (M ^ 6 * I ^ 2) := by
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have hM20 : 0 < M₂ := by linarith
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have e1 : M₂ * (T * t ^ 2 / M₂) = T * t ^ 2 := by field_simp
  have e2 : π / (T * t ^ 2 / M₂) = π * M₂ / (T * t ^ 2) := by field_simp
  rw [e1, e2]
  have hD2 : D ^ 2 ≤ A' ^ 2 * T ^ (2 * j + 8) * I ^ 2 := by
    calc D ^ 2 ≤ (A' * T ^ (j + 4) * I) ^ 2 := pow_le_pow_left₀ hD0 hD 2
      _ = A' ^ 2 * T ^ (2 * j + 8) * I ^ 2 := by ring
  have hR := rat_pow_le hT ht htj 8 (by norm_num)
  set X := (1 / (T * t ^ 2)) ^ (2 * j) with hX
  have hX0 : 0 ≤ X := by positivity
  have e3 : 2 * CP ^ 2 * M₃ ^ 2 * (W₀ * (4 * M₁ + 1) * (2 * M₂ ^ 2 * D ^ 2 * X *
      (π * M₂ / (T * t ^ 2)))) =
      4 * π * CP ^ 2 * (u * (4 * M₁ + 1) * M₃ * M₂ ^ 3 * D ^ 2 * X / (T * t ^ 2)) := by
    rw [hu]
    field_simp
    ring
  rw [e3]
  have hc : 0 ≤ 4 * π * CP ^ 2 := by positivity
  have hm1 : 4 * M₁ + 1 ≤ 5 * M := by linarith
  have hm23 : M₃ * M₂ ^ 3 ≤ M ^ 4 := by
    have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ M₂) hM₂ 3
    calc M₃ * M₂ ^ 3 ≤ M * M ^ 3 := mul_le_mul hM₃ this (by positivity) (by linarith)
      _ = M ^ 4 := by ring
  have key : u * (4 * M₁ + 1) * M₃ * M₂ ^ 3 * D ^ 2 * X / (T * t ^ 2) ≤
      5 * (40 * Cε + 5) * A' ^ 2 * (M ^ 6 * I ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    calc u * (4 * M₁ + 1) * M₃ * M₂ ^ 3 * D ^ 2 * X
        ≤ ((40 * Cε + 5) * M * t ^ 2) * (5 * M) * M ^ 4 *
            (A' ^ 2 * T ^ (2 * j + 8) * I ^ 2) * X := by
          have h1' : u * (4 * M₁ + 1) ≤ ((40 * Cε + 5) * M * t ^ 2) * (5 * M) :=
            mul_le_mul hub hm1 (by linarith) (by positivity)
          have h2' : u * (4 * M₁ + 1) * (M₃ * M₂ ^ 3) ≤
              ((40 * Cε + 5) * M * t ^ 2) * (5 * M) * M ^ 4 :=
            mul_le_mul h1' hm23 (by positivity) (by positivity)
          have h3' := mul_le_mul h2' hD2 (by positivity) (by positivity)
          have h4' := mul_le_mul_of_nonneg_right h3' hX0
          calc u * (4 * M₁ + 1) * M₃ * M₂ ^ 3 * D ^ 2 * X
              = u * (4 * M₁ + 1) * (M₃ * M₂ ^ 3) * D ^ 2 * X := by ring
            _ ≤ _ := h4'
      _ = 5 * (40 * Cε + 5) * A' ^ 2 * (M ^ 6 * I ^ 2) * t ^ 2 *
            (X * T ^ (2 * j + 8)) := by ring
      _ ≤ 5 * (40 * Cε + 5) * A' ^ 2 * (M ^ 6 * I ^ 2) * t ^ 2 * 1 := by gcongr
      _ ≤ 5 * (40 * Cε + 5) * A' ^ 2 * (M ^ 6 * I ^ 2) * (T * t ^ 2) := by
          rw [mul_one]
          have : t ^ 2 ≤ T * t ^ 2 := le_mul_of_one_le_left (by positivity) hT
          gcongr
  calc 4 * π * CP ^ 2 * (u * (4 * M₁ + 1) * M₃ * M₂ ^ 3 * D ^ 2 * X / (T * t ^ 2))
      ≤ 4 * π * CP ^ 2 * (5 * (40 * Cε + 5) * A' ^ 2 * (M ^ 6 * I ^ 2)) :=
        mul_le_mul_of_nonneg_left key hc
    _ = 20 * π * CP ^ 2 * (40 * Cε + 5) * A' ^ 2 * (M ^ 6 * I ^ 2) := by ring

-- The tail beyond `Ξ`.
private theorem term4_le {CP A' T t M M₁ M₂ M₃ D I L : ℝ} {j : ℕ} (hT : 1 ≤ T)
    (ht : 1 ≤ t) (htT : t ^ 2 ≤ T) (htj : T ^ 10 ≤ t ^ j) (hM : 1 ≤ M) (h1 : 1 ≤ M₁)
    (h2 : 1 ≤ M₂) (h3 : 1 ≤ M₃) (hM₁ : M₁ ≤ M) (hM₂ : M₂ ≤ M) (hM₃ : M₃ ≤ M)
    (hL : L = T * t ^ 2 / M₂) (hD0 : 0 ≤ D) (hD : D ≤ A' * T ^ (j + 4) * I) :
    2 * CP ^ 2 * M₃ ^ 2 * ((4 * M₁ + 1) ^ 2 * (2 * ⌈4 * L⌉ + 2) *
      (2 * M₂ ^ 2 * D ^ 2 * (2 * M₁ / (M₂ * (2 * M * T * t ^ 2))) ^ (2 * j) *
        (π / (2 * M * T * t ^ 2)))) ≤ 600 * π * CP ^ 2 * A' ^ 2 * (M ^ 6 * I ^ 2) := by
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have hM20 : 0 < M₂ := by linarith
  have hM0 : 0 < M := by linarith
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hLb : L ≤ T ^ 2 := by
    rw [hL, div_le_iff₀ hM20]
    calc T * t ^ 2 ≤ T * T := by gcongr
      _ ≤ T ^ 2 * M₂ := by nlinarith
  have hceil : (2 * ⌈4 * L⌉ + 2 : ℝ) ≤ 12 * T ^ 2 := by
    have := Int.ceil_lt_add_one (4 * L)
    have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT
    linarith
  have hceil0 : (0 : ℝ) ≤ 2 * ⌈4 * L⌉ + 2 := by
    have := Int.ceil_nonneg (show (0 : ℝ) ≤ 4 * L by linarith)
    have : (0 : ℝ) ≤ ⌈4 * L⌉ := by exact_mod_cast this
    linarith
  have hratio : 2 * M₁ / (M₂ * (2 * M * T * t ^ 2)) ≤ 1 / (T * t ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hm : M₁ ≤ M₂ * M := by nlinarith
    calc 2 * M₁ * (T * t ^ 2) ≤ 2 * (M₂ * M) * (T * t ^ 2) := by gcongr
      _ = 1 * (M₂ * (2 * M * T * t ^ 2)) := by ring
  have hpow : (2 * M₁ / (M₂ * (2 * M * T * t ^ 2))) ^ (2 * j) ≤ (1 / (T * t ^ 2)) ^ (2 * j) :=
    pow_le_pow_left₀ (by positivity) hratio _
  have hpi : π / (2 * M * T * t ^ 2) ≤ π / 2 := by
    refine div_le_div_of_nonneg_left Real.pi_pos.le two_pos ?_
    have : 1 ≤ M * T * t ^ 2 := by
      have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM hT)
        (one_le_pow₀ ht (n := 2))
      linarith
    linarith
  have hD2 : D ^ 2 ≤ A' ^ 2 * T ^ (2 * j + 8) * I ^ 2 := by
    calc D ^ 2 ≤ (A' * T ^ (j + 4) * I) ^ 2 := pow_le_pow_left₀ hD0 hD 2
      _ = A' ^ 2 * T ^ (2 * j + 8) * I ^ 2 := by ring
  have hR := rat_pow_le hT ht htj 10 (by norm_num)
  have hm1 : (4 * M₁ + 1) ^ 2 ≤ 25 * M ^ 2 := by nlinarith
  have hm3 : M₃ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by linarith) hM₃ 2
  have hm2 : M₂ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by linarith) hM₂ 2
  set X := (1 / (T * t ^ 2)) ^ (2 * j) with hX
  set Y := (2 * M₁ / (M₂ * (2 * M * T * t ^ 2))) ^ (2 * j) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hX0 : 0 ≤ X := by positivity
  calc 2 * CP ^ 2 * M₃ ^ 2 * ((4 * M₁ + 1) ^ 2 * (2 * ⌈4 * L⌉ + 2) *
        (2 * M₂ ^ 2 * D ^ 2 * Y * (π / (2 * M * T * t ^ 2))))
      ≤ 2 * CP ^ 2 * M ^ 2 * ((25 * M ^ 2) * (12 * T ^ 2) *
        (2 * M ^ 2 * (A' ^ 2 * T ^ (2 * j + 8) * I ^ 2) * X * (π / 2))) := by
        gcongr
    _ = 600 * π * CP ^ 2 * A' ^ 2 * (M ^ 6 * I ^ 2) * (X * T ^ (2 * j + 10)) := by ring
    _ ≤ 600 * π * CP ^ 2 * A' ^ 2 * (M ^ 6 * I ^ 2) * 1 := by gcongr
    _ = 600 * π * CP ^ 2 * A' ^ 2 * (M ^ 6 * I ^ 2) := mul_one _



-- The weight count `M₃ W₀ ≤ (40 Cε + 5) M t²`.
private theorem hub_le {Cε T t M M₁ M₃ q Ξ R ε W₀ : ℝ} (hT : 1 ≤ T) (ht1 : 1 ≤ t)
    (htT : t ^ 2 ≤ T) (hm1 : 1 ≤ M₁) (hm3 : 1 ≤ M₃) (hM1r : M₁ ≤ M) (hM3r : M₃ ≤ M)
    (hT5 : M ≤ T ^ 5) (hq0 : 0 ≤ q) (hqT : q * T ^ 10 ≤ 1) (hΞ : Ξ = 2 * M * T * t ^ 2)
    (hR : R = 2 * M₁ * t / M₃) (hCε0 : 0 ≤ Cε) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (htε : (T ^ 7) ^ ε = t)
    (hW₀ : W₀ = (2 * R + 1) * (2 * Cε * (Ξ + R) ^ ε) + (4 * M₁ + 1) * q) :
    M₃ * W₀ ≤ (40 * Cε + 5) * M * t ^ 2 := by
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have hM30 : 0 < M₃ := by linarith
  have hM0 : 0 ≤ M := by linarith
  have htt : t ≤ t ^ 2 := by nlinarith
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hΞR : Ξ + R ≤ 4 * T ^ 7 := by
    have h1' : Ξ ≤ 2 * T ^ 7 := by
      rw [hΞ]
      calc 2 * M * T * t ^ 2 ≤ 2 * T ^ 5 * T * T := by gcongr
        _ = 2 * T ^ 7 := by ring
    have h2' : R ≤ 2 * T ^ 7 := by
      rw [hR, div_le_iff₀ hM30]
      have h3 : M₁ * t ≤ T ^ 5 * T := mul_le_mul (hM1r.trans hT5) (htt.trans htT)
        ht0.le (by positivity)
      have hT6 : T ^ 5 * T ≤ T ^ 7 := by
        calc T ^ 5 * T = T ^ 6 := by ring
          _ ≤ T ^ 7 := pow_le_pow_right₀ hT (by norm_num)
      have h4 : 2 * T ^ 7 ≤ 2 * T ^ 7 * M₃ := le_mul_of_one_le_right (by positivity) hm3
      linarith
    linarith
  have hpow : (Ξ + R) ^ ε ≤ 4 * t := by
    have hΞ0 : 0 ≤ Ξ := by rw [hΞ]; positivity
    calc (Ξ + R) ^ ε ≤ (4 * T ^ 7) ^ ε := Real.rpow_le_rpow (by positivity) hΞR hε0.le
      _ = (4 : ℝ) ^ ε * (T ^ 7) ^ ε := Real.mul_rpow (by norm_num) (by positivity)
      _ = (4 : ℝ) ^ ε * t := by rw [htε]
      _ ≤ 4 * t := by
          gcongr
          calc (4 : ℝ) ^ ε ≤ (4 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
            _ = 4 := Real.rpow_one 4
  have e1 : M₃ * (2 * R + 1) = 4 * M₁ * t + M₃ := by
    rw [hR]
    field_simp
    ring
  have h1' : M₃ * (2 * R + 1) ≤ 5 * M * t := by
    rw [e1]
    have : M₃ ≤ M * t := le_trans hM3r (le_mul_of_one_le_right hM0 ht1)
    have : 4 * M₁ * t ≤ 4 * M * t := by gcongr
    linarith
  have h2' : M₃ * ((4 * M₁ + 1) * q) ≤ 5 * M * t ^ 2 := by
    have h5 : 4 * M₁ + 1 ≤ 5 * T ^ 5 := by
      have : (1 : ℝ) ≤ T ^ 5 := one_le_pow₀ hT
      linarith [hM1r.trans hT5]
    have h6 : M₃ * (4 * M₁ + 1) ≤ M * (5 * T ^ 5) :=
      mul_le_mul hM3r h5 (by linarith) hM0
    have hT510 : T ^ 5 * q ≤ 1 := by
      have : T ^ 5 ≤ T ^ 10 := pow_le_pow_right₀ hT (by norm_num)
      have := mul_le_mul_of_nonneg_right this hq0
      linarith
    calc M₃ * ((4 * M₁ + 1) * q) = (M₃ * (4 * M₁ + 1)) * q := by ring
      _ ≤ (M * (5 * T ^ 5)) * q := mul_le_mul_of_nonneg_right h6 hq0
      _ = 5 * M * (T ^ 5 * q) := by ring
      _ ≤ 5 * M * 1 := by gcongr
      _ ≤ 5 * M * t ^ 2 := by
          rw [mul_one]
          exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht1)
  have hΞR0 : 0 ≤ Ξ + R := by rw [hΞ]; positivity
  have h3' : M₃ * (2 * R + 1) * (2 * Cε * (Ξ + R) ^ ε) ≤ (5 * M * t) * (2 * Cε * (4 * t)) :=
    mul_le_mul h1' (mul_le_mul_of_nonneg_left hpow (by positivity))
      (mul_nonneg (mul_nonneg two_pos.le hCε0) (Real.rpow_nonneg hΞR0 _))
      (mul_nonneg (mul_nonneg (by norm_num) hM0) ht0.le)
  calc M₃ * W₀ = M₃ * (2 * R + 1) * (2 * Cε * (Ξ + R) ^ ε) + M₃ * ((4 * M₁ + 1) * q) := by
        rw [hW₀]; ring
    _ ≤ (5 * M * t) * (2 * Cε * (4 * t)) + 5 * M * t ^ 2 := add_le_add h3' h2'
    _ = (40 * Cε + 5) * M * t ^ 2 := by ring


namespace AffineHyp

variable {c T S : ℝ} {A : ℕ → ℝ} {f : ℝ → ℝ}

-- The main term `Q₀`, through the dual form and the hypothesis on the smoothing.
private theorem Q0_le (h : AffineHyp c (1 / 2) A T S f) (hc : 1 ≤ c) {δ η K CZ L : ℝ}
    {k : ℕ} {M M₂ M₃ : ℕ} (hM30 : (0 : ℝ) < M₃) (hk2 : 2 ≤ k)
    (hZ : ∀ L x : ℝ, 1 / 2 ≤ L →
      (1 + 2 * L * |x - round x|) ^ k * ‖zFun L x‖ ≤ CZ * (2 * L))
    (hCZ0 : 0 ≤ CZ) (h2 : 1 ≤ M₂) (hM₂ : M₂ ≤ M) (hr : T ^ η / (2 * L) ≤ M₂ * T ^ (δ - 1))
    (hL0 : 0 < L)
    (hK : ∀ M₁ M₂ M₃ : ℕ, M₁ ≤ M → M₂ ≤ M → (M₃ : ℝ) ≤ 8 * c * M →
      affineIntegral (fun u => scaleSmoothing f T δ u) M₁ M₂ M₃ ≤ K) :
    ∫ ζ, (if 1 / 2 ≤ L then omegaFun L M₃ k ζ else 0) * ‖phiFull f M₂ ζ‖ ^ 2 ≤
      π / M₃ * (CZ * (2 * L)) * (4 * (M₂ : ℝ) ^ 2) *
        ((1 / T) * (Real.sqrt (∫ u, f u ^ 2) * Real.sqrt K) +
          (M₂ : ℝ) ^ 2 * (((1 + T ^ η) ^ k)⁻¹ * (∫ u, f u) ^ 2)) := by
  by_cases hL2 : 1 / 2 ≤ L
  · simp only [hL2, ite_true]
    exact h.integral_omega_normSq_le_K hc hM30 hk2 hL2 (fun x => hZ L x hL2) h2 hM₂ hr hK
  · simp only [hL2, ite_false, zero_mul, integral_zero]
    have hT0 : 0 < T := by linarith [h.one_le]
    have := Real.rpow_pos_of_pos hT0 η
    positivity

-- The decay constant `D` in terms of the mass.
private theorem D_le (h : AffineHyp c (1 / 2) A T S f) (j : ℕ) :
    |A (j + 1)| * T ^ (1 / 2 : ℝ) * T ^ (j + 1) * S ≤
      |A (j + 1)| * (2 * (2 * π ^ 2 * (|A 1| + |A 3|) + 1)) * T ^ (j + 4) * ∫ u, f u := by
  have hT0 : 0 < T := by linarith [h.one_le]
  have hS := h.sup_le_mul_integral (by norm_num)
  have hh : 0 ≤ |A (j + 1)| * T ^ (1 / 2 : ℝ) * T ^ (j + 1) := by
    have := Real.rpow_pos_of_pos hT0 (1 / 2 : ℝ)
    positivity
  calc |A (j + 1)| * T ^ (1 / 2 : ℝ) * T ^ (j + 1) * S
      ≤ |A (j + 1)| * T ^ (1 / 2 : ℝ) * T ^ (j + 1) *
          (2 * (2 * π ^ 2 * (|A 1| + |A 3|) + 1) * T ^ (1 / 2 : ℝ) * T ^ 2 * ∫ u, f u) :=
        mul_le_mul_of_nonneg_left hS hh
    _ = |A (j + 1)| * (2 * (2 * π ^ 2 * (|A 1| + |A 3|) + 1)) *
          (T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ)) * T ^ (j + 3) * ∫ u, f u := by ring
    _ = _ := by rw [rpow_half_mul_self hT0]; ring

end AffineHyp

/-! ### The main case -/

private theorem main_case {c δ : ℝ} (hc : 1 ≤ c) (hδ : 0 < δ) (hδ3 : δ < 3) (A : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T S K : ℝ) (M : ℕ) (f : ℝ → ℝ), AffineHyp c (1 / 2) A T S f →
      1 ≤ M → (M : ℝ) < T ^ 5 →
      (∀ M₁ M₂ M₃ : ℕ, M₁ ≤ M → M₂ ≤ M → (M₃ : ℝ) ≤ 8 * c * M →
        affineIntegral (fun u => scaleSmoothing f T δ u) M₁ M₂ M₃ ≤ K) →
      ∀ M₁ M₂ M₃ : ℕ, 1 ≤ M₁ → 1 ≤ M₂ → 1 ≤ M₃ → M₁ ≤ M → M₂ ≤ M → M₃ ≤ M →
        affineIntegral f M₁ M₂ M₃ ≤ C * T ^ δ * ((M : ℝ) ^ 6 * (∫ u, f u) ^ 2 +
          Real.sqrt ((M : ℝ) ^ 4 * ∫ u, f u ^ 2) * Real.sqrt K) := by
  set η := δ / 8 with hη
  have hη0 : 0 < η := by positivity
  set ε := η / 7 with hεdef
  have hε0 : 0 < ε := by positivity
  set k := ⌈10 / η⌉₊ + 2 with hk
  set j := ⌈10 / η⌉₊ + 1 with hj
  have hk2 : 2 ≤ k := by omega
  obtain ⟨CP, hCP0, hP⟩ := exists_norm_sum_exp_symBump_le k
  obtain ⟨CZ, hCZ0, hZ⟩ := exists_zFun_bound k
  obtain ⟨Cε, hCε0, hC⟩ := exists_card_le_of_near hε0
  set KA := 2 * π ^ 2 * (|A 1| + |A 3|) with hKA
  have hKA0 : 0 ≤ KA := by positivity
  set A' := |A (j + 1)| * (2 * (KA + 1)) with hA'
  have hA'0 : 0 ≤ A' := by positivity
  refine ⟨256 * π * CP ^ 2 + 64 * π * CP ^ 2 * CZ * (40 * Cε + 5) +
    20 * π * CP ^ 2 * (40 * Cε + 5) * A' ^ 2 + 600 * π * CP ^ 2 * A' ^ 2, by positivity,
    fun T S K M f h hM hMT hK M₁ M₂ M₃ h1 h2 h3 hM₁ hM₂ hM₃ => ?_⟩
  have hT : 1 ≤ T := h.one_le
  have hT0 : 0 < T := by linarith
  set t := T ^ η with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hT hη0.le
  have ht0 : 0 < t := by linarith
  have htT : t ^ 2 ≤ T := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    calc T ^ (η * ((2 : ℕ) : ℝ)) ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT (by push_cast; rw [hη]; linarith)
      _ = T := Real.rpow_one T
  have hpowge : ∀ n : ℕ, 10 / η ≤ n → T ^ 10 ≤ t ^ n := by
    intro n hn
    rw [ht, ← Real.rpow_natCast (T ^ η) n, ← Real.rpow_mul hT0.le, ← Real.rpow_natCast T 10]
    refine Real.rpow_le_rpow_of_exponent_le hT ?_
    rw [div_le_iff₀ hη0] at hn
    push_cast
    linarith
  have htk : T ^ 10 ≤ t ^ k := hpowge k (by
    rw [hk]; push_cast; linarith [Nat.le_ceil (10 / η)])
  have htj : T ^ 10 ≤ t ^ j := hpowge j (by
    rw [hj]; push_cast; linarith [Nat.le_ceil (10 / η)])
  have hTδ : T ^ δ = t ^ 8 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    congr 1
    rw [hη]
    push_cast
    ring
  have hm1 : (1 : ℝ) ≤ M₁ := by exact_mod_cast h1
  have hm2 : (1 : ℝ) ≤ M₂ := by exact_mod_cast h2
  have hm3 : (1 : ℝ) ≤ M₃ := by exact_mod_cast h3
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM1r : (M₁ : ℝ) ≤ M := by exact_mod_cast hM₁
  have hM2r : (M₂ : ℝ) ≤ M := by exact_mod_cast hM₂
  have hM3r : (M₃ : ℝ) ≤ M := by exact_mod_cast hM₃
  set I := ∫ u, f u with hI
  have hI0 : 0 ≤ I := h.integral_nonneg
  set L := T * t ^ 2 / M₂ with hL
  have hL0 : 0 < L := by positivity
  set Ξ := 2 * M * T * t ^ 2 with hΞ
  have hΞ0 : 0 < Ξ := by positivity
  have pieces := h.affineIntegral_le_pieces hc hk2 hP hC hCP0 hCε0.le hε0.le h1 h2 h3
    (τ := t) (Ξ := Ξ) (L := L) ht0.le hΞ0 hL0 j
  have hM30 : (0 : ℝ) < M₃ := by linarith
  set q := ((1 + t) ^ k)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hqT : q * T ^ 10 ≤ 1 := by
    rw [hq, inv_mul_le_iff₀ (by positivity), mul_one]
    exact htk.trans (pow_le_pow_left₀ ht0.le (by linarith) k)
  set R := 2 * (M₁ : ℝ) * t / M₃ with hR
  have hR0 : 0 ≤ R := by positivity
  set W₀ := (2 * R + 1) * (2 * Cε * (Ξ + R) ^ ε) + (4 * M₁ + 1) * q with hW₀
  have hW₀0 : 0 ≤ W₀ := by positivity
  have hT5 : (M : ℝ) ≤ T ^ 5 := hMT.le
  have hub : M₃ * W₀ ≤ (40 * Cε + 5) * M * t ^ 2 :=
    hub_le hT ht1 htT hm1 hm3 hM1r hM3r hT5 hq0 hqT hΞ hR hCε0.le hε0 (by rw [hεdef, hη]; linarith)
      (by rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le, hεdef]; congr 1; push_cast; ring)
      hW₀
  set Q₀ := ∫ ζ, (if 1 / 2 ≤ L then omegaFun L M₃ k ζ else 0) * ‖phiFull f M₂ ζ‖ ^ 2 with hQ₀
  have hr : t / (2 * L) ≤ M₂ * T ^ (δ - 1) := by
    have e : T ^ (δ - 1) = t ^ 8 / T := by rw [Real.rpow_sub_one hT0.ne', hTδ]
    have e2 : (M₂ : ℝ) * (t ^ 8 / T) * (2 * L) = 2 * t ^ 10 := by
      rw [hL]
      field_simp
    rw [e, div_le_iff₀ (by positivity), e2]
    have : t ≤ t ^ 10 := by
      calc t = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ 10 := pow_le_pow_right₀ ht1 (by norm_num)
    linarith
  have hQb := h.Q0_le hc (δ := δ) (η := η) (K := K) (CZ := CZ) (L := L) (k := k) (M := M)
    (M₂ := M₂) (M₃ := M₃) hM30 hk2 hZ hCZ0 h2 hM₂ hr hL0 hK
  set D := |A (j + 1)| * T ^ (1 / 2 : ℝ) * T ^ (j + 1) * S with hDdef
  have hD0 : 0 ≤ D := by
    have := h.sup_nonneg
    have := Real.rpow_pos_of_pos hT0 (1 / 2 : ℝ)
    positivity
  have hD : D ≤ A' * T ^ (j + 4) * I := h.D_le j
  set P := Real.sqrt (∫ u, f u ^ 2) * Real.sqrt K with hPdef
  have hP0 : 0 ≤ P := by positivity
  have t1 := term1_le (CP := CP) (I := I) hm1 hm2 hm3 hM1r hM2r hM3r
  have t2 := term2_le (CP := CP) (Q₀ := Q₀) (P := P) (u := (M₃ : ℝ) * W₀) (W₀ := W₀) (q := q)
    (I := I) hCZ0 hCε0.le hT ht1 htT hMr hm2 hm3 hM2r rfl hub hW₀0 hQb hP0 hq0 hqT
  have t3 := term3_le (CP := CP) (A' := A') (u := (M₃ : ℝ) * W₀) (W₀ := W₀) (D := D) (I := I)
    hT ht1 htj hMr hm1 hm2 hm3 hM1r hM2r hM3r hCε0.le rfl hub hW₀0 hD0 hD
  have t4 := term4_le (CP := CP) (A' := A') (D := D) (I := I) (L := L) hT ht1 htT htj hMr hm1
    hm2 hm3 hM1r hM2r hM3r hL hD0 hD
  have t3' : 2 * CP ^ 2 * (M₃ : ℝ) ^ 2 * (W₀ * (4 * M₁ + 1) * (2 * (M₂ : ℝ) ^ 2 * D ^ 2 *
      (1 / (M₂ * L)) ^ (2 * j) * (π / L))) ≤
      20 * π * CP ^ 2 * (40 * Cε + 5) * A' ^ 2 * ((M : ℝ) ^ 6 * I ^ 2) := t3
  have t4' : 2 * CP ^ 2 * (M₃ : ℝ) ^ 2 * ((4 * M₁ + 1) ^ 2 * (2 * ⌈4 * L⌉ + 2) *
      (2 * (M₂ : ℝ) ^ 2 * D ^ 2 * (2 * M₁ / (M₂ * Ξ)) ^ (2 * j) * (π / Ξ))) ≤
      600 * π * CP ^ 2 * A' ^ 2 * ((M : ℝ) ^ 6 * I ^ 2) := t4
  rw [mul_add, mul_add, mul_add] at pieces
  have hJ : affineIntegral f M₁ M₂ M₃ ≤ 256 * π * CP ^ 2 * ((M : ℝ) ^ 6 * I ^ 2) +
      64 * π * CP ^ 2 * CZ * (40 * Cε + 5) * (t ^ 4 * (M : ℝ) ^ 2 * P + (M : ℝ) ^ 4 * I ^ 2) +
      20 * π * CP ^ 2 * (40 * Cε + 5) * A' ^ 2 * ((M : ℝ) ^ 6 * I ^ 2) +
      600 * π * CP ^ 2 * A' ^ 2 * ((M : ℝ) ^ 6 * I ^ 2) := by
    linarith [pieces, t1, t2, t3', t4']
  have hsq : Real.sqrt ((M : ℝ) ^ 4 * ∫ u, f u ^ 2) * Real.sqrt K = (M : ℝ) ^ 2 * P := by
    rw [Real.sqrt_mul (by positivity), show (M : ℝ) ^ 4 = ((M : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity), hPdef]
    ring
  rw [hsq]
  set X := (M : ℝ) ^ 6 * I ^ 2 with hX
  set Y := (M : ℝ) ^ 2 * P with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hTδ1 : 1 ≤ T ^ δ := by rw [hTδ]; exact one_le_pow₀ ht1
  have ht4 : t ^ 4 ≤ T ^ δ := by rw [hTδ]; exact pow_le_pow_right₀ ht1 (by norm_num)
  have hM4 : (M : ℝ) ^ 4 * I ^ 2 ≤ X := by
    rw [hX]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hMr (by norm_num)) (sq_nonneg _)
  have hXδ : X ≤ T ^ δ * X := by
    calc X = 1 * X := (one_mul X).symm
      _ ≤ T ^ δ * X := mul_le_mul_of_nonneg_right hTδ1 hX0
  have u1 : X ≤ T ^ δ * (X + Y) := by
    have : T ^ δ * X ≤ T ^ δ * (X + Y) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have u2 : t ^ 4 * (M : ℝ) ^ 2 * P + (M : ℝ) ^ 4 * I ^ 2 ≤ T ^ δ * (X + Y) := by
    have e3 : t ^ 4 * (M : ℝ) ^ 2 * P = t ^ 4 * Y := by rw [hY]; ring
    rw [e3]
    have h5 := mul_le_mul_of_nonneg_right ht4 hY0
    have e4 : T ^ δ * (X + Y) = T ^ δ * X + T ^ δ * Y := by ring
    rw [e4]
    linarith
  have hc1 : 0 ≤ 256 * π * CP ^ 2 := by positivity
  have hc2 : 0 ≤ 64 * π * CP ^ 2 * CZ * (40 * Cε + 5) := by positivity
  have hc3 : 0 ≤ 20 * π * CP ^ 2 * (40 * Cε + 5) * A' ^ 2 := by positivity
  have hc4 : 0 ≤ 600 * π * CP ^ 2 * A' ^ 2 := by positivity
  calc affineIntegral f M₁ M₂ M₃ ≤ _ := hJ
    _ ≤ 256 * π * CP ^ 2 * (T ^ δ * (X + Y)) +
        64 * π * CP ^ 2 * CZ * (40 * Cε + 5) * (T ^ δ * (X + Y)) +
        20 * π * CP ^ 2 * (40 * Cε + 5) * A' ^ 2 * (T ^ δ * (X + Y)) +
        600 * π * CP ^ 2 * A' ^ 2 * (T ^ δ * (X + Y)) := by
      gcongr
    _ = _ := by ring


/-! ### Lemma 9.2 and Proposition 9.1 -/

private theorem affineIntegral_eq_zero_left (f : ℝ → ℝ) (M₂ M₃ : ℕ) :
    affineIntegral f 0 M₂ M₃ = 0 := by
  rw [affineIntegral_eq]
  have : ∀ u, affineSum f 0 M₂ M₃ u = 0 := fun u => by
    unfold affineSum
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    push_cast at hm
    have : |m| ≤ 0 := abs_le.mpr ⟨by linarith [hm.1.1], by linarith [hm.1.2]⟩
    omega
  simp [this]

private theorem affineIntegral_eq_zero_mid (f : ℝ → ℝ) (M₁ M₃ : ℕ) :
    affineIntegral f M₁ 0 M₃ = 0 := by
  rw [affineIntegral_eq]
  have : ∀ u, affineSum f M₁ 0 M₃ u = 0 := fun u => by
    unfold affineSum
    simp
  simp [this]

/-- **Iterative bound for sums of affine images.** For every
$c \ge 1$ and $\delta > 0$ there is $\theta > 0$ (one can take $\theta = 1/2$) such that for
all constants $A_j$ there is $C$ with the following property. Let $T \ge 1$, let $M \ge 1$ be
natural, let $f \ge 0$ be continuous, vanishing outside $[1/c, c]$, with maximum $S$ and with
$|\xi|^j |\hat f(\xi)| \le A_j T^{\theta} T^j S$ for all $j$ and $\xi$, and let $\tilde f$ be the
smoothing of $f$ at scale $T^{\delta}/T$. If $K \ge 0$ bounds the integrals of squared sums of
affine images of $\tilde f$ for all natural $M_1, M_2 \le M$ and $M_3 \le 8cM$, then for all
natural $M_1, M_2, M_3 \le M$,
$$\int \Bigl(\sum_{M_1 < |m_1| \le 2M_1} \sum_{M_2 < m_2 \le 2M_2} \sum_{|m_3| \le M_3}
f\Bigl(\frac{m_1 u + m_3}{m_2}\Bigr)\Bigr)^2 du \le C T^{\delta} \Bigl(M^6 \Bigl(\int f\Bigr)^2
+ \Bigl(M^4 \int f^2\Bigr)^{1/2} K^{1/2}\Bigr).$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 9.2)][guth2024largevalues]. -/
public theorem affineIteration : AffineIteration := by
  intro c hc δ hδ
  refine ⟨1 / 2, by norm_num, fun A => ?_⟩
  set KA := 2 * π ^ 2 * (|A 1| + |A 3|) with hKA
  have hKA0 : 0 ≤ KA := by positivity
  obtain ⟨Cm, hCm0, hCm⟩ : ∃ Cm : ℝ, 0 ≤ Cm ∧ (δ < 3 → ∀ (T S K : ℝ) (M : ℕ) (f : ℝ → ℝ),
      AffineHyp c (1 / 2) A T S f → 1 ≤ M → (M : ℝ) < T ^ 5 →
      (∀ M₁ M₂ M₃ : ℕ, M₁ ≤ M → M₂ ≤ M → (M₃ : ℝ) ≤ 8 * c * M →
        affineIntegral (fun u => scaleSmoothing f T δ u) M₁ M₂ M₃ ≤ K) →
      ∀ M₁ M₂ M₃ : ℕ, 1 ≤ M₁ → 1 ≤ M₂ → 1 ≤ M₃ → M₁ ≤ M → M₂ ≤ M → M₃ ≤ M →
        affineIntegral f M₁ M₂ M₃ ≤ Cm * T ^ δ * ((M : ℝ) ^ 6 * (∫ u, f u) ^ 2 +
          Real.sqrt ((M : ℝ) ^ 4 * ∫ u, f u ^ 2) * Real.sqrt K)) := by
    by_cases hδ3 : δ < 3
    · obtain ⟨C, hC0, hC⟩ := main_case hc hδ hδ3 A
      exact ⟨C, hC0, fun _ => hC⟩
    · exact ⟨0, le_rfl, fun h => absurd h hδ3⟩
  set C1 := 1152 * (KA + 1) with hC1
  set C2 := 400 * (1 + c * (2 * KA * (KA + 1))) with hC2
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by
    have : 0 ≤ c := by linarith
    positivity
  refine ⟨C1 + C2 + Cm, fun T S K M f hT hM hcont hnn hsupp hle hatt hdec hK0 hK M₁ M₂ M₃
    h₁ h₂ h₃ => ?_⟩
  have h : AffineHyp c (1 / 2) A T S f := ⟨hT, hcont, hnn, hsupp, hle, hatt, hdec⟩
  have hT0 : 0 < T := by linarith
  set X := (M : ℝ) ^ 6 * (∫ u, f u) ^ 2 with hX
  set Z := ((M : ℝ) ^ 4 * ∫ u, f u ^ 2) ^ ((1 : ℝ) / 2) * K ^ ((1 : ℝ) / 2) with hZ
  have hX0 : 0 ≤ X := by positivity
  have hZ0 : 0 ≤ Z := by positivity
  have hTδ1 : 1 ≤ T ^ δ := Real.one_le_rpow hT hδ.le
  have hC : 0 ≤ C1 + C2 + Cm := by positivity
  have hRHS0 : 0 ≤ (C1 + C2 + Cm) * T ^ δ * (X + Z) := by positivity
  -- degenerate ranges
  rcases Nat.eq_zero_or_pos M₁ with hM₁0 | hM₁0
  · rw [hM₁0, affineIntegral_eq_zero_left]
    exact hRHS0
  rcases Nat.eq_zero_or_pos M₂ with hM₂0 | hM₂0
  · rw [hM₂0, affineIntegral_eq_zero_mid]
    exact hRHS0
  have hXZ : X ≤ X + Z := by linarith
  by_cases hδ3 : 3 ≤ δ
  · -- the trivial bound
    have hJ := h.trivial_case hM h₁ h₂ h₃
    have hT3 : T ^ 3 ≤ T ^ δ := by
      rw [show T ^ 3 = T ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
      exact Real.rpow_le_rpow_of_exponent_le hT (by push_cast; linarith)
    calc affineIntegral f M₁ M₂ M₃ ≤ C1 * T ^ 3 * X := hJ
      _ ≤ (C1 + C2 + Cm) * T ^ δ * (X + Z) := by
          gcongr
          linarith
  push Not at hδ3
  by_cases hMT : T ^ 5 ≤ (M : ℝ)
  · -- the bound by Riemann sums
    have hJ := h.large_case hc hM hMT h₁ h₂ h₃
    calc affineIntegral f M₁ M₂ M₃ ≤ C2 * X := hJ
      _ = C2 * 1 * X := by ring
      _ ≤ (C1 + C2 + Cm) * T ^ δ * (X + Z) := by
          gcongr
          linarith
  push Not at hMT
  -- the main case, with `M₃` replaced by `max M₃ 1`
  have hR : ∀ x, c < |x| → f x = 0 := by
    intro x hx
    by_contra hne
    have hm := hsupp x hne
    have hc0 : 0 < c := by linarith
    have hx0 : 0 < x := lt_of_lt_of_le (inv_pos.mpr hc0) hm.1
    rw [abs_of_pos hx0] at hx
    linarith [hm.2]
  have hmono := affineIntegral_mono hnn (fun x => le_rfl) hcont (by linarith : (0 : ℝ) ≤ c) hR
    M₁ M₂ (le_max_left M₃ 1)
  have hJ := hCm hδ3 T S K M f h hM hMT hK M₁ M₂ (max M₃ 1) hM₁0 hM₂0 (le_max_right _ _) h₁ h₂
    (max_le h₃ hM)
  have hsq : Real.sqrt ((M : ℝ) ^ 4 * ∫ u, f u ^ 2) * Real.sqrt K = Z := by
    rw [hZ, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rw [hsq] at hJ
  calc affineIntegral f M₁ M₂ M₃ ≤ affineIntegral f M₁ M₂ (max M₃ 1) := hmono
    _ ≤ Cm * T ^ δ * (X + Z) := hJ
    _ ≤ (C1 + C2 + Cm) * T ^ δ * (X + Z) := by
        gcongr
        linarith

/-- **Equidistribution over affine transformations.** Proposition 9.1 of Guth and Maynard in the
following form, in which the Fourier decay of $f$ is assumed with a single factor $T^{\theta}$,
for one $\theta > 0$ depending on $c$ and $\delta$, rather than with a factor
$T^{\varepsilon}$ for every $\varepsilon > 0$. For
every $c \ge 1$ and $\delta > 0$ there is $\theta > 0$ such that for all constants $A_j$ there
is $C$ with the following property: if $T \ge 1$, $M \ge 1$ is natural, and $f \ge 0$ is
continuous, vanishes outside $[1/c, c]$, has maximum $S$ and satisfies
$|\xi|^j |\hat f(\xi)| \le A_j T^{\theta} T^j S$ for all $j$ and $\xi$, then for all natural
$M_1, M_2, M_3 \le M$,
$$\int \Bigl(\sum_{M_1 < |m_1| \le 2M_1} \sum_{M_2 < m_2 \le 2M_2} \sum_{|m_3| \le M_3}
f\Bigl(\frac{m_1 u + m_3}{m_2}\Bigr)\Bigr)^2 du
\le C T^{\delta} \Bigl(M^6 \Bigl(\int f\Bigr)^2 + M^4 \int f^2\Bigr).$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 9.1)][guth2024largevalues]. -/
public theorem affineEquidistribution : AffineEquidistribution :=
  affineEquidistribution_of_affineIteration affineIteration

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
