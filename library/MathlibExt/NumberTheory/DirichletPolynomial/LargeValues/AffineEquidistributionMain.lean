/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistributionFreq

/-!
# The pointwise bound for $|\hat g|^2$

This file combines the Poisson bound for the sums over $m_3$, the splitting of the frequencies into
those near $0$ and those near the non-zero integers, the divisor bound and Cauchy–Schwarz into one
pointwise bound for $|\hat g(\xi)|^2$, where $g$ is the smoothed sum of affine images of Lemma 9.2
of [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues].

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Filter Topology
open scoped ContDiff FourierTransform Real

-- Weighted Cauchy–Schwarz for finite sums.
private theorem sq_sum_mul_le {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, x i * y i) ^ 2 ≤ (∑ i ∈ s, x i) * ∑ i ∈ s, x i * y i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (x i))
    (fun i => Real.sqrt (x i) * y i)
  have e1 : ∑ i ∈ s, Real.sqrt (x i) * (Real.sqrt (x i) * y i) = ∑ i ∈ s, x i * y i :=
    Finset.sum_congr rfl fun i hi => by
      rw [← mul_assoc, Real.mul_self_sqrt (hx i hi)]
  have e2 : ∑ i ∈ s, Real.sqrt (x i) ^ 2 = ∑ i ∈ s, x i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hx i hi)
  have e3 : ∑ i ∈ s, (Real.sqrt (x i) * y i) ^ 2 = ∑ i ∈ s, x i * y i ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hx i hi)]
  rw [e1, e2, e3] at h
  exact h

namespace AffineHyp

variable {c θ T S : ℝ} {A : ℕ → ℝ} {f : ℝ → ℝ}

/-- **Pointwise bound for $|\hat g|^2$.** Let $C_P$ be the Poisson constant of exponent $k$ and
$C$ the divisor constant of exponent $\varepsilon$. For natural $M_1, M_2, M_3 \ge 1$, reals
$\tau, \Xi \ge 0$, $L$ and $\xi$, with $\Phi_0 = M_2 \frac{2M_2}{M_1 + 1} \int f$,
$R = 2M_1\tau/M_3$, $W_0 = (2R + 1) \cdot 2C(\Xi + R)^{\varepsilon} + (4M_1 + 1)(1 + \tau)^{-k}$,
$$|\hat g(\xi)|^2 \le 2C_P^2 M_3^2 \Bigl((4M_1 + 1)\Phi_0^2 \sum_{m_1} \chi(\xi/m_1)
+ \bigl(W_0 + (4M_1 + 1)\mathbf 1[|\xi| > \Xi]\bigr) \sum_{m_1}
\bigl(\mathbf 1[L \ge \tfrac12]\Omega(\xi/m_1) + \mathbf 1[|\xi/m_1| > L]\bigr)
|\Phi_{m_1}(\xi)|^2\Bigr).$$ -/
public theorem normSq_fourier_le (h : AffineHyp c θ A T S f) {k : ℕ} {CP ε C : ℝ}
    (hP : ∀ (L α : ℝ) (s : Finset ℤ), 1 ≤ L → (∀ m : ℤ, m ∉ s → symBump (m / L) = 0) →
      (1 + L * |α - round α|) ^ k *
        ‖∑ m ∈ s, (𝐞 (m * α) : ℂ) * (symBump (m / L) : ℂ)‖ ≤ CP * L)
    (hC : ∀ (ξ R : ℝ) (s : Finset ℤ), 0 ≤ R →
      (∀ m ∈ s, ∃ ℓ : ℤ, m * ℓ ≠ 0 ∧ |ξ - m * ℓ| ≤ R) →
      (s.card : ℝ) ≤ (2 * R + 1) * (2 * C * (|ξ| + R) ^ ε))
    (hCP0 : 0 ≤ CP) (hC0 : 0 ≤ C) (hε : 0 ≤ ε) {M₁ M₂ M₃ : ℕ} (hM₁ : 1 ≤ M₁) (hM₃ : 1 ≤ M₃)
    {τ Ξ : ℝ} (hτ : 0 ≤ τ)
    (hΞ : 0 ≤ Ξ) (L ξ : ℝ) :
    ‖𝓕 (fun u : ℝ => (smoothAffineSum f M₁ M₂ M₃ u : ℂ)) ξ‖ ^ 2 ≤
      2 * CP ^ 2 * (M₃ : ℝ) ^ 2 *
        ((4 * M₁ + 1) * (M₂ * (2 * M₂ / (M₁ + 1) * ∫ u, f u)) ^ 2 *
          (∑ m₁ ∈ (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁)).filter (fun m => (M₁ : ℤ) < |m|),
            chiFun M₃ k (ξ / m₁)) +
        ((2 * (2 * M₁ * τ / M₃) + 1) * (2 * C * (Ξ + 2 * M₁ * τ / M₃) ^ ε) +
            (4 * M₁ + 1) * ((1 + τ) ^ k)⁻¹ + (4 * M₁ + 1) * (if Ξ < |ξ| then 1 else 0)) *
          ∑ m₁ ∈ (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁)).filter (fun m => (M₁ : ℤ) < |m|),
            ((if 1 / 2 ≤ L then omegaFun L M₃ k (ξ / m₁) else 0) +
              (if L < |ξ / m₁| then 1 else 0)) * ‖phiSum f M₂ m₁ ξ‖ ^ 2) := by
  set I₁ := (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁)).filter (fun m => (M₁ : ℤ) < |m|) with hI₁
  have hM3 : (1 : ℝ) ≤ M₃ := by exact_mod_cast hM₃
  have hM30 : (0 : ℝ) < M₃ := by linarith
  set W₀ := (2 * (2 * M₁ * τ / M₃) + 1) * (2 * C * (Ξ + 2 * M₁ * τ / M₃) ^ ε) +
    (4 * M₁ + 1) * ((1 + τ) ^ k)⁻¹ with hW₀
  have hR0 : 0 ≤ 2 * M₁ * τ / M₃ := by positivity
  have hW₀0 : 0 ≤ W₀ := by positivity
  -- the Poisson bound for the sums over `m₃`
  have hP3 : ∀ α : ℝ, ‖∑ m₃ ∈ Finset.Icc (-(2 * M₃ : ℤ)) (2 * M₃),
      (𝐞 (m₃ * α) : ℂ) * (symBump (m₃ / M₃) : ℂ)‖ ≤ CP * M₃ * (chiFun M₃ k α +
        (if 1 / 2 < |α| then ((1 + M₃ * |α - round α|) ^ k)⁻¹ else 0)) := by
    intro α
    have h1 := hP M₃ α (Finset.Icc (-(2 * M₃ : ℤ)) (2 * M₃)) hM3 (fun m hm => by
      refine symBump_eq_zero ?_
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
      rw [abs_div, abs_of_pos hM30, le_div_iff₀ hM30]
      rcases hm with hm | hm
      · have : (m : ℝ) < -(2 * M₃) := by exact_mod_cast hm
        rw [abs_of_neg (by linarith)]
        linarith
      · have : (2 * M₃ : ℝ) < m := by exact_mod_cast hm
        rw [abs_of_pos (by linarith)]
        linarith)
    have hpos : 0 < (1 + M₃ * |α - round α|) ^ k := by positivity
    have h2 : ‖∑ m₃ ∈ Finset.Icc (-(2 * M₃ : ℤ)) (2 * M₃),
        (𝐞 (m₃ * α) : ℂ) * (symBump (m₃ / M₃) : ℂ)‖ ≤
        CP * M₃ * ((1 + M₃ * |α - round α|) ^ k)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
      exact h1
    exact h2.trans (mul_le_mul_of_nonneg_left (inv_pow_le_chi_add hM30.le k α) (by positivity))
  set a : ℤ → ℝ := fun m₁ => ‖phiSum f M₂ m₁ ξ‖ with ha
  set χv : ℤ → ℝ := fun m₁ => chiFun M₃ k (ξ / m₁) with hχv
  set w₁ : ℤ → ℝ := fun m₁ =>
    if 1 / 2 < |ξ / m₁| then ((1 + M₃ * |ξ / m₁ - round (ξ / m₁)|) ^ k)⁻¹ else 0 with hw₁
  have ha0 : ∀ m₁, 0 ≤ a m₁ := fun m₁ => norm_nonneg _
  have hχ0 : ∀ m₁, 0 ≤ χv m₁ := fun m₁ => chiFun_nonneg hM30.le _
  have hw0 : ∀ m₁, 0 ≤ w₁ m₁ := fun m₁ => by
    simp only [hw₁]
    split_ifs
    · positivity
    · exact le_rfl
  set X₀ := ∑ m₁ ∈ I₁, a m₁ * χv m₁ with hX₀
  set X₁ := ∑ m₁ ∈ I₁, a m₁ * w₁ m₁ with hX₁
  have hX₀0 : 0 ≤ X₀ := Finset.sum_nonneg fun m₁ _ => mul_nonneg (ha0 _) (hχ0 _)
  have hX₁0 : 0 ≤ X₁ := Finset.sum_nonneg fun m₁ _ => mul_nonneg (ha0 _) (hw0 _)
  have hg1 : ‖𝓕 (fun u : ℝ => (smoothAffineSum f M₁ M₂ M₃ u : ℂ)) ξ‖ ≤ CP * M₃ * (X₀ + X₁) := by
    refine (h.norm_fourier_smoothAffineSum_le M₁ M₂ M₃ ξ).trans ?_
    rw [hX₀, hX₁, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun m₁ _ => ?_
    have := hP3 (ξ / m₁)
    calc ‖∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), (((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) *
          𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ξ / m₁)‖ *
          ‖∑ m₃ ∈ Finset.Icc (-(2 * M₃ : ℤ)) (2 * M₃),
            (𝐞 (m₃ * (ξ / m₁)) : ℂ) * (symBump (m₃ / M₃) : ℂ)‖
        ≤ a m₁ * (CP * M₃ * (χv m₁ + w₁ m₁)) := mul_le_mul_of_nonneg_left this (ha0 _)
      _ = CP * M₃ * (a m₁ * χv m₁ + a m₁ * w₁ m₁) := by ring
  -- the frequencies near zero
  have hΦ : ∀ m₁ ∈ I₁, a m₁ ≤ M₂ * (2 * M₂ / (M₁ + 1) * ∫ u, f u) := fun m₁ hm₁ =>
    h.norm_phiSum_le (by
      have := (Finset.mem_filter.mp hm₁).2
      have : (M₁ : ℤ) + 1 ≤ |m₁| := by omega
      exact_mod_cast this) ξ
  have hX₀sq : X₀ ^ 2 ≤ (4 * M₁ + 1) * (M₂ * (2 * M₂ / (M₁ + 1) * ∫ u, f u)) ^ 2 *
      ∑ m₁ ∈ I₁, χv m₁ := by
    calc X₀ ^ 2 ≤ I₁.card * ∑ m₁ ∈ I₁, (a m₁ * χv m₁) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (4 * M₁ + 1) * ∑ m₁ ∈ I₁, (M₂ * (2 * M₂ / (M₁ + 1) * ∫ u, f u)) ^ 2 * χv m₁ := by
          refine mul_le_mul (card_dyadicShell_le M₁) (Finset.sum_le_sum fun m₁ hm₁ => ?_)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          have hχ1 : χv m₁ ≤ 1 := chiFun_le_one hM30.le _
          rw [mul_pow]
          have h1 : a m₁ ^ 2 ≤ (M₂ * (2 * M₂ / (M₁ + 1) * ∫ u, f u)) ^ 2 :=
            pow_le_pow_left₀ (ha0 _) (hΦ m₁ hm₁) 2
          have h2 : χv m₁ ^ 2 ≤ χv m₁ := by nlinarith [hχ0 m₁]
          exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      _ = (4 * M₁ + 1) * (M₂ * (2 * M₂ / (M₁ + 1) * ∫ u, f u)) ^ 2 * ∑ m₁ ∈ I₁, χv m₁ := by
          rw [← Finset.mul_sum, mul_assoc]
  -- the frequencies near the non-zero integers
  have hsumw : ∑ m₁ ∈ I₁, w₁ m₁ ≤ W₀ + (4 * M₁ + 1) * (if Ξ < |ξ| then 1 else 0) := by
    by_cases hξ : Ξ < |ξ|
    · rw [ite_eq_left hξ, mul_one]
      have : ∑ m₁ ∈ I₁, w₁ m₁ ≤ 4 * M₁ + 1 := by
        refine (Finset.sum_le_card_nsmul _ _ 1 fun m₁ _ => ?_).trans ?_
        · simp only [hw₁]
          split_ifs
          · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by
              have := abs_nonneg (ξ / m₁ - round (ξ / m₁)); nlinarith))
          · norm_num
        · rw [nsmul_eq_mul, mul_one]
          exact card_dyadicShell_le M₁
      linarith
    · rw [ite_eq_right hξ, mul_zero, add_zero]
      push Not at hξ
      refine (sum_near_le hC M₁ hM30 hτ k ξ).trans ?_
      rw [hW₀]
      gcongr
  have hw1a : ∑ m₁ ∈ I₁, w₁ m₁ * a m₁ ^ 2 ≤ ∑ m₁ ∈ I₁,
      ((if 1 / 2 ≤ L then omegaFun L M₃ k (ξ / m₁) else 0) +
        (if L < |ξ / m₁| then 1 else 0)) * a m₁ ^ 2 :=
    Finset.sum_le_sum fun m₁ _ =>
      mul_le_mul_of_nonneg_right (near_le_omega_add hM30.le k L (ξ / m₁)) (sq_nonneg _)
  have hX₁sq : X₁ ^ 2 ≤ (W₀ + (4 * M₁ + 1) * (if Ξ < |ξ| then 1 else 0)) * ∑ m₁ ∈ I₁,
      ((if 1 / 2 ≤ L then omegaFun L M₃ k (ξ / m₁) else 0) +
        (if L < |ξ / m₁| then 1 else 0)) * a m₁ ^ 2 := by
    have hcs := sq_sum_mul_le I₁ w₁ a fun m₁ _ => hw0 m₁
    have e : X₁ = ∑ m₁ ∈ I₁, w₁ m₁ * a m₁ := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e]
    refine hcs.trans (mul_le_mul hsumw hw1a
      (Finset.sum_nonneg fun m₁ _ => mul_nonneg (hw0 _) (sq_nonneg _)) ?_)
    have : (0 : ℝ) ≤ (if Ξ < |ξ| then 1 else 0) := by split_ifs <;> norm_num
    positivity
  calc ‖𝓕 (fun u : ℝ => (smoothAffineSum f M₁ M₂ M₃ u : ℂ)) ξ‖ ^ 2
      ≤ (CP * M₃ * (X₀ + X₁)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg1 2
    _ ≤ 2 * CP ^ 2 * (M₃ : ℝ) ^ 2 * (X₀ ^ 2 + X₁ ^ 2) := by
        nlinarith [sq_nonneg (X₀ - X₁), sq_nonneg (CP * M₃)]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (add_le_add hX₀sq hX₁sq) (by positivity)

end AffineHyp

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
