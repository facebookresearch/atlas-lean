/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistributionQ
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistributionCount

/-!
# Pointwise bounds in the frequency variable

This file collects the pointwise estimates in the frequency variable $\xi$ used to bound
$\int |\hat g|^2$ in the proof of Lemma 9.2 of [Guth and Maynard, *New large value estimates for
Dirichlet polynomials*][guth2024largevalues]. Write $\|\alpha\|$ for the distance from $\alpha$ to
the nearest integer.

* $(1 + M_3\|\alpha\|)^{-k} \le \chi(\alpha) + \mathbf 1[|\alpha| > 1/2] (1 + M_3\|\alpha\|)^{-k}$:
  the frequencies near $0$ and near the non-zero integers;
* the divisor bound controls $\sum_{m_1} \mathbf 1[|\xi/m_1| > 1/2]
  (1 + M_3\|\xi/m_1\|)^{-k}$, since $\xi$ is then close to $m_1 \ell$ with $\ell \ne 0$;
* near the non-zero integers $|\zeta| \le L$ the weight $\Omega$ majorizes
  $(1 + M_3\|\zeta\|)^{-k}$;
* the rapid decay of $\hat f$ makes the sums $\sum_{m_2} \frac{m_2}{|m_1|}
  \hat f(\frac{m_2\xi}{m_1})$ negligible for large $|\xi|$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Filter Topology
open scoped ContDiff FourierTransform Real

/-- **Distance to the nearest integer near zero.** If $|\alpha| \le 1/2$ then
$|\alpha| \le |\alpha - \mathrm{round}(\alpha)|$. -/
public theorem abs_le_abs_sub_round {α : ℝ} (hα : |α| ≤ 1 / 2) : |α| ≤ |α - round α| := by
  rcases eq_or_ne (round α) 0 with h | h
  · rw [h]
    simp
  · have h1 : (1 : ℝ) ≤ |((round α : ℤ) : ℝ)| := by
      have : 1 ≤ |round α| := Int.one_le_abs h
      exact_mod_cast this
    have := abs_sub_abs_le_abs_sub ((round α : ℤ) : ℝ) α
    rw [abs_sub_comm] at this
    linarith

/-- **Splitting the Poisson weight.** For $M_3 \ge 0$, $k$ and real $\alpha$,
$(1 + M_3\|\alpha\|)^{-k} \le \chi(\alpha) + \mathbf 1[|\alpha| > 1/2]
(1 + M_3\|\alpha\|)^{-k}$. -/
public theorem inv_pow_le_chi_add {M₃ : ℝ} (hM : 0 ≤ M₃) (k : ℕ) (α : ℝ) :
    ((1 + M₃ * |α - round α|) ^ k)⁻¹ ≤ chiFun M₃ k α +
      (if 1 / 2 < |α| then ((1 + M₃ * |α - round α|) ^ k)⁻¹ else 0) := by
  have h0 : 0 ≤ ((1 + M₃ * |α - round α|) ^ k)⁻¹ := by positivity
  split_ifs with h
  · linarith [chiFun_nonneg (k := k) hM α]
  · push Not at h
    rw [add_zero, chiFun]
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ k)
    have := abs_le_abs_sub_round h
    nlinarith

/-- **The weight $\Omega$ near the non-zero integers.** For $M_3 \ge 0$ and real $L$, $\zeta$,
$\mathbf 1[|\zeta| > 1/2] (1 + M_3\|\zeta\|)^{-k} \le \mathbf 1[L \ge 1/2]\, \Omega(\zeta)
+ \mathbf 1[|\zeta| > L]$. -/
public theorem near_le_omega_add {M₃ : ℝ} (hM : 0 ≤ M₃) (k : ℕ) (L ζ : ℝ) :
    (if 1 / 2 < |ζ| then ((1 + M₃ * |ζ - round ζ|) ^ k)⁻¹ else 0) ≤
      (if 1 / 2 ≤ L then omegaFun L M₃ k ζ else 0) + (if L < |ζ| then 1 else 0) := by
  have hΩ : 0 ≤ (if 1 / 2 ≤ L then omegaFun L M₃ k ζ else 0) := by
    split_ifs
    · exact omegaFun_nonneg hM ζ
    · exact le_rfl
  have hle1 : ((1 + M₃ * |ζ - round ζ|) ^ k)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by have := abs_nonneg (ζ - round ζ); nlinarith))
  by_cases h1 : 1 / 2 < |ζ|
  · rw [ite_eq_left h1]
    by_cases h2 : L < |ζ|
    · rw [ite_eq_left h2]
      linarith
    · push Not at h2
      have hL : 1 / 2 ≤ L := by linarith
      rw [ite_eq_left hL, ite_eq_right (not_lt.mpr h2), add_zero]
      -- the term `ℓ = round ζ` of `Ω`
      set ℓ := round ζ with hℓ
      have hℓabs : |(ℓ : ℝ)| ≤ 2 * L := by
        have := abs_sub_round ζ
        have h3 := abs_sub_abs_le_abs_sub (ℓ : ℝ) ζ
        rw [abs_sub_comm (ℓ : ℝ) ζ] at h3
        linarith
      have hmem : ℓ ∈ Finset.Icc (-⌈4 * L⌉) ⌈4 * L⌉ := by
        have h4 : |(ℓ : ℝ)| ≤ (⌈4 * L⌉ : ℝ) := by linarith [Int.le_ceil (4 * L)]
        have h5 : |ℓ| ≤ ⌈4 * L⌉ := by exact_mod_cast h4
        rw [Finset.mem_Icc]
        exact abs_le.mp h5
      have hβ : symBump (ℓ / (2 * L)) = 1 := by
        refine symBump_eq_one ?_
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * L), div_le_one (by linarith)]
        exact hℓabs
      have := Finset.single_le_sum (f := fun ℓ' : ℤ => symBump (ℓ' / (2 * L)) *
        chiFun M₃ k (ζ - ℓ')) (fun ℓ' _ => mul_nonneg (symBump_nonneg _) (chiFun_nonneg hM _))
        hmem
      simp only [hβ, one_mul] at this
      unfold omegaFun
      refine le_trans ?_ this
      rw [chiFun]
  · rw [ite_eq_right h1]
    have : (0 : ℝ) ≤ (if L < |ζ| then 1 else 0) := by split_ifs <;> norm_num
    linarith

/-- **Divisor bound for the weights near the non-zero integers.** Let $C$ be the constant of the
divisor count for an exponent $\varepsilon > 0$. For natural $M_1$, reals $M_3 > 0$, $\tau \ge 0$,
$\xi$ and $k$, with $R = 2M_1\tau/M_3$,
$$\sum_{M_1 < |m_1| \le 2M_1} \mathbf 1\Bigl[\Bigl|\frac{\xi}{m_1}\Bigr| > \frac12\Bigr]
\Bigl(1 + M_3\Bigl\|\frac{\xi}{m_1}\Bigr\|\Bigr)^{-k}
\le (2R + 1) \cdot 2C (|\xi| + R)^{\varepsilon} + (4M_1 + 1)(1 + \tau)^{-k}.$$ -/
public theorem sum_near_le {ε C : ℝ}
    (hC : ∀ (ξ R : ℝ) (s : Finset ℤ), 0 ≤ R →
      (∀ m ∈ s, ∃ ℓ : ℤ, m * ℓ ≠ 0 ∧ |ξ - m * ℓ| ≤ R) →
      (s.card : ℝ) ≤ (2 * R + 1) * (2 * C * (|ξ| + R) ^ ε))
    (M₁ : ℕ) {M₃ τ : ℝ} (hM : 0 < M₃) (hτ : 0 ≤ τ) (k : ℕ) (ξ : ℝ) :
    ∑ m₁ ∈ (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁)).filter (fun m => (M₁ : ℤ) < |m|),
      (if 1 / 2 < |ξ / m₁| then ((1 + M₃ * |ξ / m₁ - round (ξ / m₁)|) ^ k)⁻¹ else 0) ≤
      (2 * (2 * M₁ * τ / M₃) + 1) * (2 * C * (|ξ| + 2 * M₁ * τ / M₃) ^ ε) +
        (4 * M₁ + 1) * ((1 + τ) ^ k)⁻¹ := by
  classical
  set I₁ := (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁)).filter (fun m => (M₁ : ℤ) < |m|) with hI₁
  set w : ℤ → ℝ := fun m₁ =>
    if 1 / 2 < |ξ / m₁| then ((1 + M₃ * |ξ / m₁ - round (ξ / m₁)|) ^ k)⁻¹ else 0 with hw
  set R := 2 * M₁ * τ / M₃ with hR
  have hR0 : 0 ≤ R := by positivity
  set near : ℤ → Prop := fun m₁ => 1 / 2 < |ξ / m₁| ∧ |ξ / m₁ - round (ξ / m₁)| ≤ τ / M₃
  have hw1 : ∀ m₁, w m₁ ≤ 1 := by
    intro m₁
    simp only [hw]
    split_ifs
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by
        have := abs_nonneg (ξ / m₁ - round (ξ / m₁)); nlinarith))
    · norm_num
  have hwfar : ∀ m₁, ¬ near m₁ → w m₁ ≤ ((1 + τ) ^ k)⁻¹ := by
    intro m₁ hn
    simp only [hw]
    split_ifs with h
    · have h2 : τ / M₃ < |ξ / m₁ - round (ξ / m₁)| := by
        by_contra h3
        push Not at h3
        exact hn ⟨h, h3⟩
      refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ k)
      have : τ = M₃ * (τ / M₃) := by field_simp
      nlinarith
    · positivity
  rw [← Finset.sum_filter_add_sum_filter_not I₁ near]
  have hnear : ∑ m₁ ∈ I₁.filter near, w m₁ ≤ (2 * R + 1) * (2 * C * (|ξ| + R) ^ ε) := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun m₁ _ => hw1 m₁).trans ?_
    rw [nsmul_eq_mul, mul_one]
    refine hC ξ R _ hR0 fun m₁ hm₁ => ?_
    rw [Finset.mem_filter] at hm₁
    obtain ⟨hmI, h1, h2⟩ := hm₁
    have hm0 : (m₁ : ℝ) ≠ 0 := by
      have := (mem_dyadicShell hmI).1
      intro h0
      rw [h0, abs_zero] at this
      linarith [Nat.cast_nonneg (α := ℝ) M₁]
    refine ⟨round (ξ / m₁), ?_, ?_⟩
    · refine mul_ne_zero (by exact_mod_cast hm0) fun h0 => ?_
      have : |ξ / m₁| ≤ 1 / 2 := by
        have := abs_sub_round (ξ / m₁)
        rwa [h0, Int.cast_zero, sub_zero] at this
      linarith
    · have hm2 : |(m₁ : ℝ)| ≤ 2 * M₁ := (mem_dyadicShell hmI).2
      have e : ξ - m₁ * round (ξ / m₁) = m₁ * (ξ / m₁ - round (ξ / m₁)) := by
        field_simp
      rw [e, abs_mul]
      calc |(m₁ : ℝ)| * |ξ / m₁ - round (ξ / m₁)| ≤ (2 * M₁) * (τ / M₃) :=
            mul_le_mul hm2 h2 (abs_nonneg _) (by positivity)
        _ = R := by rw [hR]; ring
  have hfar : ∑ m₁ ∈ I₁.filter (fun m => ¬ near m), w m₁ ≤ (4 * M₁ + 1) * ((1 + τ) ^ k)⁻¹ := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun m₁ hm => hwfar m₁
      (Finset.mem_filter.mp hm).2).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : ((I₁.filter fun m => ¬ near m).card : ℝ) ≤ I₁.card := by
      exact_mod_cast Finset.card_filter_le _ _
    exact h1.trans (card_dyadicShell_le M₁)
  linarith


/-- **Tails of the frequency sums.** Under the hypotheses on $f$, for natural $M_2 \ge 1$, an
integer $m_1 \ne 0$, natural $j$ and reals $0 < Y \le |\xi|$, with
$D = |A_{j+1}| T^{\theta} T^{j+1} S$,
$$\Bigl|\sum_{M_2 < m_2 \le 2M_2} \frac{m_2}{|m_1|} \hat f\Bigl(\frac{m_2\xi}{m_1}\Bigr)\Bigr|^2
(Y^2 + \xi^2) \le 2 M_2^2 D^2 \Bigl(\frac{|m_1|}{M_2 Y}\Bigr)^{2j}.$$ -/
public theorem AffineHyp.normSq_phi_tail_le {c θ T S : ℝ} {A : ℕ → ℝ} {f : ℝ → ℝ}
    (h : AffineHyp c θ A T S f) {M₂ : ℕ} (hM₂ : 1 ≤ M₂) {m₁ : ℤ} (hm₁ : m₁ ≠ 0) (j : ℕ)
    {Y ξ : ℝ} (hY : 0 < Y) (hξ : Y ≤ |ξ|) :
    ‖∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), (((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) *
        𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ξ / m₁)‖ ^ 2 * (Y ^ 2 + ξ ^ 2) ≤
      2 * (M₂ : ℝ) ^ 2 * (|A (j + 1)| * T ^ θ * T ^ (j + 1) * S) ^ 2 *
        (|(m₁ : ℝ)| / (M₂ * Y)) ^ (2 * j) := by
  have hT : 0 < T := by linarith [h.one_le]
  set D := |A (j + 1)| * T ^ θ * T ^ (j + 1) * S with hD
  have hD0 : 0 ≤ D := by
    have := h.sup_nonneg
    have := Real.rpow_pos_of_pos hT θ
    positivity
  have hm1 : 0 < |(m₁ : ℝ)| := abs_pos.mpr (by exact_mod_cast hm₁)
  have hM2 : (0 : ℝ) < M₂ := by exact_mod_cast hM₂
  have hξ0 : 0 < |ξ| := hY.trans_le hξ
  set s := ‖∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), (((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) *
      𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ξ / m₁)‖ with hs
  -- the bound for each term
  have hterm : ∀ m₂ ∈ Finset.Ioc M₂ (2 * M₂), ‖(((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) *
      𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ξ / m₁)‖ * |ξ| ^ (j + 1) ≤ D * (|(m₁ : ℝ)| / M₂) ^ j := by
    intro m₂ hm₂
    rw [Finset.mem_Ioc] at hm₂
    have hm2 : (M₂ : ℝ) ≤ m₂ := by exact_mod_cast hm₂.1.le
    have hm20 : (0 : ℝ) < m₂ := hM2.trans_le hm2
    have hdec := h.decay (j + 1) (m₂ * ξ / m₁)
    have hdec' : |(m₂ : ℝ) * ξ / m₁| ^ (j + 1) *
        ‖𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ξ / m₁)‖ ≤ D := by
      refine hdec.trans ?_
      rw [hD]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_abs_self _) (Real.rpow_pos_of_pos hT θ).le) (pow_nonneg hT.le _)) h.sup_nonneg
    have hy : |(m₂ : ℝ) * ξ / m₁| = m₂ / |(m₁ : ℝ)| * |ξ| := by
      rw [abs_div, abs_mul, Nat.abs_cast]
      ring
    rw [hy] at hdec'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have e : (m₂ : ℝ) / |(m₁ : ℝ)| * ‖𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ξ / m₁)‖ *
        |ξ| ^ (j + 1) = (m₂ / |(m₁ : ℝ)| * |ξ|) ^ (j + 1) *
          ‖𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ξ / m₁)‖ * (|(m₁ : ℝ)| / m₂) ^ j := by
      set a := (m₂ : ℝ) / |(m₁ : ℝ)| with ha
      have ha0 : a ≠ 0 := by positivity
      have hinv : |(m₁ : ℝ)| / m₂ = a⁻¹ := by rw [ha, inv_div]
      rw [hinv, mul_pow, inv_pow, pow_succ a]
      field_simp
    rw [e]
    calc (m₂ / |(m₁ : ℝ)| * |ξ|) ^ (j + 1) * ‖𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ξ / m₁)‖ *
          (|(m₁ : ℝ)| / m₂) ^ j ≤ D * (|(m₁ : ℝ)| / m₂) ^ j :=
          mul_le_mul_of_nonneg_right hdec' (by positivity)
      _ ≤ D * (|(m₁ : ℝ)| / M₂) ^ j := by
          gcongr
  have hc2 : ((Finset.Ioc M₂ (2 * M₂)).card : ℝ) = M₂ := by
    rw [Nat.card_Ioc]
    push_cast [show 2 * M₂ - M₂ = M₂ by omega]
    rfl
  have hsum : s * |ξ| ^ (j + 1) ≤ M₂ * (D * (|(m₁ : ℝ)| / M₂) ^ j) := by
    calc s * |ξ| ^ (j + 1) ≤ (∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), ‖(((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) *
          𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ξ / m₁)‖) * |ξ| ^ (j + 1) :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
      _ = ∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), ‖(((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) *
          𝓕 (fun u : ℝ => (f u : ℂ)) (m₂ * ξ / m₁)‖ * |ξ| ^ (j + 1) := Finset.sum_mul _ _ _
      _ ≤ ∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), D * (|(m₁ : ℝ)| / M₂) ^ j := Finset.sum_le_sum hterm
      _ = M₂ * (D * (|(m₁ : ℝ)| / M₂) ^ j) := by rw [Finset.sum_const, nsmul_eq_mul, hc2]
  have hs0 : 0 ≤ s := norm_nonneg _
  set B := (M₂ : ℝ) * (D * (|(m₁ : ℝ)| / M₂) ^ j) with hB
  have hB0 : 0 ≤ B := by positivity
  have hsq : s ^ 2 * |ξ| ^ (2 * j + 2) ≤ B ^ 2 := by
    have e : s ^ 2 * |ξ| ^ (2 * j + 2) = (s * |ξ| ^ (j + 1)) ^ 2 := by ring
    rw [e]
    exact pow_le_pow_left₀ (by positivity) hsum 2
  have hYj : Y ^ (2 * j) ≤ |ξ| ^ (2 * j) := pow_le_pow_left₀ hY.le hξ _
  have hYξ : Y ^ 2 + ξ ^ 2 ≤ 2 * |ξ| ^ 2 := by
    have : Y ^ 2 ≤ |ξ| ^ 2 := pow_le_pow_left₀ hY.le hξ 2
    rw [sq_abs] at this ⊢
    linarith
  have key : s ^ 2 * (Y ^ 2 + ξ ^ 2) * Y ^ (2 * j) ≤ 2 * B ^ 2 := by
    calc s ^ 2 * (Y ^ 2 + ξ ^ 2) * Y ^ (2 * j) ≤ s ^ 2 * (2 * |ξ| ^ 2) * |ξ| ^ (2 * j) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hYξ (by positivity)) hYj (by positivity)
            (by positivity)
      _ = 2 * (s ^ 2 * |ξ| ^ (2 * j + 2)) := by ring
      _ ≤ 2 * B ^ 2 := by linarith
  have hYp : 0 < Y ^ (2 * j) := by positivity
  have e2 : 2 * (M₂ : ℝ) ^ 2 * D ^ 2 * (|(m₁ : ℝ)| / (M₂ * Y)) ^ (2 * j) =
      2 * B ^ 2 / Y ^ (2 * j) := by
    rw [hB, pow_mul, pow_mul, div_pow, mul_pow, div_pow, mul_pow, mul_pow, mul_pow, div_pow]
    field_simp
    ring
  rw [e2, le_div_iff₀ hYp]
  exact key

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
