/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.StatementsAnalytic
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ExpSumMomentsAux
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ExpSumMomentsAuxSmooth
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ExpSumMomentsAuxFourier
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Moments of the exponential sum of a separated set

For a finite set $W$ of reals let $R_W(v) = \sum_{t \in W} |v|^{it}$. This file proves the
moment bounds of [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemmas 8.2–8.4)][guth2024largevalues]:

* the second moment $\int_{1/c}^{c} |R_W|^2 \le c |W| (1 + 4 (1 + \log |W|)/\delta)$ for a
  $\delta$-separated set $W$, and its consequence $\int_{1/c}^{c} |R_W|^2 \ll_{\varepsilon, c} |W|$
  for $T^{\varepsilon}$-separated sets in an interval of length $T$ (Lemma 8.2);
* the fourth moment $\int_{1/c}^{c} |R_W|^4 \le 48 c E(W) (1 + \log(2T + 1))$ for any finite set
  in an interval of length $T$, and the fourth moment of the smoothed sum
  $\int \tilde R^4 \le 16 H^2 \int_{1/8}^{8} |R_W|^4$ (Lemma 8.3);
* the Fourier decay $|\xi|^j |\hat f(\xi)| \ll_{\eta, j} T^{\eta} T^j \sup f$ of
  $f = \psi_1 \tilde R^2$ (Lemma 8.4).

The moments are expanded directly rather than through smooth majorants as in the paper:
$\int_{1/c}^{c} |\sum_a v^{i\lambda_a}|^2 \le \sum_{a, b} |\int_{1/c}^{c} v^{i(\lambda_a -
\lambda_b)} \, dv|$, where each integral is at most $c$ and at most $2c/|\lambda_a - \lambda_b|$.
For the second moment the off-diagonal sum is a harmonic sum controlled by separation; for the
fourth moment ($\lambda$ running over sums $t_1 + t_2$) the pairs with
$\lfloor |t_1 + t_2 - t_3 - t_4| \rfloor = k$ number at most $12 E(W)$, and the sum over
$k \le 2T$ of $1/(k + 1)$ is logarithmic.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory
open scoped FourierTransform Real

/-! ### The second moment -/

/-- **Second moment of the exponential sum of a separated set.** Let $\delta > 0$, $c \ge 1$
and let $W$ be a finite $\delta$-separated set of reals. Then
$$\int_{1/c}^{c} |R_W(v)|^2 \, dv \le c\, |W| \Bigl(1 + \frac{4 (1 + \log |W|)}{\delta}\Bigr).$$
The constant depends on $c$ only; for $\delta \le 1$ the right side is at most
$5 c\, |W| (1 + \log |W|)/\delta$. -/
public theorem integral_norm_sq_expSum_le {W : Finset ℝ} {δ c : ℝ} (hδ : 0 < δ) (hc : 1 ≤ c)
    (hW : Separated W δ) :
    ∫ v in c⁻¹..c, ‖expSum W v‖ ^ 2 ≤ c * W.card * (1 + 4 * (1 + Real.log W.card) / δ) := by
  have h : ∫ v in c⁻¹..c, ‖expSum W v‖ ^ 2 ≤
      ∑ a ∈ W, ∑ b ∈ W, ‖∫ v in c⁻¹..c, (v : ℂ) ^ (I * (a - b : ℝ))‖ :=
    integral_norm_sq_sum_cpow_le W (fun t => t) hc
  refine h.trans ?_
  have hrow : ∀ a ∈ W, ∑ b ∈ W, ‖∫ v in c⁻¹..c, (v : ℂ) ^ (I * (a - b : ℝ))‖ ≤
      c * (1 + 4 * (1 + Real.log W.card) / δ) := by
    intro a ha
    rw [← Finset.add_sum_erase W _ ha]
    have hdiag := norm_integral_cpow_le c (a - a) hc
    have hoff : ∑ b ∈ W.erase a, ‖∫ v in c⁻¹..c, (v : ℂ) ^ (I * (a - b : ℝ))‖ ≤
        2 * c * ∑ b ∈ W.erase a, |b - a|⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      have hne : a - b ≠ 0 := sub_ne_zero.2 (Finset.ne_of_mem_erase hb).symm
      have habs : 0 < |a - b| := abs_pos.2 hne
      have := abs_mul_norm_integral_cpow_le c (a - b) hc
      rw [abs_sub_comm b a, ← div_eq_mul_inv, le_div_iff₀ habs, mul_comm]
      exact this
    have hharm := sum_inv_abs_sub_le hδ hW ha
    have hc0 : 0 ≤ c := by linarith
    calc ‖∫ v in c⁻¹..c, (v : ℂ) ^ (I * (a - a : ℝ))‖ +
          ∑ b ∈ W.erase a, ‖∫ v in c⁻¹..c, (v : ℂ) ^ (I * (a - b : ℝ))‖
        ≤ c + 2 * c * (2 * (1 + Real.log W.card) / δ) := by
          refine add_le_add hdiag (hoff.trans ?_)
          exact mul_le_mul_of_nonneg_left hharm (by linarith)
      _ = c * (1 + 4 * (1 + Real.log W.card) / δ) := by ring
  calc ∑ a ∈ W, ∑ b ∈ W, ‖∫ v in c⁻¹..c, (v : ℂ) ^ (I * (a - b : ℝ))‖
      ≤ ∑ _a ∈ W, c * (1 + 4 * (1 + Real.log W.card) / δ) := Finset.sum_le_sum hrow
    _ = c * W.card * (1 + 4 * (1 + Real.log W.card) / δ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- **Second moment of $R$.** For every $\varepsilon > 0$ and
$c \ge 1$ there is $C$ such that for $T \ge 1$ and every finite $T^{\varepsilon}$-separated set
$W$ contained in an interval of length $T$, $\int_{1/c}^{c} |R_W(v)|^2 \, dv \le C |W|$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 8.2)][guth2024largevalues]. -/
public theorem expSumL2Bound : ExpSumL2Bound := by
  intro ε hε c hc
  refine ⟨c * (1 + 4 * (1 + 2 ^ ε / ε)), fun T T₀ W hT hW hsep => ?_⟩
  have hTε : 1 ≤ T ^ ε := Real.one_le_rpow hT hε.le
  have hδ : 0 < T ^ ε := by linarith
  refine (integral_norm_sq_expSum_le hδ hc hsep).trans ?_
  -- the number of points is at most `T + 1 ≤ 2T`
  have hcard : (W.card : ℝ) ≤ 2 * T := by
    have := card_le_of_separated (a := T₀) (b := T₀ + T) hδ (by linarith)
      (fun x hx => hW x hx) hsep
    have h2 : (T₀ + T - T₀) / T ^ ε ≤ T := by
      rw [add_sub_cancel_left, div_le_iff₀ hδ]
      nlinarith
    linarith
  have hlog : Real.log W.card ≤ 2 ^ ε * T ^ ε / ε := by
    have h1 : Real.log W.card ≤ Real.log (2 * T) := by
      rcases Nat.eq_zero_or_pos W.card with h0 | hpos
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by linarith)
      · exact Real.log_le_log (by exact_mod_cast hpos) hcard
    refine h1.trans ((Real.log_le_rpow_div (by linarith) hε).trans (le_of_eq ?_))
    rw [Real.mul_rpow (by norm_num) (by linarith)]
  have hkey : 4 * (1 + Real.log W.card) / T ^ ε ≤ 4 * (1 + 2 ^ ε / ε) := by
    rw [div_le_iff₀ hδ]
    have h2ε : 2 ^ ε * T ^ ε / ε = 2 ^ ε / ε * T ^ ε := by ring
    linarith
  have hc0 : 0 ≤ c * W.card := by positivity
  calc c * W.card * (1 + 4 * (1 + Real.log W.card) / T ^ ε)
      ≤ c * W.card * (1 + 4 * (1 + 2 ^ ε / ε)) := by gcongr
    _ = c * (1 + 4 * (1 + 2 ^ ε / ε)) * W.card := by ring

/-! ### The fourth moment -/

-- `R_W(v)² = ∑_{(t₁, t₂)} |v|^{i(t₁ + t₂)}` for `v ≠ 0`.
private theorem expSum_sq_eq (W : Finset ℝ) {v : ℝ} (hv : v ≠ 0) :
    expSum W v ^ 2 = ∑ p ∈ W ×ˢ W, ((|v| : ℝ) : ℂ) ^ (I * (p.1 + p.2 : ℝ)) := by
  have hx : ((|v| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.2 hv
  rw [sq, expSum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← cpow_add _ _ hx]
  congr 1
  push_cast
  ring

-- The kernel bound by the integer part of the frequency: `(⌊|μ|⌋₊ + 1) κ(μ) ≤ 4c`.
private theorem floor_add_one_mul_norm_integral_le (c μ : ℝ) (hc : 1 ≤ c) :
    ((⌊|μ|⌋₊ : ℝ) + 1) * ‖∫ v in c⁻¹..c, (v : ℂ) ^ (I * μ)‖ ≤ 4 * c := by
  have h1 := norm_integral_cpow_le c μ hc
  have h2 := abs_mul_norm_integral_cpow_le c μ hc
  have hk := Nat.floor_le (abs_nonneg μ)
  have hκ : 0 ≤ ‖∫ v in c⁻¹..c, (v : ℂ) ^ (I * μ)‖ := norm_nonneg _
  rcases Nat.eq_zero_or_pos ⌊|μ|⌋₊ with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_add, one_mul]
    linarith
  · have h1k : (1 : ℝ) ≤ ⌊|μ|⌋₊ := by exact_mod_cast hpos
    nlinarith [mul_nonneg (sub_nonneg.2 h1k) hκ, mul_nonneg (sub_nonneg.2 hk) hκ]

-- Pairs of pairs whose sum difference has a given integer part are counted by twice the
-- shifted energy.
private theorem card_floor_eq_le (W : Finset ℝ) (k : ℕ) :
    (((W ×ˢ W) ×ˢ (W ×ˢ W)).filter
      fun q => ⌊|q.1.1 + q.1.2 - (q.2.1 + q.2.2)|⌋₊ = k).card ≤ 12 * energy W := by
  have hsub : (((W ×ˢ W) ×ˢ (W ×ˢ W)).filter
      fun q => ⌊|q.1.1 + q.1.2 - (q.2.1 + q.2.2)|⌋₊ = k) ⊆
      (((W ×ˢ W) ×ˢ (W ×ˢ W)).filter fun q => |q.1.1 + q.1.2 - q.2.1 - q.2.2 - k| ≤ 1) ∪
      (((W ×ˢ W) ×ˢ (W ×ˢ W)).filter fun q => |q.1.1 + q.1.2 - q.2.1 - q.2.2 - (-k)| ≤ 1) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hq, hk⟩ := hq
    have h0 := Nat.floor_le (abs_nonneg (q.1.1 + q.1.2 - (q.2.1 + q.2.2)))
    have h1 := Nat.lt_floor_add_one |q.1.1 + q.1.2 - (q.2.1 + q.2.2)|
    rw [hk] at h0 h1
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_or_gt 0 (q.1.1 + q.1.2 - (q.2.1 + q.2.2)) with hp | hn
    · rw [abs_of_nonneg hp] at h0 h1
      left
      refine ⟨hq, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · rw [abs_of_neg hn] at h0 h1
      right
      refine ⟨hq, abs_le.2 ⟨by linarith, by linarith⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 6 * energy W + 6 * energy W :=
        add_le_add (card_shifted_energy_le W k) (card_shifted_energy_le W (-k))
    _ = 12 * energy W := by ring

/-- **Fourth moment of the exponential sum.** Let $c \ge 1$, $T \ge 0$ and let $W$ be a
finite set of reals contained in an interval of length $T$. Then
$$\int_{1/c}^{c} |R_W(v)|^4 \, dv \le 48\, c\, E(W)\, \bigl(1 + \log(2T + 1)\bigr).$$ -/
public theorem integral_norm_pow_four_expSum_le {W : Finset ℝ} {c T T₀ : ℝ} (hc : 1 ≤ c)
    (hT : 0 ≤ T) (hW : ∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) :
    ∫ v in c⁻¹..c, ‖expSum W v‖ ^ 4 ≤ 48 * c * energy W * (1 + Real.log (2 * T + 1)) := by
  have hc0 : 0 < c := by linarith
  have hci : c⁻¹ ≤ c := (inv_le_one_of_one_le₀ hc).trans hc
  set P := W ×ˢ W with hP
  set K := ⌊2 * T⌋₊ with hK
  set κ : ℝ → ℝ := fun μ => ‖∫ v in c⁻¹..c, (v : ℂ) ^ (I * μ)‖ with hκ
  set μ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q => q.1.1 + q.1.2 - (q.2.1 + q.2.2) with hμ
  -- expand the fourth power as a second moment over pairs
  have h1 : ∫ v in c⁻¹..c, ‖expSum W v‖ ^ 4 =
      ∫ v in c⁻¹..c, ‖∑ p ∈ P, ((|v| : ℝ) : ℂ) ^ (I * (p.1 + p.2 : ℝ))‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hci] at hv
    have hv0 : v ≠ 0 := ((inv_pos.2 hc0).trans_le hv.1).ne'
    rw [← expSum_sq_eq W hv0, norm_pow, ← pow_mul]
  have h2 : ∫ v in c⁻¹..c, ‖∑ p ∈ P, ((|v| : ℝ) : ℂ) ^ (I * (p.1 + p.2 : ℝ))‖ ^ 2 ≤
      ∑ q ∈ P ×ˢ P, κ (μ q) := by
    refine (integral_norm_sq_sum_cpow_le P (fun p => p.1 + p.2) hc).trans (le_of_eq ?_)
    exact (Finset.sum_product P P (fun q => κ (μ q))).symm
  -- every frequency has integer part at most `K`
  have hmaps : ∀ q ∈ P ×ˢ P, ⌊|μ q|⌋₊ ∈ Finset.range (K + 1) := by
    intro q hq
    simp only [hP, Finset.mem_product] at hq
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hq
    have b1 := hW _ a1
    have b2 := hW _ a2
    have b3 := hW _ a3
    have b4 := hW _ a4
    simp only [Set.mem_Icc] at b1 b2 b3 b4
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.floor_le_floor (abs_le.2 ⟨?_, ?_⟩) <;> simp only [hμ] <;> linarith
  have hpt : ∀ q ∈ P ×ˢ P, κ (μ q) ≤ 4 * c / ((⌊|μ q|⌋₊ : ℝ) + 1) := fun q _ => by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact floor_add_one_mul_norm_integral_le c (μ q) hc
  have h3 : ∑ q ∈ P ×ˢ P, κ (μ q) ≤
      ∑ k ∈ Finset.range (K + 1), (12 * energy W : ℝ) * (4 * c / ((k : ℝ) + 1)) := by
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.1 hq).2],
      Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast card_floor_eq_le W k
  have h4 : ∑ k ∈ Finset.range (K + 1), (12 * energy W : ℝ) * (4 * c / ((k : ℝ) + 1)) =
      48 * c * energy W * (harmonic (K + 1) : ℝ) := by
    rw [← Finset.mul_sum]
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add,
      Nat.cast_one, Rat.cast_add, Rat.cast_one]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h5 : (harmonic (K + 1) : ℝ) ≤ 1 + Real.log (2 * T + 1) := by
    refine (harmonic_le_one_add_log (K + 1)).trans ?_
    gcongr
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 2 * T by linarith)]
  rw [h1]
  refine h2.trans (h3.trans (le_of_eq_of_le h4 ?_))
  exact mul_le_mul_of_nonneg_left h5 (by positivity)

-- `1 + log(2T + 1) ≤ (1 + 3^η/η) T^η` for `T ≥ 1`.
private theorem one_add_log_le_rpow {T η : ℝ} (hT : 1 ≤ T) (hη : 0 < η) :
    1 + Real.log (2 * T + 1) ≤ (1 + 3 ^ η / η) * T ^ η := by
  have h1 : 1 ≤ T ^ η := Real.one_le_rpow hT hη.le
  have h2 : Real.log (2 * T + 1) ≤ Real.log (3 * T) :=
    Real.log_le_log (by linarith) (by linarith)
  have h3 : Real.log (3 * T) ≤ (3 * T) ^ η / η := Real.log_le_rpow_div (by linarith) hη
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h3
  have h4 : (3 : ℝ) ^ η * T ^ η / η = 3 ^ η / η * T ^ η := by ring
  nlinarith

/-- **Fourth moments of $R$ and $\tilde R$.** For every $\eta > 0$
and $c \ge 1$ there is $C$ such that for $T, B \ge 1$ and every $1$-separated finite set $W$
contained in an interval of length $T$, $\int_{1/c}^{c} |R_W(v)|^4 \, dv \le C T^{\eta} E(W)$
and $\int_{\mathbb R} \tilde R(u)^4 \, du \le C T^{3\eta} E(W)$, where $\tilde R$ is the
smoothed exponential sum of width $T^{\eta}$ and scale $B$. The proof does not use the
separation hypothesis.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 8.3)][guth2024largevalues]. -/
public theorem expSumL4Bound : ExpSumL4Bound := by
  intro η hη c hc
  refine ⟨6144 * c * (1 + 3 ^ η / η), fun T B T₀ W hT hB hW _ => ?_⟩
  have hK := one_add_log_le_rpow hT hη
  have hE : 0 ≤ (energy W : ℝ) := Nat.cast_nonneg _
  have hTη : 0 < T ^ η := by positivity
  have hL : 0 ≤ 1 + 3 ^ η / η := by positivity
  have h4 : ∀ c' : ℝ, 1 ≤ c' → ∫ v in c'⁻¹..c', ‖expSum W v‖ ^ 4 ≤
      48 * c' * (1 + 3 ^ η / η) * T ^ η * energy W := by
    intro c' hc'
    refine (integral_norm_pow_four_expSum_le hc' (by linarith) hW).trans ?_
    have := mul_le_mul_of_nonneg_left hK (show 0 ≤ 48 * c' * energy W by positivity)
    linarith
  constructor
  · refine (h4 c hc).trans ?_
    have : 0 ≤ c * (1 + 3 ^ η / η) * T ^ η * energy W := by positivity
    nlinarith
  · refine (integral_smoothedExpSum_pow_four_le W hTη (by linarith)).trans ?_
    have h8 := h4 8 (by norm_num)
    rw [show (8 : ℝ)⁻¹ = 1 / 8 by norm_num] at h8
    have hT3 : T ^ (3 * η) = (T ^ η) ^ 2 * T ^ η := by
      rw [mul_comm, Real.rpow_mul (by linarith)]
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [hT3]
    have hT2 : 0 ≤ (T ^ η) ^ 2 := by positivity
    calc 16 * (T ^ η) ^ 2 * ∫ v in (1 / 8 : ℝ)..8, ‖expSum W v‖ ^ 4
        ≤ 16 * (T ^ η) ^ 2 * (48 * 8 * (1 + 3 ^ η / η) * T ^ η * energy W) := by gcongr
      _ = 6144 * 1 * (1 + 3 ^ η / η) * ((T ^ η) ^ 2 * T ^ η) * energy W := by ring
      _ ≤ 6144 * c * (1 + 3 ^ η / η) * ((T ^ η) ^ 2 * T ^ η) * energy W := by gcongr

/-! ### Fourier decay of the smoothed square -/

/-- **Fourier decay of smoothings of $|R|^2$.** For every $\eta > 0$
and natural $j$ there is $C$ such that for $1 \le B \le T$, every finite set $W$ contained in
an interval of length $T$, every upper bound $S$ of $f(u) = \psi_1(u) \tilde R(u)^2$ ($\psi_1$
the bump equal to $1$ on $[1/16, 16]$, $\tilde R$ the smoothed exponential sum of width
$T^{\eta}$ and scale $B$) and every real $\xi$, $|\xi|^j |\hat f(\xi)| \le C T^{\eta} T^j S$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 8.4)][guth2024largevalues]. -/
public theorem smoothedExpSumFourierDecay : SmoothedExpSumFourierDecay := by
  intro η hη j
  obtain ⟨Q, hQ0, hQ⟩ := exists_fourier_decay_localizedSq j
  refine ⟨32 + 64 * Q, fun T B T₀ S ξ W hT hB hBT hW hS => ?_⟩
  have hH : 1 ≤ T ^ η := Real.one_le_rpow hT hη.le
  have hT0 : 0 < T := by linarith
  have hB0 : 0 < B := by linarith
  have hS0 : 0 ≤ S := (mul_nonneg (radialBump_nonneg _ _ _) (sq_nonneg _)).trans (hS 0)
  set F := 𝓕 (fun u : ℝ =>
    ((radialBump (1 / 16) 16 u * smoothedExpSum W (T ^ η) B u ^ 2 : ℝ) : ℂ)) ξ with hFdef
  have hF0 : 0 ≤ ‖F‖ := norm_nonneg _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h := norm_fourier_localizedSq_le W (T ^ η) B S ξ hS
    rw [pow_zero, pow_zero, one_mul, mul_one]
    have hQS : 0 ≤ 64 * Q * T ^ η * S := by positivity
    nlinarith
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    -- the value at one controls `|W|²`
    have hone : radialBump (1 / 16) 16 1 = 1 :=
      radialBump_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hlow := smoothedExpSum_one_sq_ge hT hW hH hB0 hBT
    have h1 := hS 1
    rw [hone, one_mul] at h1
    have hWS : B * (W.card : ℝ) ^ 2 ≤ 2 * T * S := by
      have := hlow.trans h1
      rwa [div_le_iff₀ (by positivity), mul_comm S] at this
    have hdec := hQ W (T ^ η) B ξ hH hB
    have hxi : |ξ| ^ (n + 1) ≤ (2 * π * |ξ|) ^ (n + 1) := by
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
      have : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
      nlinarith [abs_nonneg ξ]
    have hBn : B ^ n ≤ T ^ n := pow_le_pow_left₀ hB0.le hBT n
    have hW2 : 0 ≤ (W.card : ℝ) ^ 2 := by positivity
    calc |ξ| ^ (n + 1) * ‖F‖ ≤ (2 * π * |ξ|) ^ (n + 1) * ‖F‖ :=
          mul_le_mul_of_nonneg_right hxi hF0
      _ ≤ 32 * Q * T ^ η * B ^ (n + 1) * (W.card : ℝ) ^ 2 := hdec
      _ = 32 * Q * T ^ η * B ^ n * (B * (W.card : ℝ) ^ 2) := by ring
      _ ≤ 32 * Q * T ^ η * T ^ n * (2 * T * S) := by gcongr
      _ = 64 * Q * T ^ η * T ^ (n + 1) * S := by ring
      _ ≤ (32 + 64 * Q) * T ^ η * T ^ (n + 1) * S := by
          have : 0 ≤ T ^ η * T ^ (n + 1) * S := by positivity
          nlinarith

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
