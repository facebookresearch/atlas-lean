/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.HadamardProduct.PositiveRealPart

/-!
# Sign of the linear variation

For weights satisfying the adjacent difference identity and endpoint conditions,
the variation at a single point on the unit circle reduces to a weighted sum of
squares. With nonnegative square weights, closedness, additivity, and nonnegative
scaling extend the inequality to holomorphic functions on the open unit disk with
nonnegative real part there and value one at zero.
-/

noncomputable section

namespace MathlibExt.Analysis.Complex.HadamardProduct

local notation "cj" => starRingEnd ℂ
local notation "J" => Complex.wimanTaylorCoefficient
local notation "𝔻" => Metric.ball (0 : ℂ) 1

/-- Half of `p k` plus the convolution of the sequences `i a i` and `p` at index `k`. -/
@[expose] public def direction (a p : ℕ → ℂ) (k : ℕ) : ℂ :=
  p k / 2 + ∑ i ∈ Finset.range (k + 1), (i : ℂ) * a i * p (k - i)

private def gain (m : ℕ) (w τ : ℕ → ℝ) (a p : ℕ → ℂ) : ℝ :=
  ∑ k ∈ Finset.range m,
    (2 * (cj ((k + 1 : ℂ) * a (k + 1)) * direction a p (k + 1)).re * τ (k + 1) -
      (‖(k + 1 : ℂ) * a (k + 1)‖ ^ 2 - 1) * w (k + 1) * (p 0).re)

private lemma gain_closed (m : ℕ) (w τ : ℕ → ℝ) (a : ℕ → ℂ) :
    IsClosed {p | 0 ≤ gain m w τ a p} := by
  unfold gain direction
  exact isClosed_le continuous_const (by fun_prop)

private lemma gain_add (m : ℕ) (w τ : ℕ → ℝ) (a p q : ℕ → ℂ) :
    gain m w τ a (p + q) = gain m w τ a p + gain m w τ a q := by
  have h (k : ℕ) : direction a (p + q) k = direction a p k + direction a q k := by
    simp only [direction, Pi.add_apply, add_div, mul_add, Finset.sum_add_distrib]
    ring
  unfold gain
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h, mul_add, Complex.add_re, Pi.add_apply, Complex.add_re]
  ring

private lemma gain_smul (m : ℕ) (w τ : ℕ → ℝ) (a p : ℕ → ℂ) (c : ℝ) :
    gain m w τ a (c • p) = c * gain m w τ a p := by
  have h (k : ℕ) : direction a (c • p) k = c * direction a p k := by
    simp only [direction, Pi.smul_apply, Complex.real_smul, mul_add, Finset.mul_sum,
      mul_div_assoc']
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  unfold gain
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h, mul_left_comm (cj _) (c : ℂ), Pi.smul_apply, Complex.real_smul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private def phase (a : ℕ → ℂ) (ξ : ℂ) (i : ℕ) := (i : ℂ) * a i * ξ⁻¹ ^ i

private def partialValue (a : ℕ → ℂ) (ξ : ℂ) (k : ℕ) :=
  1 + 2 * ∑ i ∈ Finset.range (k + 1), phase a ξ i

private lemma phase_direction (a : ℕ → ℂ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) (k : ℕ) :
    direction a (kernelCoeffs ξ) (k + 1) =
      ξ ^ (k + 1) * (partialValue a ξ k + phase a ξ (k + 1)) := by
  have hn : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; norm_num)
  have h (i : ℕ) (hi : i ≤ k + 1) :
      ξ ^ (k + 1) * phase a ξ i = (i : ℂ) * a i * ξ ^ (k + 1 - i) := by
    rw [phase, mul_left_comm, inv_pow, pow_sub₀ _ hn hi]
  rw [direction, Finset.sum_range_succ, partialValue, mul_add, h _ le_rfl, mul_add, mul_one,
    mul_left_comm (ξ ^ _) 2, Finset.mul_sum, Finset.mul_sum]
  have hs : ∑ i ∈ Finset.range (k + 1), (i : ℂ) * a i * kernelCoeffs ξ (k + 1 - i) =
      ∑ i ∈ Finset.range (k + 1), 2 * (ξ ^ (k + 1) * phase a ξ i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hl := Finset.mem_range.mp hi
    rw [h i hl.le, kernelCoeffs, ite_eq_right (by omega)]
    ring
  rw [hs]
  simp [kernelCoeffs]
  ring

private lemma scalar_gain (a b : ℂ) (w t : ℝ) :
    2 * (cj a * (b + a)).re * t - (‖a‖ ^ 2 - 1) * w =
      w * ‖b + a‖ ^ 2 + ((t - w) * (‖b + 2 * a‖ ^ 2 - 1) / 2 -
        (t + w) * (‖b‖ ^ 2 - 1) / 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

private lemma kernel_gain (m : ℕ) (w τ : ℕ → ℝ) (a : ℕ → ℂ)
    (hw : w (m + 1) = 0) (ht : τ (m + 1) = 0)
    (hs : ∀ k < m, 0 ≤ w (k + 1) ∧ τ (k + 1) - τ (k + 2) = w (k + 1) + w (k + 2))
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) : 0 ≤ gain m w τ a (kernelCoeffs ξ) := by
  let b := partialValue a ξ
  let A := phase a ξ
  let B := fun i => (τ (i + 1) + w (i + 1)) * (‖b i‖ ^ 2 - 1) / 2
  have hB : ∑ i ∈ Finset.range m, (B (i + 1) - B i) = 0 := by
    rw [Finset.sum_range_sub]
    simp [B, b, partialValue, phase, ht, hw]
  rw [← hB]
  refine Finset.sum_le_sum fun k hk => ?_
  have hs' := hs k (Finset.mem_range.mp hk)
  have hb : b (k + 1) = b k + 2 * A (k + 1) := by
    unfold b partialValue A
    rw [Finset.sum_range_succ]
    ring
  have hn : ‖A (k + 1)‖ = ‖(k + 1 : ℂ) * a (k + 1)‖ := by
    simp [A, phase, hξ]
  have hc : cj ((k + 1 : ℂ) * a (k + 1)) * ξ ^ (k + 1) = cj (A (k + 1)) := by
    simp [A, phase, Complex.inv_eq_conj hξ]
  rw [phase_direction a hξ, ← mul_assoc (cj _), hc, ← hn,
    show kernelCoeffs ξ 0 = 1 by simp [kernelCoeffs], Complex.one_re, mul_one]
  change B (k + 1) - B k ≤
    2 * (cj (A (k + 1)) * (b k + A (k + 1))).re * τ (k + 1) -
      (‖A (k + 1)‖ ^ 2 - 1) * w (k + 1)
  rw [scalar_gain]
  have hdiff : τ (k + 1) - w (k + 1) = τ (k + 2) + w (k + 2) := by linarith [hs'.2]
  rw [hdiff, ← hb]
  exact le_add_of_nonneg_left (mul_nonneg hs'.1 (sq_nonneg _))

/-- For real weights `w, τ` vanishing at index `m+1` with `w k ≥ 0` and
`τ k - τ (k+1) = w k + w (k+1)` for `1 ≤ k ≤ m`, the displayed first variation
is nonnegative for arbitrary complex coefficients `a`. The driving sequence is the
Taylor sequence of a holomorphic function on the open unit disk with nonnegative
real part there and value one at zero. -/
public theorem linear_variation_nonneg (m : ℕ) (w τ : ℕ → ℝ) (a : ℕ → ℂ)
    (hw : w (m + 1) = 0) (ht : τ (m + 1) = 0)
    (hs : ∀ k < m, 0 ≤ w (k + 1) ∧ τ (k + 1) - τ (k + 2) = w (k + 1) + w (k + 2))
    {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p 𝔻) (hp₀ : p 0 = 1)
    (hpos : ∀ z ∈ 𝔻, 0 ≤ (p z).re) :
    0 ≤ ∑ k ∈ Finset.range m,
      (2 * (cj ((k + 1 : ℂ) * a (k + 1)) * direction a (J p) (k + 1)).re * τ (k + 1) -
        (‖(k + 1 : ℂ) * a (k + 1)‖ ^ 2 - 1) * w (k + 1)) := by
  suffices 0 ≤ gain m w τ a (J p) by simpa [gain, coeff_zero, hp₀] using this
  refine coeff_mem_of_nonneg_re hp hp₀ hpos (gain_closed m w τ a) ?_ ?_ ?_ ?_
  · simp [gain, direction]
  · intro x hx y hy
    rw [Set.mem_ofPred_eq, gain_add]
    exact add_nonneg hx hy
  · intro c hc x hx
    rw [Set.mem_ofPred_eq, gain_smul]
    exact mul_nonneg hc hx
  · exact fun _ h => kernel_gain m w τ a hw ht hs h

end MathlibExt.Analysis.Complex.HadamardProduct
