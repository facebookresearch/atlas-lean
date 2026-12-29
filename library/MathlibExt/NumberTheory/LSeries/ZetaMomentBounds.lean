/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import MathlibExt.NumberTheory.LSeries.InvRiemannZetaGrowth
import MathlibExt.NumberTheory.LSeries.LogPowerLoss
import MathlibExt.NumberTheory.ShiftedZetaMoments.LocalRegular
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Zeta estimates for a line to the left of the critical line

Write `s = 1/2 - δ + it` for real `δ,t`. For each `0 < δ ≤ 1/4` there is a real `R ≥ 0`
such that `‖ζ(s)‖ ≤ R |t|^δ ‖ζ(1-s)‖` for all `|t| ≥ 1`.

Assume the Riemann hypothesis, `0 < δ ≤ 1/8`, and natural `d,a` with `δd = 1/2`.
Then there are real `C,K ≥ 0` and `0 ≤ θ < 1` such that for all real `t,Y` with
`4 ≤ |t| ≤ Y/2`, the square of `‖ζ(s)‖^d ‖ζ(2s)⁻¹‖^a` is at most
`C |t| exp(K (log Y)^θ)`.
-/

open Complex Set Filter

namespace MetaMathlibExt

/-- Under RH, the entire regularization `(s-1)ζ(s)` has no zeros to the right of the
critical line, including at the removed pole. -/
public theorem riemannZeta₁_ne_zero_of_riemannHypothesis (hRH : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) : riemannZeta₁ s ≠ 0 := by
  by_cases h : s = 1
  · simp [h]
  intro hz
  have hz' : riemannZeta s = 0 := by rw [riemannZeta_eq_inv_sub_mul h, hz, mul_zero]
  exact MathlibExt.NumberTheory.ShiftedZetaMoments.zeta_ne_zero hRH hs h hz'

private lemma reflect_bound {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, s.re = 1 / 2 - δ → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * |s.im| ^ δ * ‖riemannZeta (1 - s)‖ := by
  obtain ⟨C, hC⟩ := norm_Gamma_mul_cos_le hδ.le (by linarith)
  refine ⟨2 * |C|, by positivity, fun s hs ht => ?_⟩
  let w := 1 - s
  have hw : w.re = 1 / 2 + δ := by simp [w, hs]; ring
  have hn (n : ℕ) : w ≠ -n := by
    intro h
    rw [h, neg_re, natCast_re] at hw
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hw₁ : w ≠ 1 := by intro h; rw [h, one_re] at hw; linarith
  have hf := riemannZeta_one_sub hn hw₁
  rw [show 1 - w = s by dsimp [w]; ring] at hf
  have hbase : ‖2 * (2 * Real.pi : ℂ) ^ (-w)‖ ≤ 2 := by
    rw [norm_mul, Complex.norm_two,
      show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re, hw]
    have hp := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three] :
      1 ≤ 2 * Real.pi) (by linarith : -(1 / 2 + δ) ≤ 0)
    linarith
  have hΓ : ‖Gamma w * cos (Real.pi * w / 2)‖ ≤ |C| * |s.im| ^ δ := by
    have he : ((1 / 2 + δ : ℝ) : ℂ) + ((-s.im : ℝ) : ℂ) * I = w := by
      rw [← hw, show -s.im = w.im by simp [w], re_add_im]
    have h := hC (-s.im) (by rwa [abs_neg])
    rw [he, abs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  rw [hf, mul_assoc _ (Gamma w), norm_mul, norm_mul, mul_assoc 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hbase hΓ (norm_nonneg _) zero_le_two)
    (norm_nonneg _)

private lemma right_bound (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 4) :
    ∃ K θ : ℝ, 0 ≤ K ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ z : ℂ, 1 / 2 + δ ≤ z.re → z.re ≤ 1 → 4 ≤ |z.im| →
        ‖riemannZeta z‖ ≤ Real.exp (K * Real.log |z.im| ^ θ) ∧
        ‖(riemannZeta z)⁻¹‖ ≤ Real.exp (K * Real.log |z.im| ^ θ) := by
  obtain ⟨K, a, ha, h⟩ := norm_riemannZeta_le_exp hRH hδ hδ₁
  refine ⟨|K|, max a 0, abs_nonneg _, le_max_right _ _, max_lt ha zero_lt_one,
    fun z h₁ h₂ ht => ?_⟩
  have h' := h z.re z.im h₁ h₂ ht
  rw [re_add_im] at h'
  have hl : 1 ≤ Real.log |z.im| := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have he : Real.exp (K * Real.log |z.im| ^ a) ≤ Real.exp (|K| * Real.log |z.im| ^ max a 0) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hl (le_max_left _ _))
      (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
  exact ⟨h'.1.trans he, h'.2.trans he⟩

/-- Assume the Riemann hypothesis. Fix real `0 < δ ≤ 1/8` and natural `d,a` with `δd = 1/2`.
There are real `C,K ≥ 0` and `0 ≤ θ < 1` such that for every complex `s` and real `Y`
with `Re s = 1/2 - δ` and `4 ≤ |Im s| ≤ Y/2`,
`(‖ζ(s)‖^d ‖ζ(2s)⁻¹‖^a)² ≤ C |Im s| exp(K (log Y)^θ)`. -/
public theorem exists_zeta_moment_left_bound (hRH : RiemannHypothesis) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 8) (d a : ℕ) (hd : δ * d = 1 / 2) :
    ∃ C K θ : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ (s : ℂ) (Y : ℝ), s.re = 1 / 2 - δ → 4 ≤ |s.im| → 2 * |s.im| ≤ Y →
        (‖riemannZeta s‖ ^ d * ‖(riemannZeta (2 * s))⁻¹‖ ^ a) ^ 2 ≤
          C * |s.im| * Real.exp (K * Real.log Y ^ θ) := by
  obtain ⟨K, θ, hk, hθ, hθ₁, hr⟩ := right_bound hRH hδ (by linarith)
  obtain ⟨C, hc, hf⟩ := reflect_bound hδ (by linarith)
  refine ⟨(C ^ d) ^ 2, 2 * (d + (a : ℝ)) * K, θ, by positivity, by positivity, hθ, hθ₁,
    fun s Y hs ht hY => ?_⟩
  let E := Real.exp (K * Real.log Y ^ θ)
  have hE {t : ℝ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ Y) : Real.exp (K * Real.log t ^ θ) ≤ E := by
    dsimp [E]
    have hl := Real.log_nonneg ht₁
    have ht₀ := zero_lt_one.trans_le ht₁
    gcongr
  have hr₁ := (hr (1 - s) (by simp [hs]; linarith) (by simp [hs]; linarith)
    (by simpa using ht)).1
  have hr₂ := (hr (2 * s) (by simp [hs]; linarith) (by simp [hs]; linarith)
    (by simp [abs_mul]; linarith)).2
  simp only [sub_im, one_im, zero_sub, abs_neg] at hr₁
  have h₂ : |(2 * s).im| = 2 * |s.im| := by simp [abs_mul]
  rw [h₂] at hr₂
  have hζ := (hf s hs (by linarith)).trans (mul_le_mul_of_nonneg_left
    (hr₁.trans (hE (by linarith) (by linarith))) (by positivity))
  have hinv := hr₂.trans (hE (by linarith) hY)
  have ht₀ : 0 < |s.im| := by linarith
  calc
    _ ≤ ((C * |s.im| ^ δ * E) ^ d * E ^ a) ^ 2 := by gcongr
    _ = (C ^ d) ^ 2 * |s.im| * (E ^ d * E ^ a) ^ 2 := by
      have hpow : ((|s.im| ^ δ) ^ d) ^ 2 = |s.im| := by
        rw [← Real.rpow_mul_natCast ht₀.le, hd, ← Real.rpow_mul_natCast ht₀.le]
        norm_num
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hpow]
      ring
    _ = _ := by
      dsimp only [E]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]
      push_cast
      congr 2
      ring

/-- Assume the Riemann hypothesis. For every real `c` and natural `d,a` there are a real
constant `C ≥ 0`, a real exponent `A`, and a real threshold `U` such that
`‖ζ(s)‖^d ‖ζ(2s)⁻¹‖^a ≤ C |Im s|^A` for all complex `s` with `3/8 ≤ Re s ≤ c` and
`|Im s| ≥ U`. -/
public theorem exists_zeta_moment_strip_bound (hRH : RiemannHypothesis) (c : ℝ) (d a : ℕ) :
    ∃ C A U : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 3 / 8 ≤ s.re → s.re ≤ c → U ≤ |s.im| →
      ‖riemannZeta s‖ ^ d * ‖(riemannZeta (2 * s))⁻¹‖ ^ a ≤ C * |s.im| ^ A := by
  obtain ⟨C, A, hC, _, hζ⟩ := exists_norm_riemannZeta_le_rpow (by norm_num : (0 : ℝ) < 3 / 8) c
  obtain ⟨D, B, hD, _, hinv⟩ := exists_norm_inv_riemannZeta_le_rpow (2 * c)
  obtain ⟨K, θ, _, _, hθ, hr⟩ := right_bound hRH (δ := 1 / 4) (by norm_num) le_rfl
  obtain ⟨U, hU⟩ := eventually_atTop.1
    (Perron.eventually_exp_log_rpow_le hθ (r := 1) one_pos K one_pos)
  let B' := max B 1
  let D' := (D + 1) * 2 ^ B'
  have hd : 0 ≤ D' := by unfold D'; positivity
  refine ⟨C ^ d * D' ^ a, A * d + B' * a, max U 4, by positivity, fun s hs hc ht => ?_⟩
  obtain ⟨htu, ht₄⟩ := max_le_iff.mp ht
  have ht₀ : 0 < |s.im| := by linarith
  have h₂ : |(2 * s).im| = 2 * |s.im| := by simp [abs_mul]
  have hr' : ‖(riemannZeta (2 * s))⁻¹‖ ≤ D' * |s.im| ^ B' := by
    dsimp only [D']
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) ht₀.le]
    have ht₁ : 1 ≤ 2 * |s.im| := by linarith
    rcases le_total 1 (2 * s).re with h | h
    · have hi := hinv (2 * s) h (by simpa using mul_le_mul_of_nonneg_left hc zero_le_two)
        (by rw [h₂]; linarith)
      rw [h₂] at hi
      exact hi.trans (mul_le_mul (by linarith)
        (Real.rpow_le_rpow_of_exponent_le ht₁ (le_max_left _ _)) (by positivity) (by positivity))
    · have hi := (hr (2 * s) (by simp; linarith) h (by rw [h₂]; linarith)).2
      rw [h₂] at hi
      have hK := hU (2 * |s.im|) (by linarith)
      rw [Real.rpow_one] at hK
      refine (hi.trans hK).trans (le_trans ?_
        (le_mul_of_one_le_left (by positivity) (by linarith)))
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht₁ (le_max_right B 1)
  calc
    _ ≤ (C * |s.im| ^ A) ^ d * (D' * |s.im| ^ B') ^ a := by
      gcongr
      exact hζ s hs hc (by linarith)
    _ = _ := by
      rw [Real.rpow_add ht₀, Real.rpow_mul_natCast ht₀.le, Real.rpow_mul_natCast ht₀.le,
        mul_pow, mul_pow]
      ring

end MetaMathlibExt
