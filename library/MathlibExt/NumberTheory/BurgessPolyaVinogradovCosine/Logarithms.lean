/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BurgessPolyaVinogradovCosine.Reciprocal
public import MathlibExt.NumberTheory.BurgessPolyaVinogradovCosine.Series
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.InformationTheory.IProjection

/-!
# Logarithms of zeta along the harmonics

Suppose the mean of `|cos x - k|` over `[0, 2π]` is `1 - k`. For `0 < b ≤ 0.01` and
real `t`, the series with terms `weight b n * |cos (t * log n) - k|` has a finite sum.
We bound it by subtracting a common offset from the logarithms of the zeta norms,
using that the nonconstant cosine coefficients sum to zero.
-/

open Real MetaMathlibExt.ZetaTruncation
open Complex (I)

namespace MetaMathlibExt.AbsoluteCosine

private theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x ≤ log y + x / y - 1 := by
  have h := MathlibExt.InformationTheory.IProjection.mul_log_sub_mul_log_le hy.le hx
  apply le_of_mul_le_mul_left _ hy
  rw [mul_sub, mul_add, mul_div_cancel₀ _ hy.ne']
  linarith

private theorem constants : log (1 + 2 / 1.09) ≤ 1.05 ∧ log (1 + 4 / 1.09) ≤ 1.55 ∧
    log 50 ≤ 3.92 ∧ log 24 ≤ 3.2 ∧ log (10 / 9) ≤ 0.12 := by
  have h50 : log 50 = log 2 + 2 * log 5 := by
    rw [show (50 : ℝ) = 2 * 5 ^ 2 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have h24 : log 24 = log 3 + 3 * log 2 := by
    rw [show (24 : ℝ) = 3 * 2 ^ 3 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9,
    tangent (x := 1 + 2 / 1.09) (y := 3) (by norm_num) (by norm_num),
    tangent (x := 1 + 4 / 1.09) (y := 5) (by norm_num) (by norm_num),
    log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)]

private theorem shift_log {D y j c r : ℝ} (hD : 1.09 ≤ D) (hy : 0 ≤ y)
    (hj : 2 ≤ j) (hc : log (1 + j / 1.09) ≤ c) (hr : 0 ≤ r) (hr' : 1 ≤ r * (D + 2)) :
    log (D + y + j) ≤ log D + c + r * y := by
  have hd : 0 < D := by linarith
  have hl : 0 < D + j := by linarith
  have h1 : log (D + j) - log D ≤ c := by
    rw [← log_div hl.ne' hd.ne']
    refine (log_le_log (by positivity) ?_).trans hc
    rw [div_le_iff₀ hd]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hD (by linarith : 0 ≤ j)]
  have h2 : (D + y + j) / (D + j) ≤ 1 + r * y := by
    rw [div_le_iff₀ hl]
    have hh : 1 ≤ r * (D + j) := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hh hy]
  linarith [tangent (by linarith : 0 < D + y + j) hl]

private noncomputable def Z (b t : ℝ) := log ‖riemannZeta (↑(1 + b : ℝ) + t * I)‖

private theorem D_min (t : ℝ) : 1.09 ≤ log (|t| + 3) := by
  linarith [log_three_gt_d9, log_le_log (by norm_num : (0 : ℝ) < 3)
    (by linarith [abs_nonneg t] : 3 ≤ |t| + 3)]

private theorem high {b t n r : ℝ} (hb : 0 < b) (hb' : b ≤ 0.01) (hn : 1 ≤ n)
    (ht : 0.9 ≤ |n * t|) (hr : 0 ≤ r) (hr' : 1 ≤ r * (log (|t| + 3) + 2)) :
    -(3 * log (log (|t| + 3)) + 7.07 + 3 * r * log n) ≤ Z b (n * t) ∧
      Z b (n * t) ≤ log (log (|t| + 3)) + 1.55 + r * log n := by
  let s := (↑(1 + b : ℝ) : ℂ) + ↑(n * t) * I
  have hs : s.re = 1 + b := by simp [s]
  have hi : s.im = n * t := by simp [s]
  have hz := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (s := s) (by linarith))
  have hd := D_min t
  have hx := D_min (n * t)
  have hn' : 0 < n := by linarith
  have hle : log (|n * t| + 3) ≤ log (|t| + 3) + log n := by
    rw [← log_mul (by positivity) hn'.ne', abs_mul, abs_of_pos hn']
    exact log_le_log (by positivity) (by linarith)
  obtain ⟨hc, hc', h50, _⟩ := constants
  have hh (j : ℝ) (hj : 2 ≤ j) (c : ℝ) (hc : log (1 + j / 1.09) ≤ c) :
      log (log (|n * t| + 3) + j) ≤ log (log (|t| + 3)) + c + r * log n :=
    (log_le_log (by linarith) (add_le_add_left hle j)).trans
      (shift_log hd (log_nonneg hn) hj hc hr hr')
  constructor
  · have hp : 0 < log (|n * t| + 3) + 2 := by linarith
    have h := log_le_log (by positivity) (lower hb hb' ht)
    rw [log_div (by norm_num) (by positivity), log_one, log_mul (by norm_num) (by positivity),
      log_pow, Nat.cast_ofNat] at h
    unfold Z
    linarith [hh 2 le_rfl _ hc]
  · have h := away (s := s) (by linarith) (by linarith) (by rwa [hi])
    rw [hi] at h
    exact (log_le_log hz h).trans (hh 4 (by norm_num) _ hc')

private theorem low {b t n : ℝ} (hb : 0 < b) (hb' : b ≤ 0.01) (hn : 1 ≤ n)
    (ht : |n * t| ≤ 0.9) :
    -(3.2 + log n) ≤ Z b (n * t) + log (max b |t|) ∧
      Z b (n * t) + log (max b |t|) ≤ 1.55 := by
  let s := (↑(1 + b : ℝ) : ℂ) + ↑(n * t) * I
  let m := max b |t|
  have hm : 0 < m := hb.trans_le (le_max_left _ _)
  have hn' : 0 < n := by linarith
  have hs : s.re = 1 + b := by simp [s]
  have hi : s.im = n * t := by simp [s]
  have hr : (s - 1).re = b := by rw [Complex.sub_re, hs, Complex.one_re]; ring
  have him : |(s - 1).im| = n * |t| := by simp [hi, abs_mul, abs_of_pos hn']
  have hz := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (s := s) (by linarith))
  obtain ⟨ha, hc⟩ := near (s := s) (by linarith) (by linarith) (by rwa [hi])
  have h1 : m ≤ ‖s - 1‖ := by
    apply max_le
    · exact hr ▸ Complex.re_le_norm (s - 1)
    · exact (le_mul_of_one_le_left (abs_nonneg t) hn).trans (him ▸ Complex.abs_im_le_norm (s - 1))
  have h2 : ‖s - 1‖ ≤ 2 * n * m := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [hr, him, abs_of_pos hb]
    have hbm : b ≤ m := le_max_left _ _
    have htm : |t| ≤ m := le_max_right _ _
    nlinarith
  change -(3.2 + log n) ≤ log ‖riemannZeta s‖ + log m ∧ log ‖riemannZeta s‖ + log m ≤ 1.55
  rw [← log_mul hz.ne' hm.ne']
  constructor
  · have h3 : 1 / (24 * n) ≤ ‖riemannZeta s‖ * m := by
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left h2 hz.le]
    apply le_trans _ (log_le_log (by positivity) h3)
    rw [log_div (by norm_num) (by positivity), log_one, log_mul (by norm_num) hn'.ne']
    linarith [constants.2.2.2.1]
  · exact (log_le_log (by positivity) ((mul_le_mul_of_nonneg_left h1 hz.le).trans hc)).trans
      (by linarith [log_three_lt_d9])

private theorem high_rate {t : ℝ} (ht : 0.9 ≤ |t|) : 1 ≤ 0.30 * (log (|t| + 3) + 2) := by
  have hh := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3.9)
  rw [log_div (by norm_num) (by norm_num), log_four_eq] at hh
  linarith [log_two_gt_d9, log_le_log (by norm_num : (0 : ℝ) < 3.9)
    (by linarith : 3.9 ≤ |t| + 3)]

private theorem small_rate {b t n : ℝ} (hb : 0 < b) (hb' : b ≤ 0.01) (hn : 1 ≤ n)
    (ht : |t| ≤ 0.9) :
    -(3 * log (log (|t| + 3)) + 7.07 + 0.12 + 2 * log n) ≤ Z b (n * t) + log (max b |t|) ∧
      Z b (n * t) + log (max b |t|) ≤ log (log (|t| + 3)) + 1.55 + 0.12 + 2 * log n := by
  have hl := log_nonneg (show 1 ≤ log (|t| + 3) by linarith [D_min t])
  have hln := log_nonneg hn
  rcases le_total |n * t| 0.9 with h | h
  · obtain ⟨ha, hc⟩ := low hb hb' hn h
    constructor <;> linarith
  have hn' : 0 < n := by linarith
  have hm : 0 < max b |t| := hb.trans_le (le_max_left _ _)
  have hmax : log (max b |t|) ≤ 0 := log_nonpos hm.le (max_le (by linarith) (by linarith))
  have hmin : -(0.12 + log n) ≤ log (max b |t|) := by
    rw [abs_mul, abs_of_pos hn'] at h
    have hp : 1 ≤ 10 / 9 * n * max b |t| := by
      linarith [mul_le_mul_of_nonneg_left (le_max_right b |t|) hn'.le]
    have he := log_nonneg hp
    rw [log_mul (by positivity) hm.ne', log_mul (by norm_num) hn'.ne'] at he
    linarith [constants.2.2.2.2]
  obtain ⟨ha, hc⟩ := high hb hb' hn h (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by linarith [D_min t])
  constructor <;> linarith

private theorem signed_bound {a u l z : ℝ} (h : l - u ≤ z ∧ z ≤ l + u) :
    a * z ≤ a * l + |a| * u := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    linarith [mul_le_mul_of_nonneg_left h.2 ha]
  · rw [abs_of_nonpos ha]
    linarith [mul_le_mul_of_nonpos_left h.1 ha]

private theorem sum_bound (c f : ℕ → ℝ) (a l r v : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hc : HasSum c 0) (hs : Summable (fun j => |c j|)) (hm : (∑' j, |c j|) ≤ 1.18)
    (hw : Summable (fun j => |c j| * log ↑(j + 1)))
    (ht : (∑' j, |c j| * log ↑(j + 1)) ≤ 1.11) (hf : Summable (fun j => c j * f j))
    (hle : ∀ j, c j * f j ≤ c j * l + |c j| * (a + r * log ↑(j + 1)) -
      (if j = 0 then v else 0)) :
    (∑' j, c j * f j) ≤ 1.18 * a + r * 1.11 - v := by
  have h := (((hc.mul_right l).add (hs.hasSum.mul_right a)).add
    (hw.hasSum.mul_left r)).sub (hasSum_ite_eq (0 : ℕ) v)
  have h' := (h.sub hf.hasSum).nonneg fun j => by
    apply sub_nonneg.mpr
    linarith [hle j]
  linarith [mul_le_mul_of_nonneg_right hm ha, mul_le_mul_of_nonneg_left ht hr]

private theorem log_bound {b : ℝ} (hb : 0 < b) (hb' : b ≤ 0.01) (t : ℝ)
    (c : ℕ → ℝ) (hc : HasSum c 0) (h0 : 0.39 ≤ -c 0)
    (hs : Summable (fun j => |c j|)) (hm : (∑' j, |c j|) ≤ 1.18)
    (hw : Summable (fun j => |c j| * log ↑(j + 1)))
    (ht : (∑' j, |c j| * log ↑(j + 1)) ≤ 1.11)
    (hf : Summable (fun j : ℕ => c j * Z b (↑(j + 1) * t))) :
    (∑' j : ℕ, c j * Z b (↑(j + 1) * t)) ≤ 2.36 * log (log (|t| + 3)) + 6.085 := by
  let D := log (log (|t| + 3))
  have hD : 0 ≤ D := log_nonneg (by linarith [D_min t])
  have hn (j : ℕ) : (1 : ℝ) ≤ ↑(j + 1) := by exact_mod_cast Nat.succ_pos j
  rcases le_total 0.9 |t| with h | h
  · refine (sum_bound c _ (2 * D + 4.31) (-D - 2.76) 0.9 0 (by positivity) (by norm_num)
      hc hs hm hw ht hf ?_).trans (by unfold D; linarith)
    intro j
    simp only [ite_self, sub_zero]
    have hu : 0.9 ≤ |↑(j + 1) * t| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact h.trans (le_mul_of_one_le_left (abs_nonneg t) (hn j))
    obtain ⟨h1, h2⟩ := high hb hb' (hn j) hu (by norm_num) (high_rate h)
    apply signed_bound
    unfold D
    constructor <;> linarith [log_natCast_nonneg (j + 1)]
  · refine (sum_bound c _ (2 * D + 4.31 + 0.12) (-D - 2.76 - log (max b |t|)) 2 1.48
      (by positivity) (by norm_num) hc hs hm hw ht hf ?_).trans (by unfold D; linarith)
    intro j
    by_cases hj : j = 0
    · subst j
      have ha := (low hb hb' (n := 1) le_rfl (t := t) (by simpa)).1
      simp only [zero_add, Nat.cast_one, one_mul, log_one, ite_true, abs_of_nonpos
        (show c 0 ≤ 0 by linarith)] at ha ⊢
      have hl := mul_le_mul_of_nonpos_left ha (show c 0 ≤ 0 by linarith)
      nlinarith
    rw [ite_eq_right hj, sub_zero]
    apply signed_bound
    obtain ⟨h1, h2⟩ := small_rate hb hb' (hn j) h
    unfold D
    constructor <;> linarith

private theorem switch (c w : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (F G : ℕ → ℝ)
    (hc : Summable (fun j => |c j|)) (hw : Summable w) (hw' : ∀ i, 0 ≤ w i)
    (h : ∀ j n, |f j n| ≤ 1)
    (hF : ∀ j, HasSum (fun n => w n * f j n) (F j))
    (hG : ∀ n, HasSum (fun j => c j * f j n) (G n)) :
    ∃ S, HasSum (fun j => c j * F j) S ∧ HasSum (fun n => w n * G n) S := by
  let a (p : ℕ × ℕ) := c p.1 * (w p.2 * f p.1 p.2)
  have ha : Summable a := by
    refine Summable.of_norm_bounded (hc.mul_of_nonneg hw (fun i => abs_nonneg _) hw') ?_
    intro p
    change ‖c p.1 * (w p.2 * f p.1 p.2)‖ ≤ |c p.1| * w p.2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw' _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hw' _) (h _ _)) (abs_nonneg _)
  refine ⟨∑' p, a p, ha.hasSum.prod_fiberwise (fun j => (hF j).mul_left (c j)), ?_⟩
  have he : HasSum (fun p : ℕ × ℕ => a (p.2, p.1)) (∑' p, a p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr ha.hasSum
  refine he.prod_fiberwise fun n => ((hG n).mul_left (w n)).congr_fun fun j => ?_
  exact mul_left_comm _ _ _

/-- Suppose the mean of `|cos x - k|` over `[0, 2π]` is `1 - k`. For `0 < b ≤ 0.01` and
any real `t`, the prime-power series with terms `weight b n * |cos (t * log n) - k|` converges
and its sum is at most `(1 - k) * log ‖ζ(1 + b)‖ + 2.36 * log (log (|t| + 3)) + 6.085`. -/
public theorem smoothed {k b : ℝ}
    (hk : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |cos t - k| = 1 - k)
    (hb : 0 < b) (hb' : b ≤ 0.01) (t : ℝ) :
    ∃ M : ℝ, HasSum (fun n : ℕ => weight b n * |cos (t * log n) - k|) M ∧
      M ≤ (1 - k) * log ‖riemannZeta (↑(1 + b : ℝ))‖ + 2.36 * log (log (|t| + 3)) + 6.085 := by
  obtain ⟨c, hcos, hc, h0, _, hs, hm, hw, ht⟩ := expansion hk
  have hw0 : HasSum (weight b) (log ‖riemannZeta (↑(1 + b : ℝ))‖) := by
    simpa using log_series hb 0
  obtain ⟨S, h1, h2⟩ := switch c (weight b)
    (fun j n => cos (↑(j + 1) * t * log n)) (fun j => Z b (↑(j + 1) * t))
    (fun n => |cos (t * log n) - k| - (1 - k)) hs hw0.summable (weight_nonneg b)
    (fun _ _ => abs_cos_le_one _) (fun j => log_series hb _) (fun n => by
      simpa only [mul_assoc] using hcos (t * log n))
  have hu := log_bound hb hb' t c hc h0 hs hm hw ht h1.summable
  rw [h1.tsum_eq] at hu
  refine ⟨(1 - k) * log ‖riemannZeta (↑(1 + b : ℝ))‖ + S,
    ((hw0.mul_left (1 - k)).add h2).congr_fun ?_, by linarith only [hu]⟩
  intro n
  ring

end MetaMathlibExt.AbsoluteCosine
