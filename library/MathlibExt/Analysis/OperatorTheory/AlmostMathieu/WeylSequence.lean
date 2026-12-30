/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Continued fractions with coefficients in a half-plane

For a sequence `w : ℕ → ℂ` with `Im (w j) ≥ ε > 0` the continued fraction
`-1 / (w 0 - 1 / (w 1 - 1 / (w 2 - ⋯)))` converges to a point of the upper half-plane. This is
the Weyl function of a half-line discrete Schrödinger operator, with
`w j = z - v (j + 1)`.
-/

@[expose] public section

open Filter Topology Complex

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- Finite continued fraction `-1 / (w 0 - 1 / (w 1 - ⋯ - 1 / (w (N - 1) + i)))` with `N`
coefficients; it is `i` for `N = 0`. -/
noncomputable def cfrac : (ℕ → ℂ) → ℕ → ℂ
  | _, 0 => I
  | w, N + 1 => -1 / (w 0 + cfrac (fun j ↦ w (j + 1)) N)

/-- The infinite continued fraction with coefficients `w`: the limit of `cfrac w N` as `N → ∞`
(without meaning if there is no limit). -/
noncomputable def cfracLim (w : ℕ → ℂ) : ℂ := limUnder atTop (cfrac w)

/-- For every complex number `u`, the imaginary part of `-1 / u` is `Im u * ‖-1 / u‖ ^ 2`. -/
theorem im_neg_one_div (u : ℂ) : (-1 / u).im = u.im * ‖-1 / u‖ ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have h : ‖u‖ ^ 2 ≠ 0 := by positivity
    rw [norm_div, norm_neg, norm_one, neg_div, Complex.neg_im, one_div, Complex.inv_im,
      Complex.normSq_eq_norm_sq]
    field_simp

/-- If `m * (w + m') = -1`, then `Im m = (Im w + Im m') * ‖m‖ ^ 2`. -/
theorem im_eq_of_mul_eq {m w m' : ℂ} (h : m * (w + m') = -1) :
    m.im = (w.im + m'.im) * ‖m‖ ^ 2 := by
  have hne : w + m' ≠ 0 := by
    intro h0
    rw [h0] at h
    norm_num at h
  have hm : m = -1 / (w + m') := by
    rw [eq_div_iff hne, h]
  rw [hm, im_neg_one_div, Complex.add_im]

/-- If `m * (w + m') = -1` with `Im w ≥ ε > 0` and `Im m' ≥ 0`, then `‖m‖ ≤ 1 / ε`. -/
theorem norm_le_of_mul_eq {m w m' : ℂ} {ε : ℝ} (hε : 0 < ε) (h : m * (w + m') = -1)
    (hw : ε ≤ w.im) (hm' : 0 ≤ m'.im) : ‖m‖ ≤ 1 / ε := by
  have h1 : ‖m‖ * ‖w + m'‖ = 1 := by
    rw [← norm_mul, h, norm_neg, norm_one]
  have h2 : ε ≤ ‖w + m'‖ :=
    calc ε ≤ (w + m').im := by rw [Complex.add_im]; linarith
      _ ≤ |(w + m').im| := le_abs_self _
      _ ≤ ‖w + m'‖ := Complex.abs_im_le_norm _
  rw [le_div_iff₀ hε]
  calc ‖m‖ * ε ≤ ‖m‖ * ‖w + m'‖ := by gcongr
    _ = 1 := h1

/- Lower bound for the imaginary part after one step. -/
private theorem le_im_of_mul_eq {m w m' : ℂ} {ε B : ℝ} (hε : 0 < ε) (h : m * (w + m') = -1)
    (hw : ε ≤ w.im) (hm' : 0 ≤ m'.im) (hB : ‖w + m'‖ ≤ B) : ε / B ^ 2 ≤ m.im := by
  have h1 : ‖m‖ * ‖w + m'‖ = 1 := by
    rw [← norm_mul, h, norm_neg, norm_one]
  have hpos : 0 < ‖w + m'‖ := by
    rcases (norm_nonneg (w + m')).eq_or_lt with h0 | h0
    · rw [← h0] at h1; simp at h1
    · exact h0
  have hBpos : 0 < B := hpos.trans_le hB
  rw [im_eq_of_mul_eq h]
  have h3 : 1 / B ≤ ‖m‖ := by
    rw [div_le_iff₀ hBpos]
    calc 1 = ‖m‖ * ‖w + m'‖ := h1.symm
      _ ≤ ‖m‖ * B := by gcongr
  calc ε / B ^ 2 = ε * (1 / B) ^ 2 := by ring
    _ ≤ (w.im + m'.im) * ‖m‖ ^ 2 := by
      have h4 : ε ≤ w.im + m'.im := by linarith
      have h5 : 0 ≤ w.im + m'.im := hε.le.trans h4
      gcongr

/-- Let `ε > 0` and let `w, m : ℕ → ℂ` satisfy `m j * (w j + m (j + 1)) = -1` and `Im (w j) ≥ ε` for
`j < N`, `Im (m j) > 0` for `j ≤ N`, and `Im (m N) ≤ 1 / ε`. Then the product of `‖m j‖ ^ 2` over
`j < N`, multiplied by `(1 + ε ^ 2) ^ N * Im (m N)`, is at most `Im (m 0)`. -/
theorem prod_norm_sq_mul_le {w m : ℕ → ℂ} {ε : ℝ} (hε : 0 < ε) (N : ℕ)
    (h : ∀ j < N, m j * (w j + m (j + 1)) = -1) (hw : ∀ j < N, ε ≤ (w j).im)
    (hm : ∀ j ≤ N, 0 < (m j).im) (hN : (m N).im ≤ 1 / ε) :
    (∏ j ∈ Finset.range N, ‖m j‖ ^ 2) * (1 + ε ^ 2) ^ N * (m N).im ≤ (m 0).im := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hNim : (m N).im ≤ 1 / ε := by
      calc (m N).im ≤ |(m N).im| := le_abs_self _
        _ ≤ ‖m N‖ := Complex.abs_im_le_norm _
        _ ≤ 1 / ε := norm_le_of_mul_eq hε (h N (Nat.lt_succ_self N)) (hw N (Nat.lt_succ_self N))
            (hm (N + 1) le_rfl).le
    have ih' := ih (fun j hj ↦ h j (hj.trans (Nat.lt_succ_self N)))
      (fun j hj ↦ hw j (hj.trans (Nat.lt_succ_self N)))
      (fun j hj ↦ hm j (hj.trans (Nat.le_succ N))) hNim
    refine le_trans ?_ ih'
    have h1 : (1 + ε ^ 2) * (m (N + 1)).im ≤ (w N).im + (m (N + 1)).im := by
      have h2 : ε ^ 2 * (m (N + 1)).im ≤ ε := by
        calc ε ^ 2 * (m (N + 1)).im ≤ ε ^ 2 * (1 / ε) := by gcongr
          _ = ε := by field_simp
      have := hw N (Nat.lt_succ_self N)
      linarith
    have h3 := im_eq_of_mul_eq (h N (Nat.lt_succ_self N))
    rw [Finset.prod_range_succ, pow_succ, h3]
    have hP : 0 ≤ (∏ j ∈ Finset.range N, ‖m j‖ ^ 2) * (1 + ε ^ 2) ^ N := by positivity
    calc (∏ j ∈ Finset.range N, ‖m j‖ ^ 2) * ‖m N‖ ^ 2 * ((1 + ε ^ 2) ^ N * (1 + ε ^ 2)) *
          (m (N + 1)).im
        = ((∏ j ∈ Finset.range N, ‖m j‖ ^ 2) * (1 + ε ^ 2) ^ N) *
          (((1 + ε ^ 2) * (m (N + 1)).im) * ‖m N‖ ^ 2) := by ring
      _ ≤ ((∏ j ∈ Finset.range N, ‖m j‖ ^ 2) * (1 + ε ^ 2) ^ N) *
          (((w N).im + (m (N + 1)).im) * ‖m N‖ ^ 2) := by gcongr

/- Difference of two continued fractions, expanded along the first `N` coefficients. -/
private theorem sub_eq_sum_of_mul_eq {w w' m m' : ℕ → ℂ} (N : ℕ)
    (h : ∀ j < N, m j * (w j + m (j + 1)) = -1) (h' : ∀ j < N, m' j * (w' j + m' (j + 1)) = -1) :
    m 0 - m' 0 = ∑ j ∈ Finset.range N,
        (∏ i ∈ Finset.range (j + 1), (m i * m' i)) * (w j - w' j) +
      (∏ i ∈ Finset.range N, (m i * m' i)) * (m N - m' N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih (fun j hj ↦ h j (hj.trans (Nat.lt_succ_self N)))
      (fun j hj ↦ h' j (hj.trans (Nat.lt_succ_self N))), Finset.sum_range_succ,
      Finset.prod_range_succ (fun i ↦ m i * m' i) N]
    have h1 := h N (Nat.lt_succ_self N)
    have h2 := h' N (Nat.lt_succ_self N)
    have h3 : m N - m' N = m N * m' N * ((w N - w' N) + (m (N + 1) - m' (N + 1))) := by
      linear_combination -m' N * h1 + m N * h2
    rw [h3]
    ring

/-- Let `ε, c > 0` and let `w, m : ℕ → ℂ` satisfy `m j * (w j + m (j + 1)) = -1` and `Im (w j) ≥ ε`
for `j < N`, and `Im (m j) ≥ c` and `‖m j‖ ≤ 1 / ε` for `j ≤ N`. Then the product of `‖m j‖ ^ 2`
over `j < N` is at most `1 / (ε c) * (1 / (1 + ε ^ 2)) ^ N`. -/
theorem prod_norm_sq_le {w m : ℕ → ℂ} {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) (N : ℕ)
    (h : ∀ j < N, m j * (w j + m (j + 1)) = -1) (hw : ∀ j < N, ε ≤ (w j).im)
    (hm : ∀ j ≤ N, c ≤ (m j).im) (hN : ∀ j ≤ N, ‖m j‖ ≤ 1 / ε) :
    ∏ j ∈ Finset.range N, ‖m j‖ ^ 2 ≤ 1 / (ε * c) * (1 / (1 + ε ^ 2)) ^ N := by
  have him : ∀ j ≤ N, (m j).im ≤ 1 / ε := fun j hj ↦
    ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hN j hj)
  have h1 := prod_norm_sq_mul_le hε N h hw (fun j hj ↦ hc.trans_le (hm j hj)) (him N le_rfl)
  have h2 : (∏ j ∈ Finset.range N, ‖m j‖ ^ 2) * (1 + ε ^ 2) ^ N * c ≤ 1 / ε := by
    calc (∏ j ∈ Finset.range N, ‖m j‖ ^ 2) * (1 + ε ^ 2) ^ N * c
        ≤ (∏ j ∈ Finset.range N, ‖m j‖ ^ 2) * (1 + ε ^ 2) ^ N * (m N).im := by
          gcongr
          exact hm N le_rfl
      _ ≤ (m 0).im := h1
      _ ≤ 1 / ε := him 0 (Nat.zero_le N)
  have hp : 0 < (1 + ε ^ 2) ^ N := by positivity
  rw [one_div_pow, one_div_mul_one_div, le_div_iff₀ (by positivity)]
  calc (∏ j ∈ Finset.range N, ‖m j‖ ^ 2) * (ε * c * (1 + ε ^ 2) ^ N)
      = ((∏ j ∈ Finset.range N, ‖m j‖ ^ 2) * (1 + ε ^ 2) ^ N * c) * ε := by ring
    _ ≤ 1 / ε * ε := by gcongr
    _ = 1 := by field_simp

/- Two continued fractions whose coefficients agree up to small errors are close. -/
private theorem norm_sub_le_of_mul_eq {w w' m m' : ℕ → ℂ} {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (N : ℕ) (h : ∀ j < N, m j * (w j + m (j + 1)) = -1) (hw : ∀ j < N, ε ≤ (w j).im)
    (hm : ∀ j ≤ N, c ≤ (m j).im) (hN : ∀ j ≤ N, ‖m j‖ ≤ 1 / ε)
    (h' : ∀ j < N, m' j * (w' j + m' (j + 1)) = -1) (hw' : ∀ j < N, ε ≤ (w' j).im)
    (hm' : ∀ j ≤ N, c ≤ (m' j).im) (hN' : ∀ j ≤ N, ‖m' j‖ ≤ 1 / ε) :
    ‖m 0 - m' 0‖ ≤ 1 / (ε * c) * ∑ j ∈ Finset.range N, (1 / (1 + ε ^ 2)) ^ (j + 1) * ‖w j - w' j‖ +
      1 / (ε * c) * (1 / (1 + ε ^ 2)) ^ N * (2 / ε) := by
  have hprod : ∀ k ≤ N, ‖∏ i ∈ Finset.range k, (m i * m' i)‖ ≤
      1 / (ε * c) * (1 / (1 + ε ^ 2)) ^ k := by
    intro k hk
    have h1 := prod_norm_sq_le hε hc k (fun j hj ↦ h j (hj.trans_le hk))
      (fun j hj ↦ hw j (hj.trans_le hk)) (fun j hj ↦ hm j (hj.trans hk))
      (fun j hj ↦ hN j (hj.trans hk))
    have h2 := prod_norm_sq_le hε hc k (fun j hj ↦ h' j (hj.trans_le hk))
      (fun j hj ↦ hw' j (hj.trans_le hk)) (fun j hj ↦ hm' j (hj.trans hk))
      (fun j hj ↦ hN' j (hj.trans hk))
    have h3 : ‖∏ i ∈ Finset.range k, (m i * m' i)‖ ^ 2 ≤
        (1 / (ε * c) * (1 / (1 + ε ^ 2)) ^ k) ^ 2 := by
      rw [Finset.prod_mul_distrib, norm_mul, mul_pow, norm_prod, norm_prod, ← Finset.prod_pow,
        ← Finset.prod_pow, pow_two (1 / (ε * c) * (1 / (1 + ε ^ 2)) ^ k)]
      gcongr
    exact le_of_sq_le_sq h3 (by positivity)
  rw [sub_eq_sum_of_mul_eq N h h']
  refine (norm_add_le _ _).trans ?_
  gcongr ?_ + ?_
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [norm_mul, ← mul_assoc]
    gcongr
    exact hprod (j + 1) (Finset.mem_range.mp hj)
  · rw [norm_mul]
    gcongr
    · exact hprod N le_rfl
    · calc ‖m N - m' N‖ ≤ ‖m N‖ + ‖m' N‖ := norm_sub_le _ _
        _ ≤ 1 / ε + 1 / ε := add_le_add (hN N le_rfl) (hN' N le_rfl)
        _ = 2 / ε := by ring

section Limit

variable {w w' : ℕ → ℂ} {ε B : ℝ}

/-- The number `ε / (B + 1 / ε) ^ 2`, a lower bound for the imaginary part of a continued fraction
whose coefficients have imaginary part at least `ε` and norm at most `B`. -/
noncomputable def imLower (ε B : ℝ) : ℝ := ε / (B + 1 / ε) ^ 2

/-- If all coefficients `w j` have positive imaginary part, then so has the finite continued
fraction `cfrac w N`. -/
theorem cfrac_im_pos (N : ℕ) : ∀ {w : ℕ → ℂ}, (∀ j, 0 < (w j).im) → 0 < (cfrac w N).im := by
  induction N with
  | zero => intro w _; simp [cfrac]
  | succ N ih =>
    intro w hw
    have h1 : 0 < (w 0 + cfrac (fun j ↦ w (j + 1)) N).im := by
      rw [Complex.add_im]
      exact add_pos (hw 0) (ih fun j ↦ hw (j + 1))
    have h2 : w 0 + cfrac (fun j ↦ w (j + 1)) N ≠ 0 := by
      intro h0
      rw [h0] at h1
      simp at h1
    rw [cfrac, im_neg_one_div]
    have h3 : 0 < ‖-1 / (w 0 + cfrac (fun j ↦ w (j + 1)) N)‖ := by
      rw [norm_pos_iff]
      exact div_ne_zero (by norm_num) h2
    positivity

private theorem cfrac_mul_eq (hw : ∀ j, 0 < (w j).im) (N : ℕ) :
    cfrac w (N + 1) * (w 0 + cfrac (fun j ↦ w (j + 1)) N) = -1 := by
  have h1 : 0 < (w 0 + cfrac (fun j ↦ w (j + 1)) N).im := by
    rw [Complex.add_im]
    exact add_pos (hw 0) (cfrac_im_pos N fun j ↦ hw (j + 1))
  have h2 : w 0 + cfrac (fun j ↦ w (j + 1)) N ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
  rw [cfrac, div_mul_cancel₀ _ h2]

private theorem norm_cfrac_le (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : ∀ j, ε ≤ (w j).im) (N : ℕ) :
    ‖cfrac w N‖ ≤ 1 / ε := by
  cases N with
  | zero =>
    rw [cfrac, Complex.norm_I]
    exact one_le_one_div hε hε1
  | succ N =>
    exact norm_le_of_mul_eq hε (cfrac_mul_eq (fun j ↦ hε.trans_le (hw j)) N) (hw 0)
      (cfrac_im_pos N fun j ↦ hε.trans_le (hw (j + 1))).le

/-- The number `imLower ε B` is positive for `ε > 0` and `B ≥ 0`. -/
theorem imLower_pos (hε : 0 < ε) (hB : 0 ≤ B) : 0 < imLower ε B := by
  unfold imLower
  positivity

private theorem imLower_le_im_cfrac (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : ∀ j, ε ≤ (w j).im)
    (hB : ∀ j, ‖w j‖ ≤ B) (N : ℕ) : imLower ε B ≤ (cfrac w N).im := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  cases N with
  | zero =>
    rw [cfrac, Complex.I_im, imLower, div_le_one (by positivity)]
    have h1 : 1 ≤ 1 / ε := one_le_one_div hε hε1
    calc ε ≤ 1 := hε1
      _ = 1 ^ 2 := by norm_num
      _ ≤ (B + 1 / ε) ^ 2 := by gcongr; linarith
  | succ N =>
    refine le_im_of_mul_eq hε (cfrac_mul_eq (fun j ↦ hε.trans_le (hw j)) N) (hw 0)
      (cfrac_im_pos N fun j ↦ hε.trans_le (hw (j + 1))).le ?_
    exact (norm_add_le _ _).trans
      (add_le_add (hB 0) (norm_cfrac_le hε hε1 (fun j ↦ hw (j + 1)) N))

/- The tails of a finite continued fraction satisfy the recursion. -/
private theorem cfrac_tail_mul_eq (hw : ∀ j, 0 < (w j).im) {N j : ℕ} (hj : j < N) :
    cfrac (fun i ↦ w (i + j)) (N - j) * (w j + cfrac (fun i ↦ w (i + (j + 1))) (N - (j + 1))) =
      -1 := by
  have h1 : N - j = N - (j + 1) + 1 := by omega
  rw [h1]
  have h2 := cfrac_mul_eq (w := fun i ↦ w (i + j)) (fun i ↦ hw (i + j)) (N - (j + 1))
  simpa [add_assoc, add_comm, add_left_comm] using h2

private theorem norm_cfrac_sub_cfrac_le (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : ∀ j, ε ≤ (w j).im)
    (hB : ∀ j, ‖w j‖ ≤ B) {N M M' : ℕ} (hM : N ≤ M) (hM' : N ≤ M') :
    ‖cfrac w M - cfrac w M'‖ ≤
      1 / (ε * imLower ε B) * (1 / (1 + ε ^ 2)) ^ N * (2 / ε) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hw0 : ∀ j, 0 < (w j).im := fun j ↦ hε.trans_le (hw j)
  have h := norm_sub_le_of_mul_eq (w := w) (w' := w)
    (m := fun j ↦ cfrac (fun i ↦ w (i + j)) (M - j))
    (m' := fun j ↦ cfrac (fun i ↦ w (i + j)) (M' - j)) hε (imLower_pos hε hB0) N
    (fun j hj ↦ cfrac_tail_mul_eq hw0 (hj.trans_le hM)) (fun j _ ↦ hw j)
    (fun j _ ↦ imLower_le_im_cfrac hε hε1 (fun i ↦ hw _) (fun i ↦ hB _) _)
    (fun j _ ↦ norm_cfrac_le hε hε1 (fun i ↦ hw _) _)
    (fun j hj ↦ cfrac_tail_mul_eq hw0 (hj.trans_le hM')) (fun j _ ↦ hw j)
    (fun j _ ↦ imLower_le_im_cfrac hε hε1 (fun i ↦ hw _) (fun i ↦ hB _) _)
    (fun j _ ↦ norm_cfrac_le hε hε1 (fun i ↦ hw _) _)
  simpa using h

/-- For `ε > 0` and real `C`, `C * (1 / (1 + ε ^ 2)) ^ N * (2 / ε)` tends to zero as `N → ∞`. -/
theorem tendsto_geometric_bound (hε : 0 < ε) (C : ℝ) :
    Tendsto (fun N : ℕ ↦ C * (1 / (1 + ε ^ 2)) ^ N * (2 / ε)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ (1 / (1 + ε ^ 2)) ^ N) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    rw [div_lt_one (by positivity)]
    have : 0 < ε ^ 2 := by positivity
    linarith
  simpa using (h1.const_mul C).mul_const (2 / ε)

private theorem tendsto_cfrac (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : ∀ j, ε ≤ (w j).im)
    (hB : ∀ j, ‖w j‖ ≤ B) : Tendsto (cfrac w) atTop (𝓝 (cfracLim w)) := by
  refine CauchySeq.tendsto_limUnder ?_
  refine cauchySeq_of_le_tendsto_0 _ (fun n m N hn hm ↦ ?_)
    (tendsto_geometric_bound hε (1 / (ε * imLower ε B)))
  rw [dist_eq_norm]
  exact norm_cfrac_sub_cfrac_le hε hε1 hw hB hn hm

/-- Let `0 < ε ≤ 1` and let the coefficients `w j` have imaginary part at least `ε` and modulus at
most `B`. The infinite continued fraction `cfracLim w` and the finite one `cfrac w N` differ by at
most `1 / (ε * imLower ε B) * (1 / (1 + ε ^ 2)) ^ N * (2 / ε)`. -/
theorem norm_cfracLim_sub_cfrac_le (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : ∀ j, ε ≤ (w j).im)
    (hB : ∀ j, ‖w j‖ ≤ B) (N : ℕ) :
    ‖cfracLim w - cfrac w N‖ ≤ 1 / (ε * imLower ε B) * (1 / (1 + ε ^ 2)) ^ N * (2 / ε) := by
  have h1 : Tendsto (fun M ↦ ‖cfrac w M - cfrac w N‖) atTop (𝓝 ‖cfracLim w - cfrac w N‖) :=
    ((tendsto_cfrac hε hε1 hw hB).sub_const _).norm
  refine le_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop N] with M hM
  exact norm_cfrac_sub_cfrac_le hε hε1 hw hB hM le_rfl

private theorem norm_cfracLim_le_aux (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : ∀ j, ε ≤ (w j).im)
    (hB : ∀ j, ‖w j‖ ≤ B) : ‖cfracLim w‖ ≤ 1 / ε :=
  le_of_tendsto (tendsto_cfrac hε hε1 hw hB).norm
    (Eventually.of_forall fun N ↦ norm_cfrac_le hε hε1 hw N)

/-- Let `0 < ε ≤ 1` and let the coefficients `w j` have imaginary part at least `ε` and modulus at
most `B`. The infinite continued fraction `cfracLim w` has imaginary part at least `imLower ε B`. -/
theorem imLower_le_im_cfracLim (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : ∀ j, ε ≤ (w j).im)
    (hB : ∀ j, ‖w j‖ ≤ B) : imLower ε B ≤ (cfracLim w).im :=
  ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (tendsto_cfrac hε hε1 hw hB))
    (Eventually.of_forall fun N ↦ imLower_le_im_cfrac hε hε1 hw hB N)

/-- Let `0 < ε ≤ 1` and let the coefficients `w j` have imaginary part at least `ε` and modulus at
most `B`. The infinite continued fractions `m` with the coefficients `w j` and `m'` with the
coefficients `w (j + 1)`, `j ≥ 0`, satisfy `m * (w 0 + m') = -1`. -/
theorem cfracLim_mul_eq (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : ∀ j, ε ≤ (w j).im)
    (hB : ∀ j, ‖w j‖ ≤ B) : cfracLim w * (w 0 + cfracLim (fun j ↦ w (j + 1))) = -1 := by
  have h1 := (tendsto_cfrac hε hε1 hw hB).comp (tendsto_add_atTop_nat 1)
  have h2 := tendsto_cfrac hε hε1 (fun j ↦ hw (j + 1)) (fun j ↦ hB (j + 1))
  have h3 := h1.mul (h2.const_add (w 0))
  refine tendsto_nhds_unique h3 ?_
  refine tendsto_const_nhds.congr fun N ↦ ?_
  exact (cfrac_mul_eq (fun j ↦ hε.trans_le (hw j)) N).symm

private theorem cfracLim_tail_mul_eq (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : ∀ j, ε ≤ (w j).im)
    (hB : ∀ j, ‖w j‖ ≤ B) (j : ℕ) :
    cfracLim (fun i ↦ w (i + j)) * (w j + cfracLim (fun i ↦ w (i + (j + 1)))) = -1 := by
  have h := cfracLim_mul_eq hε hε1 (w := fun i ↦ w (i + j)) (fun i ↦ hw _) (fun i ↦ hB _)
  simpa [add_assoc, add_comm, add_left_comm] using h

/-- Let `0 < ε ≤ 1` and let the coefficients `w j` and `w' j` all have imaginary part at least `ε`
and modulus at most `B`. For every `N` the infinite continued fractions with coefficients `w` and
`w'` differ by at most `1 / (ε * imLower ε B)` times the sum of
`(1 / (1 + ε ^ 2)) ^ (j + 1) * ‖w j - w' j‖` over `j < N`, plus
`1 / (ε * imLower ε B) * (1 / (1 + ε ^ 2)) ^ N * (2 / ε)`. -/
theorem norm_cfracLim_sub_cfracLim_le (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : ∀ j, ε ≤ (w j).im)
    (hB : ∀ j, ‖w j‖ ≤ B) (hw' : ∀ j, ε ≤ (w' j).im) (hB' : ∀ j, ‖w' j‖ ≤ B) (N : ℕ) :
    ‖cfracLim w - cfracLim w'‖ ≤ 1 / (ε * imLower ε B) *
        ∑ j ∈ Finset.range N, (1 / (1 + ε ^ 2)) ^ (j + 1) * ‖w j - w' j‖ +
      1 / (ε * imLower ε B) * (1 / (1 + ε ^ 2)) ^ N * (2 / ε) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h := norm_sub_le_of_mul_eq (w := w) (w' := w')
    (m := fun j ↦ cfracLim (fun i ↦ w (i + j)))
    (m' := fun j ↦ cfracLim (fun i ↦ w' (i + j))) hε (imLower_pos hε hB0) N
    (fun j _ ↦ cfracLim_tail_mul_eq hε hε1 hw hB j) (fun j _ ↦ hw j)
    (fun j _ ↦ imLower_le_im_cfracLim hε hε1 (fun i ↦ hw _) (fun i ↦ hB _))
    (fun j _ ↦ norm_cfracLim_le_aux hε hε1 (fun i ↦ hw _) (fun i ↦ hB _))
    (fun j _ ↦ cfracLim_tail_mul_eq hε hε1 hw' hB' j) (fun j _ ↦ hw' j)
    (fun j _ ↦ imLower_le_im_cfracLim hε hε1 (fun i ↦ hw' _) (fun i ↦ hB' _))
    (fun j _ ↦ norm_cfracLim_le_aux hε hε1 (fun i ↦ hw' _) (fun i ↦ hB' _))
  simpa using h

end Limit

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
