/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Choice of scale and the contribution of one cell

For a power `p > 1/2`, choose a fixed dyadic scale so that a cell with
at most `40N/q²` lines is strictly smaller than the parent family of
`N > 0` lines and gains a factor of at least `40q` on taking the
`p`th power. For larger cells use the crossing count alone.
-/

namespace MathlibExt.Geometry.MotionIncidences

variable {p q n N : ℝ}

/-- For any exponent above one half, a dyadic scale `q ≥ 8` can be chosen
so that `(q²)^p ≥ 40q · 40^p`. -/
public theorem choose_scale (hp : 1 / 2 < p) :
    ∃ r : ℕ, let q := (2 : ℝ) ^ r
             8 ≤ q ∧ 40 * q * (40 : ℝ) ^ p ≤ (q ^ 2) ^ p := by
  have ht : 0 < 2 * p - 1 := by linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (40 * (40 : ℝ) ^ p)
    (Real.one_lt_rpow (show (1 : ℝ) < 2 by norm_num) ht)
  let q := (2 : ℝ) ^ (m + 3)
  have hq : 8 ≤ q := by
    change (8 : ℝ) ≤ 2 ^ (m + 3)
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hq' : 0 < q := by linarith
  have h : 40 * (40 : ℝ) ^ p ≤ q ^ (2 * p - 1) := by
    refine hm.le.trans ?_
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
      Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)) ht.le
  refine ⟨m + 3, hq, ?_⟩
  change 40 * q * (40 : ℝ) ^ p ≤ (q ^ 2) ^ p
  rw [← Real.rpow_two, ← Real.rpow_mul hq'.le, show 2 * p = (2 * p - 1) + 1 by ring,
    Real.rpow_add hq', Real.rpow_one, mul_right_comm]
  exact mul_le_mul_of_nonneg_right h hq'.le

private theorem shrink (hp : 1 / 2 < p) (hq : 8 ≤ q)
    (hs : 40 * q * (40 : ℝ) ^ p ≤ (q ^ 2) ^ p) (hn : 0 ≤ n) (hN : 0 < N)
    (h : q ^ 2 * n ≤ 40 * N) : n < N ∧ 40 * q * n ^ p ≤ N ^ p := by
  constructor
  · by_contra! he
    have hq' : 40 < q ^ 2 := by nlinarith
    exact h.not_gt ((mul_lt_mul_of_pos_right hq' hN).trans_le
      (mul_le_mul_of_nonneg_left he (sq_nonneg _)))
  · have he := Real.rpow_le_rpow (by positivity) h (by linarith : 0 ≤ p)
    rw [Real.mul_rpow (sq_nonneg _) hn, Real.mul_rpow (by norm_num) hN.le] at he
    apply le_of_mul_le_mul_left _ (show 0 < (40 : ℝ) ^ p by positivity)
    rw [← mul_assoc, mul_comm ((40 : ℝ) ^ p)]
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans he

/-- Let `p > 1/2`, `q ≥ 8`, and `(q²)^p ≥ 40q · 40^p`. For nonnegative
`n, m, C, e, k` and positive `N`, suppose `q³m ≤ e` and, when `n < N`,
`m ≤ Cn · n^p + 4nk`. Then `40qNm ≤ n(e + CN · N^p + 160qNk)`. -/
public theorem cell_estimate {C e k m : ℝ} (hp : 1 / 2 < p) (hq : 8 ≤ q)
    (hs : 40 * q * (40 : ℝ) ^ p ≤ (q ^ 2) ^ p) (hn : 0 ≤ n) (hN : 0 < N)
    (hC : 0 ≤ C) (he : 0 ≤ e) (hk : 0 ≤ k) (hm : 0 ≤ m)
    (hb : q ^ 3 * m ≤ e) (hi : n < N → m ≤ C * n * n ^ p + 4 * n * k) :
    40 * q * N * m ≤ n * (e + C * N * N ^ p + 160 * q * N * k) := by
  have hq' : 0 < q := by linarith
  by_cases h : q ^ 2 * n ≤ 40 * N
  · obtain ⟨hlt, hl⟩ := shrink hp hq hs hn hN h
    have h₁ := mul_le_mul_of_nonneg_left (hi hlt) (by positivity : 0 ≤ 40 * q * N)
    have h₂ := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ C * n * N)
    linarith only [h₁, h₂, mul_nonneg hn he]
  · have h₁ := mul_le_mul_of_nonneg_right (le_of_not_ge h)
      (by positivity : 0 ≤ q * m)
    have h₂ := mul_le_mul_of_nonneg_left hb hn
    linarith only [h₁, h₂, show 0 ≤ n * (C * N * N ^ p + 160 * q * N * k) by positivity]

end MathlibExt.Geometry.MotionIncidences
