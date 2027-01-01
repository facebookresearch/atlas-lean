/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseen.VanBeek.CellFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison with the integer cell bounds

For `1/10 ≤ δ ≤ 7/10` and `0 < s < 1`, use on each closed cell
upper bounds for the numerator factors, lower bounds for the positive
denominators, and the rounded exponential estimates. Take the smaller
of the resulting bounds after multiplication by the kernel estimate.
In column zero use only the Taylor bound.
-/

public section

namespace BerryEsseen.VanBeek

variable {d i : ℕ} {δ s : ℝ}

private theorem taylor_cell (hd : 10 ≤ d) (hd' : d < 70) (hi : i < 100)
    (hl : hundredth d ≤ δ) (hu : δ ≤ hundredth (d + 1))
    (hs : 0 < s) (ha : hundredth i ≤ s) (hb : s ≤ hundredth (i + 1)) :
    taylorBound δ s ≤ (taylorNum d i : ℝ) / ↑(38400 * d ^ 3 : ℕ) / 1000000 := by
  let x := 25 * i * i * (99 - i)
  let y := 8 * (d + 1) ^ 2 * 100
  let r := max 20000 (3 * (10000 - (d + 1) ^ 2))
  have hd₀ : 0 < d := by omega
  have h₀ : 0 < hundredth d := by unfold hundredth; positivity
  have hp := h₀.trans_le hl
  have hr : 0 ≤ fraction δ := le_trans (by norm_num) (le_max_left _ _)
  have he : Real.exp (-(fraction δ * (exponent δ s * (1 - s)))) ≤
      (expUnits (x * r) (y * 30000) : ℝ) / 1000000 := by
    apply exp_neg_le_units (by unfold y; positivity)
    rw [Nat.cast_mul, Nat.cast_mul y, ← div_mul_div_comm, mul_comm]
    exact mul_le_mul (row_fraction hd' hp hu) (column_decay hi hp hu ha hb)
      (by positivity) hr
  let e := expUnits (x * r) (y * 30000)
  calc
    taylorBound δ s ≤ (125 / 8) * hundredth (i + 1) ^ 2 *
        (1 / 6 + 5 * hundredth (i + 1) / 16) * ((e : ℝ) / 1000000) / hundredth d ^ 3 := by
      have h₁ := hs.trans_le hb
      unfold taylorBound
      gcongr
    _ = _ := by
      change _ = (↑(12500 * (i + 1) ^ 2 * (800 + 15 * (i + 1)) * e : ℕ) : ℝ) / _ / _
      unfold hundredth
      push_cast
      field_simp
      ring

private theorem modulus_cell (hd : 10 ≤ d) (hi₀ : 0 < i) (hi : i < 100)
    (hl : hundredth d ≤ δ) (hu : δ ≤ hundredth (d + 1))
    (ha : hundredth i ≤ s) (hb : s ≤ hundredth (i + 1)) :
    modulusBound δ s ≤ (modulusNum d i : ℝ) / ↑(i * d) / 1000000 := by
  let z := 25 * i * i
  let g := 8 * (d + 1) ^ 2
  have hd₀ : 0 < d := by omega
  have h₀ : 0 < hundredth d := by unfold hundredth; positivity
  have h₁ : 0 < hundredth i := by unfold hundredth; positivity
  have hp := h₀.trans_le hl
  have h₂ := exp_neg_le_units (by positivity) (column_decay hi hp hu ha hb)
  have h₃ := exp_neg_le_units (by positivity) (column_exponent hp hu ha)
  let a := expUnits (z * (99 - i)) (g * 100)
  let b := expUnits z g
  calc
    modulusBound δ s ≤ ((a : ℝ) / 1000000 + b / 1000000) / (hundredth i * hundredth d) := by
      unfold modulusBound
      have hs := h₁.trans_le ha
      gcongr
    _ = _ := by
      change _ = (↑((a + b) * 10000 : ℕ) : ℝ) / _ / _
      unfold hundredth
      push_cast
      field_simp
      ring

private theorem round_product {a b v w : ℕ} {K V : ℝ}
    (hb : 0 < b) (hw : 0 < w) (hk : 0 ≤ K)
    (hK : K ≤ (a : ℝ) / b) (hV : V ≤ (v : ℝ) / w / 1000000) :
    K * V ≤ (↑(a * v / (b * w) + 1 : ℕ) : ℝ) / 1000000 := by
  calc
    K * V ≤ ((a : ℝ) / b) * (v / w / 1000000) :=
      mul_le_mul_of_nonneg_left hV hk |>.trans (mul_le_mul_of_nonneg_right hK (by positivity))
    _ = (↑(a * v) : ℝ) / ↑(b * w) / 1000000 := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (round_upper _ (by positivity)) (by norm_num)

/-- For `10 ≤ d < 70` and `i < 100`, suppose the ratio `δ` belongs
to the closed row `[d/100,(d+1)/100]` and `0 < s < 1` belongs to the
closed frequency column `[i/100,(i+1)/100]`. The real envelope at
`(δ,s)` is bounded by `cell d i` millionths. -/
theorem envelope_le_cell (hd : 10 ≤ d) (hd' : d < 70) (hi : i < 100)
    (hl : hundredth d ≤ δ) (hu : δ ≤ hundredth (d + 1))
    (hs : 0 < s) (hs' : s < 1) (ha : hundredth i ≤ s) (hb : s ≤ hundredth (i + 1)) :
    envelope δ s ≤ (cell d i : ℝ) / 1000000 := by
  have hd₀ : 0 < d := by omega
  have hk := column_kernel hi hs hs' ha hb
  have hden : 0 < kernelDen i := by unfold kernelDen; split <;> norm_num
  have ht : envelope δ s ≤
      ↑(kernelNum i * taylorNum d i / (kernelDen i * (38400 * d ^ 3)) + 1 : ℕ) / (1000000 : ℝ) :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (kernel_nonneg s)).trans
      (round_product hden (by positivity) (kernel_nonneg _) hk
        (taylor_cell hd hd' hi hl hu hs ha hb))
  unfold cell
  split
  · exact ht
  next h =>
    have hi₀ := Nat.pos_of_ne_zero h
    rw [Nat.cast_min, ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 1000000)]
    refine le_min ht ?_
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (kernel_nonneg s)).trans
      (round_product hden (by positivity) (kernel_nonneg _) hk
        (modulus_cell hd hi₀ hi hl hu ha hb))

end BerryEsseen.VanBeek
