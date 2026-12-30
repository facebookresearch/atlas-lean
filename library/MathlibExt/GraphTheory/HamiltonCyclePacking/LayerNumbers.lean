/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.LayerLaw

import MathlibExt.GraphTheory.HamiltonCyclePacking.LogPacking
import Mathlib.Tactic

/-!
# Choosing the degrees of the regular layers
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

variable {n : ℕ} {p l : ℝ}

/-- If `l ≥ 10 ^ 12` and `i < j`, then `l ^ j` is at least `10 ^ 12` times `l ^ i`. -/
theorem layer_step (hl : 10 ^ 12 ≤ l) {i j : ℕ} (h : i + 1 ≤ j) : 10 ^ 12 * l ^ i ≤ l ^ j := by
  have h1 : 1 ≤ l := by linarith
  calc 10 ^ 12 * l ^ i ≤ l * l ^ i := by gcongr
    _ = l ^ (i + 1) := by rw [pow_succ]; ring
    _ ≤ _ := pow_le_pow_right₀ h1 h

private theorem layer_flow (hl : 10 ^ 12 ≤ l) (hn : l ^ 402 ≤ (n : ℝ)) (hp : 0 < p) (hp1 : p ≤ 1)
    (hD : l ^ 400 / 2 ≤ p * n) : ∃ κ : ℕ, 4 ≤ κ ∧ 400 * (n : ℝ) ≤ p / 8 * (κ : ℝ) ^ 2 ∧
    2 * l ^ 72 ≤ p / 8 * ((n : ℝ) - 1) / 4 ∧ l ^ 72 ≤ 3 / 16 * (p / 8) * κ ∧
    (l ^ 72 / 1 + 1) * (p * κ + 48 * l) + l ^ 72 + 48 * l + 1 ≤ p / 8 * ((n : ℝ) - 1) / 4 := by
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  let κ := ⌈(n : ℝ) / l ^ 100⌉₊
  have h1 : (n : ℝ) / l ^ 100 ≤ κ := Nat.le_ceil _
  have h2 : (κ : ℝ) ≤ (n : ℝ) / l ^ 100 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h3 : (10 : ℝ) ≤ (n : ℝ) / l ^ 100 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [layer_step hl (i := 100) (j := 402) (by omega), pow_pos hl0 100]
  have h4 : l ^ 300 / 2 ≤ p * κ := by
    calc l ^ 300 / 2 = (l ^ 400 / 2) / l ^ 100 := by field_simp
      _ ≤ p * n / l ^ 100 := by gcongr
      _ = p * (n / l ^ 100) := by ring
      _ ≤ _ := by gcongr
  have h5 : 400 * (n : ℝ) ≤ p / 8 * (κ : ℝ) ^ 2 := by
    calc 400 * (n : ℝ) ≤ l ^ 200 * n / 16 := by
            have ht : 10 ^ 12 ≤ l ^ 200 := hl.trans (le_self_pow₀ hl1 (by norm_num))
            linarith [mul_le_mul_of_nonneg_right ht hn0.le]
      _ = l ^ 300 / 2 * ((n : ℝ) / l ^ 100) / 8 := by field_simp; ring
      _ ≤ p * κ * κ / 8 := by gcongr
      _ = _ := by ring
  have h6 : p * κ ≤ 2 * (p * n / l ^ 100) := by
    rw [mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left h2 hp.le, mul_le_mul_of_nonneg_left h3 hp.le]
  have h7 : l ^ 72 * (p * κ) ≤ p * n / 10 ^ 10 := by
    calc l ^ 72 * (p * κ) ≤ l ^ 72 * (2 * (p * n / l ^ 100)) := by gcongr
      _ ≤ p * n / 10 ^ 10 := by
        have hh : 2 * 10 ^ 10 * l ^ 72 ≤ l ^ 100 := by
          linarith [layer_step hl (i := 72) (j := 100) (by omega), pow_pos hl0 72]
        rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [mul_le_mul_of_nonneg_right hh (mul_pos hp hn0).le]
  have h8 : p * κ ≤ l ^ 72 * (p * κ) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hl1)
  have h9 := layer_step hl (i := 73) (j := 400) (by omega)
  have h10 := layer_step hl (i := 72) (j := 300) (by omega)
  have h11 : l ^ 72 ≤ l ^ 73 := pow_le_pow_right₀ hl1 (by norm_num)
  have h12 : l ≤ l ^ 72 := le_self_pow₀ hl1 (by norm_num)
  rw [pow_succ] at h9
  refine ⟨κ, Nat.cast_le (α := ℝ) |>.mp (by push_cast; linarith), h5, ?_, ?_, ?_⟩ <;>
    linarith [show l ^ 73 = l ^ 72 * l by ring]

/-- For `l = log n ≥ 10 ^ 12` with `l ^ 402 ≤ n` and `100 l ^ 402 ≤ exp (3l / 4)`, any `0 < p ≤ 1`
with `l ^ 400 / 2 ≤ pn ≤ l ^ 400` admits parameters satisfying `LayerSize` and `LayerProb`. -/
theorem exists_layer_size (hl : 10 ^ 12 ≤ l) (hln : l = Real.log n) (hn : l ^ 402 ≤ (n : ℝ))
    (hx : 100 * l ^ 402 ≤ Real.exp (3 / 4 * l)) (hp : 0 < p) (hp1 : p ≤ 1)
    (hD : l ^ 400 / 2 ≤ p * n) (hD' : p * n ≤ l ^ 400) :
    ∃ m A M κ c, LayerSize n m A M κ l p c ∧ LayerProb n m A M κ l p := by
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hln' : Real.exp l = n := by rw [hln, Real.exp_log hn0]
  have hpw (i j : ℕ) (h : i + 1 ≤ j) := layer_step hl h
  have hL : l * 10 ^ 12 ≤ l ^ 400 := by simpa [mul_comm] using hpw 1 400 (by omega)
  have hn1 : 100 ≤ n := Nat.cast_le (α := ℝ) |>.mp (by
    push_cast; linarith [le_self_pow₀ hl1 (by norm_num : 402 ≠ 0)])
  obtain ⟨κ, hk, hk1, ht1, ht2, ht3⟩ := layer_flow hl hn hp hp1 hD
  obtain ⟨m, hm, hml, hmu, hm'⟩ := exists_halving (D := p * n) (g := l ^ 40)
    (by positivity) (by linarith [hpw 40 400 (by omega), pow_pos hl0 40])
  have hm1 : (m : ℝ) ≤ l ^ 360 * 2 := by
    have h1 : (m : ℝ) ≤ 2 ^ (m + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m + 1)).le.trans' (Nat.le_succ m)
    refine h1.trans (hm'.trans ?_)
    rw [div_le_iff₀ (by positivity)]
    linarith [show l ^ 360 * 2 * l ^ 40 = 2 * l ^ 400 by ring]
  let d := fun i : ℕ => p / 2 ^ (i + 2) * n
  let c := fun i => ⌊(d i - d i / l ^ 7) / 2⌋₊
  have hc (i) : 2 * (c i : ℝ) ≤ d i - d i / l ^ 7 ∧ d i - d i / l ^ 7 ≤ 2 * (c i : ℝ) + 2 := by
    have hi : 0 ≤ d i := by unfold d; positivity
    have he := div_le_self hi (one_le_pow₀ hl1 (n := 7))
    have h1 := Nat.floor_le (show 0 ≤ (d i - d i / l ^ 7) / 2 by linarith)
    have h2 := Nat.lt_floor_add_one ((d i - d i / l ^ 7) / 2)
    unfold c; constructor <;> linarith
  have hdn (i) : d i ≤ n := by
    have hh := (div_le_self hp.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := i + 2))).trans hp1
    exact mul_le_of_le_one_left hn0.le hh
  have hdt : d (m - 1) = p * n / 2 ^ (m + 1) := by
    unfold d; rw [show m - 1 + 2 = m + 1 by omega]; ring
  have hd' (i) (hi : i < m) : l ^ 40 / 2 ≤ d i := by
    rw [← hdt] at hml
    refine hml.trans ?_
    unfold d
    gcongr
    · norm_num
    · omega
  have h7 : 10 ^ 6 ≤ l ^ 7 := by linarith [le_self_pow₀ hl1 (by norm_num : 7 ≠ 0)]
  have hdiv (x : ℝ) (h : 0 ≤ x) : x / l ^ 7 ≤ x / 10 ^ 6 := by gcongr
  let A := ⌈1 / 10 ^ 5 * l⌉₊
  let M := ⌊l ^ 45⌋₊
  have ha : 1 / 10 ^ 5 * l ≤ A := Nat.le_ceil _
  have ha' : (A : ℝ) ≤ 1 / 10 ^ 5 * l + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hM : (M : ℝ) ≤ l ^ 45 := Nat.floor_le (by positivity)
  have hM' : l ^ 45 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hxs : Real.exp (l / 4) * (100 * l ^ 402) ≤ n := by
    calc _ ≤ Real.exp (l / 4) * Real.exp (3 / 4 * l) := by gcongr
      _ = n := by rw [← Real.exp_add, show l / 4 + 3 / 4 * l = l by ring, hln']
  have hss := dense_sum_bounds (n := n) (m := m) (c := c) hp hl0 (fun i =>
    ⟨by have := (hc i).1; have he : 0 ≤ d i / l ^ 7 := by unfold d; positivity
        change _ ≤ d i; linarith, (hc i).2⟩)
  refine ⟨m, A, M, κ, c, ⟨hln, by linarith, hp, hp1, hm, hk, ?_, ?_, by linarith, ht1, ht2, ht3,
    ?_, ?_, ?_, ?_⟩, hn1, ha, hM, ?_, ?_, hk1, by linarith, ?_⟩
  · linarith [le_mul_of_one_le_right (Real.exp_pos (l / 4)).le (one_le_pow₀ hl1 (n := 402))]
  · linarith [mul_le_mul_of_nonneg_right (by linarith : 1 ≤ (A : ℝ)) hn0.le,
      show 0 < Real.exp (l / 4) * l ^ 402 by positivity]
  · intro i hi
    have h1 := hd' i hi
    have h2 := hc i
    change l ^ 30 ≤ d i ∧ d i ≤ n ∧ |2 * (c i : ℝ) - (d i - d i / l ^ 7)| ≤ 4 ∧ _ ≤ d i
    refine ⟨by linarith [hpw 30 40 (by omega), pow_pos hl0 30], hdn _, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · linarith [div_nonneg (by linarith [pow_pos hl0 40] : 0 ≤ d i) (pow_pos hl0 7).le]
  · have h1 := hc (m - 1)
    have h2 := hdiv (d (m - 1)) (by unfold d; positivity)
    rw [← hdt] at hml hmu
    have h3 : 0 < d (m - 1) := by unfold d; positivity
    constructor <;> apply Nat.cast_le (α := ℝ) |>.mp <;>
      linarith [hpw 1 40 (by omega), hpw 40 45 (by omega), pow_pos hl0 40,
        (show 0 ≤ d (m - 1) / l ^ 7 by positivity), show l ^ 1 = l by ring]
  · have he : p / 2 ^ (m + 1) * n = p * n / 2 ^ (m + 1) := by ring
    linarith [hss.2, hdiv (p * n) (by positivity), hpw 360 400 (by omega),
      pow_le_pow_right₀ hl1 (by norm_num : 40 ≤ 360)]
  · linarith [hss.1, hpw 45 400 (by omega), pow_pos hl0 45]
  · linarith [hpw 390 400 (by omega), pow_pos hl0 390]
  · linarith [hpw 400 401 (by omega), pow_pos hl0 400]
  · exact Nat.cast_le (α := ℝ) |>.mp (by linarith [hpw 360 402 (by omega), pow_pos hl0 360])

end MathlibExt.GraphTheory.HamiltonCyclePacking
