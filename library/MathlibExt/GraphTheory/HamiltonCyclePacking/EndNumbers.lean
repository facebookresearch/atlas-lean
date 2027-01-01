/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.EndLaw

import MathlibExt.GraphTheory.HamiltonCyclePacking.LogPacking
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Sampling parameters at the dense end
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

variable {n : ℕ} {l r q : ℝ}

/-- Under the stated growth conditions on `l = log n`, a rate `q` with `0.49 l ≤ qn ≤ l ^ 70`
factors as `r s` with `EndSize` and retained scale `r (1 - s) n` between `l ^ 400 / 2` and
`l ^ 400`. -/
theorem end_size (hn : 100 ≤ n) (hlq : l = Real.log n) (hl : 10 ^ 12 ≤ l)
    (hx : Real.exp 40000 ≤ l) (hs : l ^ 402 ≤ (n : ℝ))
    (hq : 49 / 100 * l ≤ q * n) (hq' : q * n ≤ l ^ 70) :
    ∃ (m : ℕ) (r s : ℝ), EndSize n m l r s ∧ q = r * s ∧ l ^ 70 ≤ (1 - r) * n ∧
      l ^ 70 ≤ r * n ∧ l ^ 400 / 2 ≤ r * (1 - s) * n ∧ r * (1 - s) * n ≤ l ^ 400 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hq0 : 0 < q := pos_of_mul_pos_left (by linarith : 0 < q * n) hn0.le
  let r := l ^ 400 / n
  let s := q / r
  have hr : 0 < r := by unfold r; positivity
  have hD : r * n = l ^ 400 := div_mul_cancel₀ _ hn0.ne'
  have hqrs : q = r * s := (mul_div_cancel₀ q hr.ne').symm
  have hp : r * (1 - s) * n = l ^ 400 - q * n := by rw [mul_sub, mul_one, sub_mul, ← hqrs, hD]
  have hsq : s * l ^ 400 = q * n := by rw [← hD, ← mul_assoc, mul_comm s, ← hqrs]
  have hstep (i j : ℕ) (h : i + 1 ≤ j) := layer_step hl h
  have h70 := hstep 70 400 (by omega)
  have h71 := hstep 71 400 (by omega)
  have h203 := hstep 203 400 (by omega)
  have h202 := hstep 202 400 (by omega)
  have h402 := hstep 400 402 (by omega)
  have h72 := hstep 71 72 (by omega)
  have h1 : 1 ≤ l ^ 70 := one_le_pow₀ hl1
  have h2 : l ^ 70 ≤ l ^ 71 := pow_le_pow_right₀ hl1 (by norm_num)
  have h3 : l ^ 71 ≤ l ^ 202 := pow_le_pow_right₀ hl1 (by norm_num)
  have h4 : l ≤ l ^ 70 := le_self_pow₀ hl1 (by norm_num)
  have hs0 : 0 < s := by unfold s; positivity
  have hs1 : s ≤ 1 := by apply le_of_mul_le_mul_right _ (show 0 < l ^ 400 by positivity); linarith
  have hr1 : r ≤ 1 := by apply le_of_mul_le_mul_right _ hn0; linarith
  let m := ⌊l ^ 400 - l ^ 202⌋₊
  have hm1 : (m : ℝ) ≤ l ^ 400 - l ^ 202 := Nat.floor_le (by linarith)
  have hm2 : l ^ 400 - l ^ 202 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm3 : 9 / 10 * l ^ 400 ≤ m := by linarith
  have hm4 : (m : ℝ) * s ≤ l ^ 70 := by
      linarith [mul_le_mul_of_nonneg_right hm1 hs0.le, mul_pos (pow_pos hl0 202) hs0]
  have he : s * (l ^ 400 + l ^ 202 - m) * Real.exp 40000 ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < l ^ 400 by positivity)
    calc _ = (s * l ^ 400) * (l ^ 400 + l ^ 202 - m) * Real.exp 40000 := by ring
      _ ≤ l ^ 70 * (3 * l ^ 202) * l := by
        have hz : 0 ≤ l ^ 400 + l ^ 202 - m := by linarith
        gcongr <;> linarith
      _ = 3 * l ^ 273 := by ring
      _ ≤ _ := by linarith [hstep 273 400 (by omega), pow_pos hl0 273]
  have hdev : √(l ^ 400 * l) ≤ l ^ 201 := by
    rw [Real.sqrt_le_iff, ← pow_mul, ← pow_succ]
    exact ⟨by positivity, pow_le_pow_right₀ hl1 (by norm_num)⟩
  have hmx : r * s * n * Real.exp 1 - 1 * l ^ 71 ≤ -(4 * l) := by
    rw [← hqrs]
    have h5 : q * n * Real.exp 1 ≤ l ^ 70 * 3 := by gcongr; linarith [Real.exp_one_lt_d9]
    linarith [hstep 70 71 (by omega)]
  have hmargin : EndMargin l (r * (1 - s)) n := by
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    rw [hp, show l ^ 400 - q * n - l ^ 400 = -(q * n) by ring, abs_neg,
      abs_of_pos (mul_pos hq0 hn0)]
    linarith
  refine ⟨m, r, s, ⟨hn, hlq, hl, hr, hr1, hs0, hs1, hD, by linarith, ?_, hm1, he, ?_,
    by linarith, hmx, hmargin⟩, hqrs, ?_, by linarith, by linarith, by linarith⟩
  · linarith [hstep 201 202 (by omega), one_le_pow₀ hl1 (n := 201)]
  · linarith [mul_le_mul_of_nonneg_right hm3 hs0.le]
  · rw [sub_mul, one_mul]; linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
