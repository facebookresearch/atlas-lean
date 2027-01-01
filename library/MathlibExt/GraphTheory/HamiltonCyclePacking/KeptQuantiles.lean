/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.GapDense

import MathlibExt.GraphTheory.HamiltonCyclePacking.BinomialTail
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogMoments
import Mathlib.Tactic

/-!
# Quantiles for the retained pairs of a star
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/- The cumulative mass grows by at most a fixed factor in the upper tail of the missing count. -/
private theorem kept_succ {m s : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1)
    (hs : (m : ℝ) - s ≤ 100 * (m * (1 - p))) (hs' : (m : ℝ) ≤ 2 * (s + 1)) :
    binC m p (s + 1) ≤ Real.exp 8 * binC m p s := by
  have hw := binW_nonneg h0 h1.le (m := m) s
  have hc := binW_le_binC h0 h1.le (m := m) s
  have hstep : binW m p (s + 1) ≤ 200 * binW m p s := by
    rcases lt_or_ge s m with h | h
    · have hq : 0 < 1 - p := by linarith
      have ha : (m - (s : ℝ)) * p ≤ 200 * ((s + 1) * (1 - p)) := by
        have hh : (s : ℝ) ≤ m := by exact_mod_cast h.le
        linarith [mul_le_mul_of_nonneg_right hs' hq.le,
          mul_le_of_le_one_right (show 0 ≤ (m : ℝ) - s by linarith) h1.le]
      apply le_of_mul_le_mul_right _ (show 0 < ((s : ℝ) + 1) * (1 - p) by positivity)
      rw [binW_succ h]
      linarith [mul_le_mul_of_nonneg_left ha hw]
    · rw [binW_eq_zero (by omega)]
      positivity
  have he : 201 ≤ Real.exp 8 := by
    have h8 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) 8
    rw [← Real.exp_nat_mul] at h8
    norm_num at h8
    linarith
  rw [binC_succ]
  linarith [mul_le_mul_of_nonneg_right he (hw.trans hc)]

/-- For `l ≥ 10000`, `0 ≤ p < 1` and `2l / 5 ≤ m (1 - p) ≤ m / 200`, some `t` has cumulative
binomial weight at least `exp (-15l / 16)` and that at `t + ⌊l / 1000⌋ + 1` is at most
`exp (-7l / 8)`. -/
theorem kept_quantiles {m : ℕ} {p l : ℝ} (hl : 10000 ≤ l) (h0 : 0 ≤ p) (h1 : p < 1)
    (hlo : 2 / 5 * l ≤ m * (1 - p)) (hhi : 200 * (m * (1 - p)) ≤ (m : ℝ)) :
    ∃ t : ℕ, Real.exp (-(15 / 16 * l)) ≤ binC m p t ∧
      binC m p (t + ⌊l / 1000⌋₊ + 1) ≤ Real.exp (-(7 / 8 * l)) := by
  classical
  let d := m * (1 - p)
  have hd : 0 < d := by unfold d; linarith
  let b := Real.exp (-(15 / 16 * l))
  have hb : b ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hex : ∃ t, b ≤ binC m p t := ⟨m, by rwa [binC_self]⟩
  let t := Nat.find hex
  have ht : b ≤ binC m p t := Nat.find_spec hex
  have ht' : (m : ℝ) - 41 * d < t := by
    by_contra! hbad
    have hs := sum_binW_deviation_general (m := m) (M := 50 * d) (s := 40 * d)
      h0 h1.le (by positivity) (.inr (by unfold d at *; linarith)) (by positivity) (by linarith)
    have he : (40 * d) ^ 2 / (4 * (50 * d)) = 8 * d := by field_simp; ring
    rw [he] at hs
    have h2 : binC m p t ≤ 2 * Real.exp (-(8 * d)) := by
      refine le_trans (sum_le_sum fun i _ => ?_) hs
      have hnn := binW_nonneg h0 h1.le (m := m) i
      by_cases hi : i ≤ t
      · have hi' : (i : ℝ) ≤ t := by exact_mod_cast hi
        have h3 : 40 * d ≤ |(i : ℝ) - p * m| := by
          have h4 : p * m = m - d := by unfold d; ring
          exact le_abs.mpr (.inr (by linarith))
        rw [ite_eq_left hi, ite_eq_left h3]
      · rw [ite_eq_right hi]; split_ifs <;> first | exact hnn | exact le_rfl
    have h3 : 2 * Real.exp (-(8 * d)) < b := by
      calc 2 * Real.exp (-(8 * d)) ≤ Real.exp 1 * Real.exp (-(8 * d)) := by
            gcongr; linarith [Real.add_one_le_exp 1]
        _ < _ := by rw [← Real.exp_add]; exact Real.exp_lt_exp.mpr (by unfold d; linarith)
    exact absurd (ht.trans h2) h3.not_ge
  have ht0 : 0 < t := by
    apply Nat.cast_pos (α := ℝ) |>.mp
    unfold d at ht'; linarith
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero ht0.ne'
  have hmin : binC m p s < b := not_le.mp (Nat.find_min hex (show s < t by omega))
  rw [hs] at ht'
  push_cast at ht'
  have hinc (j : ℕ) : binC m p (s + j) ≤ Real.exp (8 * j) * b := by
    induction j with
    | zero => simpa using hmin.le
    | succ j ih =>
      have h2 : binC m p (s + j + 1) ≤ Real.exp 8 * binC m p (s + j) := by
        apply kept_succ h0 h1 <;> unfold d at ht' <;> push_cast <;>
          linarith [Nat.cast_nonneg (α := ℝ) j]
      rw [← add_assoc]
      refine h2.trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans (le_of_eq ?_))
      rw [← mul_assoc, ← Real.exp_add]
      push_cast; ring_nf
  refine ⟨t, ht, ?_⟩
  rw [show t + ⌊l / 1000⌋₊ + 1 = s + (⌊l / 1000⌋₊ + 2) by omega]
  refine (hinc _).trans ?_
  unfold b
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  push_cast
  linarith [Nat.floor_le (show 0 ≤ l / 1000 by linarith)]

end MathlibExt.GraphTheory.HamiltonCyclePacking
