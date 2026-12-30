/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.KusminLandau
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cancellation in the alternating logarithmic phase

Above the truncation point the consecutive phase increments increase towards a half-integer.
Kusmin–Landau therefore gives a bound independent of the length of the interval.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Finset Complex
open scoped Real

/-- Oscillatory factor in the ordered alternating series at height `t`. -/
@[expose] public def oscillation (t : ℝ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * cexp (-(↑(t * Real.log n) * I))

private def phase (t : ℝ) (n : ℕ) : ℝ := n / 2 - t / (2 * π) * Real.log n

private lemma ephase (t : ℝ) (n : ℕ) :
    cexp (2 * (π : ℂ) * I * phase t n) = oscillation t n := by
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [oscillation, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  unfold phase
  push_cast
  field_simp
  ring

private lemma step {n : ℕ} (hn : 0 < n) (t : ℝ) :
    phase t (n + 1) - phase t n = 1 / 2 - t / (2 * π) * Real.log (1 + 1 / n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [show 1 + 1 / (n : ℝ) = (n + 1 : ℝ) / n by field_simp,
    Real.log_div (by positivity) hn'.ne']
  unfold phase
  push_cast
  ring

/-- If `0 ≤ t ≤ m` and `m` is positive, the sum of the alternating logarithmic phase
on every interval starting at `m` has norm at most `|cot (π/8)|`. -/
public theorem oscillation_sum {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) (hmt : t ≤ m) (N : ℕ) :
    ‖∑ j ∈ range N, oscillation t (m + j)‖ ≤ |Real.cot (π / 8)| := by
  cases N with
  | zero => simp
  | succ N =>
    let a (j : ℕ) := phase t (m + j)
    have he (j : ℕ) : a (j + 1) - a j =
        1 / 2 - t / (2 * π) * Real.log (1 + 1 / ((m + j : ℕ) : ℝ)) := by
      unfold a
      rw [← add_assoc, step (by omega)]
    have hmono : MonotoneOn (fun j ↦ a (j + 1) - a j) (Set.Iio N) := by
      intro i _ j _ hij
      simp only [he]
      have h0 : 0 < ((m + i : ℕ) : ℝ) := by positivity
      gcongr
    have hgap (j : ℕ) (_ : j < N) : a (j + 1) - a j ∈ Set.Icc (1 / 4 : ℝ) (1 - 1 / 4) := by
      rw [he]
      let x : ℝ := ↑(m + j : ℕ)
      have hx : 0 < x := by unfold x; positivity
      have hxt : t ≤ x := hmt.trans (by unfold x; exact_mod_cast Nat.le_add_right m j)
      have he' : Real.log (1 + 1 / x) ≤ 1 / x := by
        simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / x)
      have hl := Real.log_nonneg (show 1 ≤ 1 + 1 / x by simp [hx.le])
      have hb : t / (2 * π) * Real.log (1 + 1 / x) ≤ 1 / 4 := by
        refine (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ t / (2 * π))).trans ?_
        field_simp
        nlinarith [Real.pi_gt_three]
      exact ⟨by linarith, by linarith [mul_nonneg (by positivity : 0 ≤ t / (2 * π)) hl]⟩
    have h := Real.kusmin_landau (a := a) (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num) hmono hgap
    simp only [a, ephase, show π * (1 / 4) / 2 = π / 8 by ring] at h
    exact h.trans (le_abs_self _)

end MetaMathlibExt.ZetaTwelfthMoment
