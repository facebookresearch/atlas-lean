/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clipped quadratic interpolation for Armijo search

Let a differentiable upper branch have a negative derivative, and let the sufficient-decrease
coefficient be `α < 1`. Then the line search stops on every lower objective that agrees with the
branch at the starting point. For `α = 1` it need not stop: with `F t = φ t = t ^ 2 - t` every trial
`t > 0` fails. The lower objective is not assumed to be differentiable. This is the search in
Martínez–Andreani–Martínez, BMC Bioinformatics 8
(2007), 306, Methods, Algorithm A1, Step 3 and Eq. (7), doi:10.1186/1471-2105-8-306.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MathlibExt.Analysis.Optimization.QuadraticBacktracking

/-- Armijo test on the objective `F`, with the derivative `s` supplied by an active
upper branch. The parameter `t` is measured along the fixed search line. -/
def Accepts (F : ℝ → ℝ) (s α t : ℝ) : Prop := F t ≤ F 0 + α * t * s

/-- The interpolation point of Eq. (7), for `t ≥ 0` clipped to `[t/10,t/2]`. The paper's
zero-denominator fallback before clipping is `1/2`. For a failed positive trial with a negative
derivative and `α < 1`, the denominator is strictly positive. -/
noncomputable def nextTrial (F : ℝ → ℝ) (s t : ℝ) : ℝ :=
  let a := F t - F 0 - s * t
  let z := if a = 0 then 1 / 2 else -s * t ^ 2 / (2 * a)
  max (t / 10) (min (t / 2) z)

/-- For `α < 1`, the denominator in Eq. (7) is positive after an unsuccessful positive trial along
a descent line. In particular the trial parabola has positive quadratic coefficient. -/
theorem failed_trial_denominator_pos {F : ℝ → ℝ} {s α t : ℝ} (hs : s < 0) (hα : α < 1)
    (ht : 0 < t) (hf : ¬ Accepts F s α t) : 0 < F t - F 0 - s * t := by
  have hg : F 0 + α * t * s < F t := lt_of_not_ge hf
  have h := mul_pos (sub_pos.mpr hα) (mul_pos ht (neg_pos.mpr hs))
  nlinarith

/-- Clipping keeps a nonnegative trial within the two fractions of the current length. -/
theorem nextTrial_bounds (F : ℝ → ℝ) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    t / 10 ≤ nextTrial F s t ∧ nextTrial F s t ≤ t / 2 := by
  unfold nextTrial
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Trial lengths, starting at one and using Eq. (7) after each failed point. Only the
prefix ending at the first accepted trial is used by the search. -/
noncomputable def trial (F : ℝ → ℝ) (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => nextTrial F s (trial F s n)

/-- Each trial is positive and the length of trial `n` is at most `2⁻ⁿ`. -/
theorem trial_bounds (F : ℝ → ℝ) (s : ℝ) (n : ℕ) :
    0 < trial F s n ∧ trial F s n ≤ (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num [trial]
  | succ n ih =>
    obtain ⟨hl, hu⟩ := nextTrial_bounds F s ih.1.le
    exact ⟨(div_pos ih.1 (by norm_num)).trans_le hl,
      hu.trans (by rw [pow_succ]; linarith [ih.2])⟩

private theorem trial_tendsto_right (F : ℝ → ℝ) (s : ℝ) :
    Tendsto (trial F s) atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨squeeze_zero (fun n => (trial_bounds F s n).1.le) (fun n => (trial_bounds F s n).2)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)),
    Eventually.of_forall fun n => (trial_bounds F s n).1⟩

/-- If the objective agrees at zero with a differentiable upper branch of negative derivative and
`α < 1`, then some finite clipped trial passes the envelope test. This is the single-search part of
Theorem 1 of Martínez–Andreani–Martínez (2007); no derivative of `F` is required. -/
theorem exists_accepted {F φ : ℝ → ℝ} {s α : ℝ} (hφ : HasDerivAt φ s 0)
    (hF : ∀ t, F t ≤ φ t) (hzero : F 0 = φ 0) (hs : s < 0) (hα : α < 1) :
    ∃ n, Accepts F s α (trial F s n) := by
  have hlimit := hφ.tendsto_slope_zero_right.comp (trial_tendsto_right F s)
  have hlim : s < α * s := by simpa only [one_mul] using (mul_lt_mul_of_neg_right hα hs)
  have he : ∀ᶠ n in atTop, ((trial F s n)⁻¹ • (φ (0 + trial F s n) - φ 0)) < α * s :=
    hlimit.eventually_lt_const hlim
  obtain ⟨n, hn⟩ := he.exists
  have ht := (trial_bounds F s n).1
  have hh : (φ (trial F s n) - φ 0) / trial F s n < α * s := by
    simpa only [zero_add, smul_eq_mul, div_eq_inv_mul] using hn
  have hφt := (div_lt_iff₀ ht).mp hh
  refine ⟨n, ?_⟩
  unfold Accepts
  nlinarith [hF (trial F s n)]

/-- The first acceptable index, not an arbitrary bounded trial or an arbitrary accepted point. -/
noncomputable def firstAccepted {F : ℝ → ℝ} {s α : ℝ}
    (h : ∃ n, Accepts F s α (trial F s n)) : ℕ := by
  classical
  exact Nat.find h

/-- The returned trial is admissible; all preceding trials fail. -/
theorem firstAccepted_spec {F : ℝ → ℝ} {s α : ℝ}
    (h : ∃ n, Accepts F s α (trial F s n)) :
    Accepts F s α (trial F s (firstAccepted h)) ∧
      ∀ n < firstAccepted h, ¬ Accepts F s α (trial F s n) := by
  classical
  unfold firstAccepted
  exact ⟨Nat.find_spec h, fun _ hn => Nat.find_min h hn⟩

/-- Any accepted positive step with positive sufficient-decrease constant and negative supplied
slope strictly decreases the tested objective. -/
theorem strict_decrease {F : ℝ → ℝ} {s α t : ℝ} (hs : s < 0) (hα : 0 < α)
    (ht : 0 < t) (h : Accepts F s α t) : F t < F 0 :=
  h.trans_lt (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (mul_pos hα ht) hs))

end MathlibExt.Analysis.Optimization.QuadraticBacktracking
