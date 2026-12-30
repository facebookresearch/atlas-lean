/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.IrrationalIncrements
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Arithmetic and quadratic progressions with an omitted interval

Uniform distribution modulo one supplies fractional parts near either end
of the unit interval. Thus avoiding a scaled interval after arbitrary
integer shifts forces the nonconstant coefficients of a quadratic to be
rational.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

private theorem fract_window {u : ℕ → ℝ} (hu : Real.UniformlyDistributedModOne u)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ n, a ≤ Int.fract (u n) ∧ Int.fract (u n) < b := by
  obtain ⟨N, hN⟩ := ((hu a b ha hab hb).eventually_const_lt (sub_pos.mpr hab)).exists
  by_contra! h
  have he : ((Finset.range N).filter (fun n => a ≤ Int.fract (u n) ∧ Int.fract (u n) < b)) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun n hn =>
      let hh := (Finset.mem_filter.mp hn).2
      (h n hh.1).not_gt hh.2
  simp [he] at hN

private theorem shift_into_unit {u : ℕ → ℝ} (hu : Real.UniformlyDistributedModOne u)
    {s : ℝ} (hs : s ≠ 0) : ∃ (r : ℤ) (n : ℕ), s * (r + u n) ∈ Set.Ioo (0 : ℝ) 1 := by
  let δ := min 1 (1 / |s|)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := min_le_left _ _
  have hs' : |s| * δ ≤ 1 := (le_div_iff₀' (abs_pos.mpr hs)).mp (min_le_right _ _)
  rcases lt_or_gt_of_ne hs with hn | hp
  · obtain ⟨n, h1, h2⟩ := fract_window hu (a := 1 - δ / 2) (b := 1)
      (by linarith) (by linarith) le_rfl
    refine ⟨-⌊u n⌋ - 1, n, ?_⟩
    rw [show ((-⌊u n⌋ - 1 : ℤ) : ℝ) + u n = Int.fract (u n) - 1 by
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_one, Int.fract]; ring]
    rw [abs_of_neg hn] at hs'
    exact ⟨mul_pos_of_neg_of_neg hn (by linarith),
      by nlinarith [mul_le_mul_of_nonpos_left h1 hn.le]⟩
  · obtain ⟨n, h1, h2⟩ := fract_window hu (a := δ / 2) (b := δ)
      (by linarith) (by linarith) hd'
    refine ⟨-⌊u n⌋, n, ?_⟩
    rw [Int.cast_neg, neg_add_eq_sub, ← Int.fract]
    rw [abs_of_pos hp] at hs'
    exact ⟨mul_pos hp (by linarith), (mul_lt_mul_of_pos_left h2 hp).trans_le hs'⟩

/-- If integer translates of the integer multiples of `a` avoid `(0,1)`
after scaling by nonzero `s`, a nonzero integer times `a` is an integer,
by `Real.uniformlyDistributedModOne_nat_mul_iff`. -/
theorem rational_step {a s : ℝ} (hs : s ≠ 0)
    (h : ∀ r n : ℤ, s * (r + n * a) ∉ Set.Ioo (0 : ℝ) 1) :
    ∃ d p : ℤ, d ≠ 0 ∧ d * a = (p : ℝ) := by
  by_cases ha : Irrational a
  · obtain ⟨r, n, hn⟩ := shift_into_unit ((Real.uniformlyDistributedModOne_nat_mul_iff a).mpr ha) hs
    exact (h r n (by simpa using hn)).elim
  rw [irrational_iff_ne_rational] at ha
  push Not at ha
  obtain ⟨p, d, hd, he⟩ := ha
  exact ⟨d, p, hd, by rw [he, mul_div_cancel₀ _ (by exact_mod_cast hd)]⟩

/-- If all integer translates of `a n² + b n + c` for integer `n` avoid
`(0,1)` after scaling by a nonzero real `s`, the coefficients `a,b` have
a common nonzero integer denominator. Use
`Real.uniformlyDistributedModOne_quadratic` for irrational `a`, then
`Real.uniformlyDistributedModOne_of_tendsto_sub` on a progression. -/
theorem rational_quadratic {a b c s : ℝ} (hs : s ≠ 0)
    (h : ∀ r n : ℤ, s * (r + (a * n ^ 2 + b * n + c)) ∉ Set.Ioo (0 : ℝ) 1) :
    ∃ d p q : ℤ, d ≠ 0 ∧ d * a = (p : ℝ) ∧ d * b = (q : ℝ) := by
  by_cases ha : Irrational a
  · obtain ⟨r, n, hn⟩ := shift_into_unit (Real.uniformlyDistributedModOne_quadratic ha b c) hs
    exact (h r n (by simpa using hn)).elim
  rw [irrational_iff_ne_rational] at ha
  push Not at ha
  obtain ⟨p, d, hd, ha⟩ := ha
  have he : (d : ℝ) * a = (p : ℝ) := by rw [ha, mul_div_cancel₀ _ (by exact_mod_cast hd)]
  by_cases hb : Irrational b
  · have hu : Real.UniformlyDistributedModOne (fun n : ℕ => (d : ℝ) * b * n + c) := by
      apply Real.uniformlyDistributedModOne_of_tendsto_sub (hb.intCast_mul hd)
      exact tendsto_const_nhds.congr fun n => by push_cast; ring
    obtain ⟨r, n, hn⟩ := shift_into_unit hu hs
    apply (h (r - p * d * n ^ 2) (d * n)).elim
    convert hn using 2
    push_cast
    linear_combination ((d : ℝ) * n ^ 2) * he
  rw [irrational_iff_ne_rational] at hb
  push Not at hb
  obtain ⟨q, e, he', hb⟩ := hb
  have hf : (e : ℝ) * b = (q : ℝ) := by rw [hb, mul_div_cancel₀ _ (by exact_mod_cast he')]
  refine ⟨d * e, e * p, d * q, mul_ne_zero hd he', ?_, ?_⟩
  · push_cast
    linear_combination (e : ℝ) * he
  · push_cast
    rw [mul_assoc, hf]

/-- For every real `u` and `0 < s < 1`, the progression `u + r * s` with
`r` ranging over all integers meets `(0,1)`, by `abs_sub_round`. -/
theorem step_hits_unit {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (u : ℝ) :
    ∃ r : ℤ, u + r * s ∈ Set.Ioo (0 : ℝ) 1 := by
  let x := (1 / 2 - u) / s
  have h' : |(x - round x) * s| ≤ 1 / 2 * s := by
    rw [abs_mul, abs_of_pos hs.1]
    exact mul_le_mul_of_nonneg_right (abs_sub_round x) hs.1.le
  rw [sub_mul, show x * s = _ from div_mul_cancel₀ _ hs.1.ne'] at h'
  exact ⟨round x, by constructor <;> linarith [(abs_le.mp h').1, (abs_le.mp h').2, hs.2]⟩

end MathlibExt.Dynamics.IndefiniteValues
