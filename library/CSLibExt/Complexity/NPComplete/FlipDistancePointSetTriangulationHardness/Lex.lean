/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Descent
public import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Order.OrderClosed

/-!
# Symbolic cubic perturbations

The sign near zero from the right is determined by the first nonzero coefficient.
For a finite family the same parameter works in every comparison. Only the coefficient
tests, not the parameter, have to be computed in the reduction.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Filter Topology

/-- One entry is strictly above zero and all preceding entries are zero. -/
def leading {R : Type} [Zero R] [LT R] (a b c d : R) :=
  0 < a ∨ a = 0 ∧ (0 < b ∨ b = 0 ∧ (0 < c ∨ c = 0 ∧ 0 < d))

private theorem step_sign (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < a + x * f x ↔ 0 < a ∨ a = 0 ∧ 0 < f x := by
  have ht : Tendsto (fun x => a + x * f x) (𝓝[>] 0) (𝓝 a) := by
    have h : Continuous (fun x : ℝ => a + x * f x) := continuous_const.add (continuous_id.mul hf)
    simpa only [zero_mul,add_zero] using (h.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  rcases lt_trichotomy a 0 with h | rfl | h
  · filter_upwards [ht.eventually (eventually_lt_nhds h)] with x hx
    exact iff_of_false (not_lt_of_ge hx.le) (by simp [h.not_gt,h.ne])
  · filter_upwards [eventually_mem_nhdsWithin] with x hx
    simpa only [zero_add, lt_self_iff_false, true_and, false_or] using
      (mul_pos_iff_of_pos_left (show 0 < x from hx) (b := f x))
  · filter_upwards [ht.eventually (eventually_gt_nhds h)] with x hx
    exact iff_of_true hx (.inl h)

/-- For all sufficiently small positive `x`, the cubic is positive exactly when
its first nonzero coefficient is positive. Both tests fail for the zero polynomial. -/
theorem cubic_sign (a b c d : ℝ) : ∀ᶠ x in 𝓝[>] (0 : ℝ),
    0 < a + x * (b + x * (c + x * d)) ↔ leading a b c d := by
  have hc : Continuous (fun x : ℝ => c + x*d) := continuous_const.add
    (continuous_id.mul continuous_const)
  have hb : Continuous (fun x : ℝ => b + x*(c + x*d)) := continuous_const.add
    (continuous_id.mul hc)
  filter_upwards [step_sign a hb, step_sign b hc, step_sign c (continuous_const (y := d))]
    with x h₁ h₂ h₃
  rw [h₁,h₂,h₃,leading]

/-- If `b`, `c`, and `d` are not all zero, the original or negated tuple passes the test. -/
theorem leading_or_neg (a b c d : ℝ) (h : b = 0 → c = 0 → d = 0 → False) :
    leading a b c d ∨ leading (-a) (-b) (-c) (-d) := by
  simp only [leading, neg_pos, neg_eq_zero]
  grind

/-- The test commutes with casting an integer tuple to the reals. -/
theorem leading_cast (a b c d : ℤ) :
    leading (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ) ↔ leading a b c d := by
  simp only [leading, Int.cast_pos, Int.cast_eq_zero]

/-- Positive common scaling preserves the test. -/
theorem leading_scale {r : ℝ} (h : 0 < r) (a b c d : ℝ) :
    leading (r*a) (r*b) (r*c) (r*d) ↔ leading a b c d := by
  simp only [leading, mul_pos_iff_of_pos_left h, mul_eq_zero, h.ne', false_or]

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
