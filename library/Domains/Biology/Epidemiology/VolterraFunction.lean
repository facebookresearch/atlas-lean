/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Volterra function

The Volterra function `g(a, x) = x - a - a log (x / a)` is the building block of the Goh–Volterra
Lyapunov functions of epidemic models. For `a, x > 0` it is nonnegative and vanishes only at
`x = a`, its derivative in `x` is `1 - a / x`, a sublevel bound `g(a, x) ≤ C` keeps `x` away from
`0` and bounded above, and `(x - a)² ≤ 2 M g(a, x)` when `a, x ≤ M`.

These declarations were first proved in `Domains/Biology/Epidemiology/SEIRGlobalStability.lean`
and keep its namespace, so their full names are unchanged.
-/

@[expose] public section

open Real Set

namespace MathlibExt.Biology.Epidemiology.SEIRVital

/-- The **Volterra function** `g(a, x) = x - a - a log (x / a)`, the building block of Goh–Volterra
Lyapunov functions: `g ≥ 0` for `a, x > 0`, with equality only at `x = a`. With the conventions
`x / 0 = 0`, `log 0 = 0` and `log y = log |y|`, it is defined for all real `a, x`; `g(0, x) = x`. -/
noncomputable def volterra (a x : ℝ) : ℝ := x - a - a * log (x / a)

theorem volterra_nonneg {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : 0 ≤ volterra a x := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx ha)) ha.le
  have e : a * (x / a - 1) = x - a := by field_simp
  rw [volterra]
  linarith

theorem volterra_eq_zero_iff {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    volterra a x = 0 ↔ x = a := by
  refine ⟨fun h => by_contra fun hne => ?_, fun h => by simp [volterra, h, div_self ha.ne']⟩
  have hne' : x / a ≠ 1 := fun h1 => hne (by rw [div_eq_one_iff_eq ha.ne'] at h1; exact h1)
  have h2 := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hx ha) hne') ha
  have e : a * (x / a - 1) = x - a := by field_simp
  rw [volterra] at h
  linarith

theorem hasDerivAt_volterra {a s : ℝ} (ha : a ≠ 0) (hs : s ≠ 0) :
    HasDerivAt (volterra a) (1 - a / s) s := by
  have hl : HasDerivAt (fun x => log (x / a)) (1 / a / (s / a)) s :=
    ((hasDerivAt_id' s).div_const a).log (div_ne_zero hs ha)
  refine (((hasDerivAt_id' s).sub_const a).sub (hl.const_mul a)).congr_deriv ?_
  field_simp

/-- A sublevel bound `g(a, x) ≤ C` keeps `x` away from `0`: `x ≥ a e^{-(C + a) / a}`. -/
theorem le_of_volterra_le {a x C : ℝ} (ha : 0 < a) (hx : 0 < x) (h : volterra a x ≤ C) :
    a * exp (-(C + a) / a) ≤ x := by
  rw [volterra] at h
  have hlog : -(C + a) / a ≤ log (x / a) := by
    rw [div_le_iff₀ ha]; nlinarith
  have := (Real.le_log_iff_exp_le (div_pos hx ha)).1 hlog
  rw [le_div_iff₀ ha] at this
  linarith

/-- A sublevel bound `g(a, x) ≤ C` bounds `x` above: `x ≤ 2 (C + a)` (from `log y ≤ y / 2`). -/
theorem le_two_mul_of_volterra_le {a x C : ℝ} (ha : 0 < a) (hx : 0 < x) (h : volterra a x ≤ C) :
    x ≤ 2 * (C + a) := by
  rw [volterra] at h
  have hy : 0 < x / a / 2 := by positivity
  have h1 := Real.log_le_sub_one_of_pos hy
  rw [Real.log_div (div_pos hx ha).ne' two_ne_zero] at h1
  have h2 : log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (x := 2) two_pos (by norm_num)
    linarith
  have h3 : a * log (x / a) ≤ a * (x / a / 2 - 1 + log 2) := by
    apply mul_le_mul_of_nonneg_left _ ha.le; linarith
  have e : a * (x / a / 2 - 1 + log 2) = x / 2 - a + a * log 2 := by field_simp
  nlinarith

/-- `(x - a)² ≤ 2 M g(a, x)` for `0 < x ≤ M`, `0 < a ≤ M`: the difference has derivative
`2 (x - a) (M - x) / x`, so it is minimal (`= 0`) at `x = a`. -/
theorem sq_le_volterra {a x M : ℝ} (ha : 0 < a) (hx : 0 < x) (haM : a ≤ M) (hxM : x ≤ M) :
    (x - a) ^ 2 ≤ 2 * M * volterra a x := by
  let φ : ℝ → ℝ := fun y => 2 * M * volterra a y - (y - a) ^ 2
  have hφa : φ a = 0 := by simp [φ, volterra, div_self ha.ne']
  have hd : ∀ y, 0 < y → HasDerivAt φ (2 * (y - a) * (M - y) / y) y := by
    intro y hy
    have := ((hasDerivAt_volterra ha.ne' hy.ne').const_mul (2 * M)).sub
      (((hasDerivAt_id' y).sub_const a).pow 2)
    convert this using 1
    field_simp
    ring
  suffices 0 ≤ φ x by simp only [φ] at this; linarith
  rcases le_total a x with hax | hxa
  · have hmono : MonotoneOn φ (Icc a x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => 2 * (y - a) * (M - y) / y)
        (convex_Icc a x)
        (fun y hy => (hd y (by linarith [hy.1])).continuousAt.continuousWithinAt)
        (fun y hy => ?_) (fun y hy => ?_) <;> rw [interior_Icc] at hy
      · exact (hd y (by linarith [hy.1])).hasDerivWithinAt
      · exact div_nonneg (mul_nonneg (by linarith [hy.1]) (by linarith [hy.2])) (by linarith [hy.1])
    linarith [hmono ⟨le_rfl, hax⟩ ⟨hax, le_rfl⟩ hax]
  · have hanti : AntitoneOn φ (Icc x a) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y => 2 * (y - a) * (M - y) / y)
        (convex_Icc x a)
        (fun y hy => (hd y (by linarith [hy.1])).continuousAt.continuousWithinAt)
        (fun y hy => ?_) (fun y hy => ?_) <;> rw [interior_Icc] at hy
      · exact (hd y (by linarith [hy.1])).hasDerivWithinAt
      · exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith [hy.2]) (by linarith [hy.2]))
          (by linarith [hy.1])
    linarith [hanti ⟨le_rfl, hxa⟩ ⟨hxa, le_rfl⟩ hxa]

end MathlibExt.Biology.Epidemiology.SEIRVital
