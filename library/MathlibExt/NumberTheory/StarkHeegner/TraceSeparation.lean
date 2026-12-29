/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.UnitIndependence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The collision alternative for the two-logarithm determinant

The two quadratic units have integral traces, as do all their powers. This gives a particularly
simple Liouville estimate when the additive parameters collide in a short rectangle.
-/

namespace MetaMathlibExt.StarkHeegner

open Real

/-- **Integer traces of all powers.** If $u>0$ and $u+u^{-1}$ is an integer, then
$u^n+u^{-n}$ is an integer for every $n\ge0$.

Source: [OpenMaths, *Two logarithms II: explicit lower bounds*
(§4, (7.9))][openmaths2026twologsii]. This is the trace recurrence for the fixed-unit case. -/
public theorem trace_powers {u : ℝ} (hu : 0 < u) {T : ℤ} (ht : u + u⁻¹ = T) (n : ℕ) :
    ∃ z : ℤ, u ^ n + (u ^ n)⁻¹ = z := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨2, by norm_num⟩
  | one => exact ⟨T, by simpa only [pow_one] using ht⟩
  | more n ha hb =>
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    refine ⟨T * b - a, ?_⟩
    push_cast
    rw [← ht, ← ha, ← hb, pow_succ, pow_succ]
    field_simp [hu.ne']
    ring

private lemma trace_gap {x y : ℝ} (hx : 1 < x) (hy : 1 < y) (hne : x ≠ y)
    (hxi : ∃ a : ℤ, x + x⁻¹ = a) (hyi : ∃ b : ℤ, y + y⁻¹ = b) : 1 ≤ |x - y| := by
  obtain ⟨a, ha⟩ := hxi
  obtain ⟨b, hb⟩ := hyi
  have hp : 1 < x * y := one_lt_mul_of_lt_of_le hx hy.le
  have hf : 0 < 1 - (x * y)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  have he : ((a - b : ℤ) : ℝ) = (x - y) * (1 - (x * y)⁻¹) := by
    push_cast
    rw [← ha, ← hb]
    field_simp
    ring
  have hz : a - b ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at he
    exact mul_ne_zero (sub_ne_zero.mpr hne) hf.ne' he.symm
  have h1 : (1 : ℝ) ≤ |((a - b : ℤ) : ℝ)| := by exact_mod_cast (abs_pos.mpr hz : (1 : ℤ) ≤ _)
  rw [he, abs_mul, abs_of_pos hf] at h1
  exact h1.trans (mul_le_of_le_one_right (abs_nonneg _)
    (by linarith [inv_pos.mpr (zero_lt_one.trans hp)]))

private lemma one_div_le_log_gap {x y : ℝ} (hpos : 0 < y) (hxy : y ≤ x) (hgap : 1 ≤ x - y) :
    1 / x ≤ log x - log y := by
  have hxp := hpos.trans_le hxy
  have h := log_le_sub_one_of_pos (div_pos hpos hxp)
  rw [log_div hpos.ne' hxp.ne'] at h
  have h' : 1 / x ≤ 1 - y / x := by
    apply (div_le_iff₀ hxp).mpr
    rw [sub_mul, div_mul_cancel₀ _ hxp.ne', one_mul]
    exact hgap
  linarith only [h, h']

/-- **Unbounded trace separation for the fixed units.** Set $E=\log((5+\sqrt{21})/2)$ and
$H=\log(23+4\sqrt{33})$. For all positive integers $a,q$, one has
$\log|aE-qH|\ge-\max(aE,qH)$. This bound is linear in the coefficients, not logarithmic.

Source: [OpenMaths, *Two logarithms II: explicit lower bounds* (§4, (7.9))][openmaths2026twologsii].
Here integer traces suffice for the Liouville step. -/
public theorem unit_trace_separation (a q : ℕ) (ha : 0 < a) (hq : 0 < q) :
    let X := a * log ((5 + sqrt 21) / 2)
    let Y := q * log (23 + 4 * sqrt 33);
    -(max X Y) ≤ log (abs (X - Y)) := by
  intro X Y
  let u := (5 + sqrt 21) / 2
  let v := 23 + 4 * sqrt 33
  have hu : 1 < u := by dsimp [u]; linarith [sqrt_nonneg 21]
  have hv : 1 < v := by dsimp [v]; linarith [sqrt_nonneg 33]
  have hT : u + u⁻¹ = (5 : ℤ) := by
    field_simp [show u ≠ 0 by positivity]
    dsimp [u]
    push_cast
    linear_combination 1 / 4 * sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
  have hS : v + v⁻¹ = (46 : ℤ) := by
    field_simp [show v ≠ 0 by positivity]
    dsimp [v]
    push_cast
    linear_combination 16 * sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)
  have hX : log (u ^ a) = X := log_pow u a
  have hY : log (v ^ q) = Y := log_pow v q
  have hne : X ≠ Y := positive_unit_logs_ne a q ha hq
  have hx := one_lt_pow₀ hu ha.ne'
  have hy := one_lt_pow₀ hv hq.ne'
  have hg := trace_gap hx hy (fun h ↦ hne (hX ▸ hY ▸ congrArg log h))
    (trace_powers (zero_lt_one.trans hu) hT a) (trace_powers (zero_lt_one.trans hv) hS q)
  apply (le_log_iff_exp_le (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr
  rcases le_total (u^a) (v^q) with h | h
  · have hle : X ≤ Y := hX ▸ hY ▸ log_le_log (zero_lt_one.trans hx) h
    rw [max_eq_right hle, exp_neg, ← hY, exp_log (zero_lt_one.trans hy), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hY ▸ hle)), ← one_div]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hg
    exact hX ▸ one_div_le_log_gap (zero_lt_one.trans hx) h hg
  · have hle : Y ≤ X := hX ▸ hY ▸ log_le_log (zero_lt_one.trans hy) h
    rw [max_eq_left hle, exp_neg, ← hX, exp_log (zero_lt_one.trans hx),
      abs_of_nonneg (sub_nonneg.mpr (hX ▸ hle)), ← one_div]
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hg
    exact hY ▸ one_div_le_log_gap (zero_lt_one.trans hy) h hg

/-- **Two-logarithm estimate in the collision case.** Put $B=\max(10,\log(a/8+q/4))$.
Suppose positive integers $r,s\le5000B$ satisfy $rq=sa$. For $E=\log((5+\sqrt{21})/2)$,
$H=\log(23+4\sqrt{33})$, one has $\log|aE-qH|\ge-11059200 B^2$ without an upper bound on $a,q$.

Source: [OpenMaths, *Two logarithms II: explicit lower bounds*
(§4, (7.9))][openmaths2026twologsii]. -/
public theorem collision_log_bound {a q r s : ℕ} (ha : 0 < a) (hq : 0 < q)
    (hr : 0 < r) (hs : 0 < s) (he : r * q = s * a) :
    let B := max 10 (log ((a : ℝ) / 8 + q / 4))
    let E := log ((5 + sqrt 21) / 2)
    let H := log (23 + 4 * sqrt 33)
    (r : ℝ) ≤ 5000 * B → (s : ℝ) ≤ 5000 * B →
      -(11059200 * B ^ 2) ≤ log |a * E - q * H| := by
  intro B E H hrB hsB
  have hB : 10 ≤ B := le_max_left _ _
  have hbr := unit_trace_separation r s hr hs
  change -(max (r * E) (s * H)) ≤ log |r * E - s * H| at hbr
  have hEq : (r : ℝ) * q = s * a := by exact_mod_cast he
  have hscale : (r : ℝ) * (a * E - q * H) = a * (r * E - s * H) := by
    linear_combination -H * hEq
  have har : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hrr : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hL : 0 < |a * E - q * H| := abs_pos.mpr (sub_ne_zero.mpr (positive_unit_logs_ne a q ha hq))
  have hM : 0 < |r * E - s * H| := abs_pos.mpr (sub_ne_zero.mpr (positive_unit_logs_ne r s hr hs))
  have hlog := congrArg (fun x : ℝ ↦ log |x|) hscale
  simp only [abs_mul, abs_of_pos hrr, abs_of_pos har, log_mul hrr.ne' hL.ne',
    log_mul har.ne' hM.ne'] at hlog
  have hE : E ≤ 5 := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < (5 + sqrt 21) / 2)
    linarith [show sqrt 21 ≤ 5 by rw [sqrt_le_iff]; norm_num]
  have hH : H ≤ 50 := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < 23 + 4 * sqrt 33)
    linarith [show sqrt 33 ≤ 6 by rw [sqrt_le_iff]; norm_num]
  have hmax : max (r * E) (s * H) ≤ 250000 * B := max_le
    (by linarith only [mul_le_mul_of_nonneg_left hE hrr.le, hrB, hB])
    (by linarith only [mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg s), hsB])
  have hlr := log_le_sub_one_of_pos hrr
  have hla : 0 ≤ log (a : ℝ) := log_nonneg (by exact_mod_cast ha)
  nlinarith only [hbr, hlog, hmax, hlr, hla, hrB, hB, mul_nonneg (sub_nonneg.mpr hB)
    (show 0 ≤ B by linarith only [hB])]

end MetaMathlibExt.StarkHeegner
