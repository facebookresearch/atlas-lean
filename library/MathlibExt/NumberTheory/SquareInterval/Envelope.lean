/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquareInterval.Costs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper estimates for the weighted sieve

The coordinate of a prime is proportional to the reciprocal of the density just before
that prime is removed. Its increment records the factor `1 / p` exactly. The envelope
combines a fourth-power discrepancy estimate and a bound for shorter progressions.
-/

namespace Nat.SquareInterval

private lemma hit_factor {t L u x : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hr : t ≤ 0.132 * L) (hu : u ≤ x * L) (hx : x < 0.95) :
    t / (L - u) ≤ 0.132 / (1 - x) := by
  have ha : 0 < 1 - x := by linarith
  have hb : 0 < L - u := by nlinarith
  rw [div_le_div_iff₀ hb ha]
  linarith [mul_le_mul_of_nonneg_right hr ha.le]

private lemma polynomial_cost {V t H S u x L : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hV : 0 < V) (hh : 1 < H) (hr : t ≤ 0.132 * L) (hu : u ≤ x * L) (hx : x < 0.95)
    (he : Real.log H = L - u) (hs : SieveEstimate V t H S) :
    S ≤ H * V * (1 + 104 * (0.132 / (1 - x)) ^ 4) := by
  have hle : t / Real.log H ≤ 0.132 / (1 - x) := by
    rw [he]
    exact hit_factor hL ht hr hu hx
  refine hs.2.1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hH := Real.log_pos hh
  exact _root_.add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hle 4) (by norm_num))

private lemma short_cost {V t H S u x L : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hV : 0 < V) (hh : 1 < H) (hr : t ≤ 0.132 * L) (hu : u ≤ x * L) (hx : x < 0.95)
    (hx' : 0.45 ≤ x) (he : Real.log H = L - u) (hv : V * t = 0.585)
    (hs : SieveEstimate V t H S) : S ≤ H * V * (0.7524 / (1 - x)) := by
  have hH := Real.log_pos hh
  have ha : 0 < 1 - x := by linarith
  by_cases h : 0.24 * Real.log H ≤ t
  · have hle : t / Real.log H ≤ 0.132 / (1 - x) := by
      rw [he]
      exact hit_factor hL ht hr hu hx
    calc
      _ ≤ H * V * (5.7 * (t / Real.log H)) := by
        rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hH]
        linarith only [hs.2.2 h, congrArg (H * ·) hv]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        rw [← mul_div_assoc]
        convert mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 5.7) using 1
        all_goals ring) (by positivity)
  · have hle : t / Real.log H ≤ 0.24 := (div_le_iff₀ hH).mpr (le_of_not_ge h)
    have hp := pow_le_pow_left₀ (by positivity) hle 4
    apply hs.2.1.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (b := 1 + 104 * (0.24 : ℝ) ^ 4) (by linarith)
    rw [le_div_iff₀ ha]
    linarith

/-- A positive logarithmic weight times the number of survivors in an interval of length
`H`, with `log H = L - u`, is bounded using the normalized prime coordinate `x`. Here
`u` is between `0.518 / 0.585` times `x * L` and `x * L`, and is below `0.84 * L`. -/
public theorem weighted_envelope {V t H S u x L : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hV : 0 < V) (hh : 1 < H) (hr : t ≤ 0.132 * L) (hu : u ≤ x * L)
    (hlo : 0.518 * (x * L) ≤ 0.585 * u) (hhi : u < 0.84 * L)
    (he : Real.log H = L - u) (hv : V * t = 0.585) (hs : SieveEstimate V t H S) :
    (1 - u / (0.84 * L)) * S ≤ H * V * env x := by
  have hx : x < 0.95 := lt_of_mul_lt_mul_right (by linarith : x * L < 0.95 * L) hL.le
  have hw : 0 ≤ 1 - u / (0.84 * L) := sub_nonneg.mpr
    ((div_le_one (by positivity : 0 < 0.84 * L)).mpr hhi.le)
  have hw' : 1 - u / (0.84 * L) ≤ 1 - x / 0.95 := by
    apply sub_le_sub_left
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hpos : 0 ≤ u := by linarith
    linarith
  have ha : 0 < 1 - x := by linarith
  unfold env
  split_ifs with h
  · have hi := polynomial_cost hL ht hV hh hr hu hx he hs
    exact ((mul_le_mul_of_nonneg_left hi hw).trans
      (mul_le_mul_of_nonneg_right hw' (by positivity))).trans_eq (by ring)
  · have hi := short_cost hL ht hV hh hr hu hx (le_of_not_gt h) he hv hs
    calc
      _ ≤ (1 - x / 0.95) * (H * V * (0.7524 / (1 - x))) := by
        exact (mul_le_mul_of_nonneg_left hi hw).trans
          (mul_le_mul_of_nonneg_right hw' (by positivity))
      _ = _ := by field_simp; ring

end Nat.SquareInterval
