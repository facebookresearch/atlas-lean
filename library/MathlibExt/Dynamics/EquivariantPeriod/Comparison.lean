/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A comparison at opposite values of the amplitude coordinate

Pair `p > 0` and `-1 < v < 0` at opposite values of `t / (1 + t) ^ (1 - a)`.
Writing `r = (1 + p) / (1 + v)`, the two powers `r ^ a` and `r ^ (1 - a)`
give bounds for the ratio `(1 + a * p) / (1 + a * v)`.
The lower bound follows from a hyperbolic sine inequality at `log r`.
Only the quadratic factor at the negative argument needs to be positive.
-/

namespace MathlibExt.Dynamics.EquivariantPeriod

open Real Set

private lemma sinh_comparison {a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : 0 < x) :
    b * sinh (a * x) < a * sinh (b * x) := by
  let f (y : ℝ) := a * sinh (b * y) - b * sinh (a * y)
  have hd (y : ℝ) :
      HasDerivAt f (a * b * (cosh (b * y) - cosh (a * y))) y := by
    have h (c : ℝ) := (hasDerivAt_const_mul (x := y) c).sinh
    convert ((h b).const_mul a).sub ((h a).const_mul b) using 1
    ring
  have hm : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun y _ => (hd y).continuousAt.continuousWithinAt) ?_
    intro y hy
    rw [interior_Ici, mem_Ioi] at hy
    rw [(hd y).deriv]
    have hb := ha.trans hab
    exact mul_pos (mul_pos ha hb) (sub_pos.mpr (cosh_strictMonoOn
      (mul_pos ha hy).le (mul_pos hb hy).le (mul_lt_mul_of_pos_right hab hy)))
  have h := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx.le hx
  simpa [f, sub_pos] using h

private lemma power_comparison {a b r : ℝ} (ha : 0 < a) (hab : a < b) (hr : 1 < r) :
    b * r ^ b * ((r ^ a) ^ 2 - 1) < a * r ^ a * ((r ^ b) ^ 2 - 1) := by
  have hr₀ := zero_lt_one.trans hr
  have identity (c : ℝ) : (r ^ c) ^ 2 - 1 = 2 * r ^ c * sinh (c * log r) := by
    rw [sinh_eq, mul_comm c (log r), exp_neg, ← rpow_def_of_pos hr₀ c]
    field_simp
  rw [identity a, identity b]
  have h := sinh_comparison ha hab (log_pos hr)
  linear_combination 2 * r ^ a * r ^ b * h

-- Here t = r^a and q = r^(1-a). Clear the positive denominator q(1+t)
-- using q(1+t)v = 1 - qt, so neither bound requires division by v.
private lemma denominator_bounds {a p v q t : ℝ} (ha : a < 1 / 2) (ht : 0 < t)
    (htq : t < q) (hr : 1 < q * t) (hp : p = -v * q)
    (he : q * t * (1 + v) = 1 + p)
    (hs : (1 - a) * q * (t ^ 2 - 1) < a * t * (q ^ 2 - 1)) :
    t * (1 + a * v) < 1 + a * p ∧ 1 + a * p < q * (1 + a * v) := by
  have hq := ht.trans htq
  have hd : 0 < q * (1 + t) := by positivity
  have hv : q * (1 + t) * v = 1 - q * t := by linear_combination he + hp
  rw [hp]
  constructor
  · apply lt_of_mul_lt_mul_left _ hd.le
    linear_combination hs + a * (q + t) * hv
  · have h : 0 < q * (q - t) + (1 - 2 * a) * q * (q * t - 1) :=
      add_pos (mul_pos hq (sub_pos.mpr htq))
        (mul_pos (mul_pos (by linarith only [ha]) hq) (sub_pos.mpr hr))
    apply lt_of_mul_lt_mul_left _ hd.le
    linear_combination h - 2 * a * q * hv

private lemma negative_factor_pos {a v : ℝ} (ha : a < 1 / 2) (hv : -1 < v)
    (hv' : v < 0) (hd : 0 < 1 + a * v) :
    0 < 1 - a * (1 - a) * (v / (1 + a * v)) ^ 2 := by
  let z := -(v / (1 + a * v))
  have hz : 0 < z := neg_pos.mpr (div_neg_of_neg_of_pos hv' hd)
  have hb : (1 - a) * z < 1 := by
    dsimp only [z]
    rw [← neg_div, ← mul_div_assoc, div_lt_iff₀ hd]
    linarith only [hv]
  have h₁ : a * z < 1 :=
    (mul_lt_mul_of_pos_right (by linarith only [ha] : a < 1 - a) hz).trans hb
  apply sub_pos.mpr
  calc
    a * (1 - a) * (v / (1 + a * v)) ^ 2 = a * z * ((1 - a) * z) := by
      dsimp only [z]
      ring
    _ < 1 * ((1 - a) * z) :=
      mul_lt_mul_of_pos_right h₁ (mul_pos (by linarith only [ha]) hz)
    _ < 1 := by rwa [one_mul]

/-- Let `0 < a < 1/2`. If `p > 0` and `-1 < v < 0` give opposite values of
`t / (1 + t) ^ (1 - a)`, the displayed product at `p` is strictly smaller than
the product at `v`. Derived here by comparing the two powers of `(1 + p) / (1 + v)`. -/
public lemma paired_lt {a p v : ℝ} (ha : 0 < a) (ha' : a < 1 / 2)
    (hp : 0 < p) (hv : -1 < v) (hv' : v < 0)
    (he : p / (1 + p) ^ (1 - a) = -(v / (1 + v) ^ (1 - a))) :
    (1 + p) ^ a / (1 + a * p) * (1 - a * (1 - a) * (p / (1 + a * p)) ^ 2) <
    (1 + v) ^ a / (1 + a * v) * (1 - a * (1 - a) * (v / (1 + a * v)) ^ 2) := by
  have hp₁ : 0 < 1 + p := by positivity
  have hv₁ : 0 < 1 + v := by linarith only [hv]
  have hdp : 0 < 1 + a * p := by positivity
  have hdv : 0 < 1 + a * v := by linarith only [ha', mul_lt_mul_of_pos_left hv ha]
  have hab : a < 1 - a := by linarith only [ha']
  let r := (1 + p) / (1 + v)
  let t := r ^ a
  let q := r ^ (1 - a)
  have hr : 1 < r := (one_lt_div hv₁).mpr (by linarith only [hp, hv'])
  have hr₀ := zero_lt_one.trans hr
  have hqt : q * t = r := by
    dsimp only [q, t]
    rw [← rpow_add hr₀, sub_add_cancel, rpow_one]
  have hpq : p = -v * q := by
    dsimp only [q, r]
    rw [div_rpow hp₁.le hv₁.le]
    rw [div_eq_iff (rpow_pos_of_pos hp₁ (1 - a)).ne'] at he
    exact he.trans (by ring)
  have hpair : q * t * (1 + v) = 1 + p := by
    rw [hqt]
    exact div_mul_cancel₀ _ hv₁.ne'
  obtain ⟨hlo, hhi⟩ := denominator_bounds ha' (rpow_pos_of_pos hr₀ a)
    (rpow_lt_rpow_of_exponent_lt hr hab) (hqt.symm ▸ hr) hpq hpair
    (power_comparison ha hab hr)
  have hP : (1 + p) ^ a / (1 + a * p) < (1 + v) ^ a / (1 + a * v) := by
    have ht : t * (1 + v) ^ a = (1 + p) ^ a := by
      dsimp only [t, r]
      rw [div_rpow hp₁.le hv₁.le, div_mul_cancel₀ _ (rpow_pos_of_pos hv₁ a).ne']
    rw [div_lt_div_iff₀ hdp hdv, ← ht]
    linear_combination (1 + v) ^ a * hlo
  have hZ : -(v / (1 + a * v)) < p / (1 + a * p) := by
    rw [← neg_div, div_lt_div_iff₀ hdv hdp]
    exact (mul_lt_mul_of_pos_left hhi (neg_pos.mpr hv')).trans_eq (by rw [← mul_assoc, ← hpq])
  have hs := pow_lt_pow_left₀ hZ (neg_pos.mpr (div_neg_of_neg_of_pos hv' hdv)).le
    (by decide : (2 : ℕ) ≠ 0)
  rw [neg_sq] at hs
  have hb := sub_lt_sub_left (mul_lt_mul_of_pos_left hs (mul_pos ha (ha.trans hab))) 1
  exact (mul_lt_mul_of_pos_left hb (div_pos (rpow_pos_of_pos hp₁ a) hdp)).trans
    (mul_lt_mul_of_pos_right hP (negative_factor_pos ha' hv hv' hdv))

end MathlibExt.Dynamics.EquivariantPeriod
