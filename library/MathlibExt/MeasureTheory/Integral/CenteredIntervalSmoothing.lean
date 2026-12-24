/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smoothing by centered interval averages -/

public section

open Set MeasureTheory intervalIntegral Filter
open scoped Topology

namespace RealAnalysis

/-- **Derivative of a centered interval average.**
Suppose a real function $f$ is continuous on $[a,b]$ and $r>0$. For every center
$x\in[a+r,b-r]$, the average of $f$ over $[x-r,x+r]$, as a function of the center, has
within this interval of centers the derivative $(f(x+r)-f(x-r))/(2r)$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §5.3, Exercise 5.3.7(a), p. 205, for a nondegenerate interval of centers.
The derivative formula and the singleton case are derived here. -/
theorem hasDerivWithinAt_centered_intervalAverage {f : ℝ → ℝ} {a b r x : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hr : 0 < r) (hx : x ∈ Icc (a + r) (b - r)) :
    HasDerivWithinAt (fun y => ⨍ t in y - r..y + r, f t)
      ((f (x + r) - f (x - r)) / (2 * r)) (Icc (a + r) (b - r)) x := by
  have hab : a ≤ b := by linarith [hx.1, hx.2]
  let g := IccExtend hab ((Icc a b).domRestrict f)
  have hg : Continuous g := continuous_IccExtend_iff.mpr hf.domRestrict
  have heq {t : ℝ} (ht : t ∈ Icc a b) : g t = f t := IccExtend_of_mem hab _ ht
  have hwin {y : ℝ} (hy : y ∈ Icc (a + r) (b - r)) : uIcc (y - r) (y + r) ⊆ Icc a b := by
    rw [uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith [hy.1]) (by linarith [hy.2])
  let F := fun u : ℝ => ∫ t in a..u, g t
  have hF (u : ℝ) : HasDerivAt F (g u) u := (hg.integral_hasStrictDerivAt a u).hasDerivAt
  have hplus := (hF (x + r)).comp x ((hasDerivAt_id x).add_const r)
  have hminus := (hF (x - r)).comp x ((hasDerivAt_id x).sub_const r)
  have hd := ((hplus.sub hminus).div_const (2 * r)).hasDerivWithinAt (s := Icc (a + r) (b - r))
  simp only [mul_one, heq (hwin hx right_mem_uIcc), heq (hwin hx left_mem_uIcc)] at hd
  apply hd.congr_of_mem _ hx
  intro y hy
  simp only [Pi.sub_apply, Function.comp_apply, id_eq, interval_average_eq_div, F]
  rw [integral_interval_sub_left (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    show y + r - (y - r) = 2 * r by ring]
  congr 1
  exact integral_congr fun t ht => (heq (hwin hy ht)).symm

/-- **Derivatives of shrinking centered averages recover the derivative.**
Let $f$ be a continuous real function on $[a,b]$, differentiable at an interior point $x$.
As the positive radius tends to zero, the derivative at $x$ of the centered interval average
of $f$ tends to $f'(x)$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §5.3, Exercise 5.3.7(b), p. 205, for a differentiable function. The limit and the
version assuming differentiability only at the chosen point are derived here. -/
theorem tendsto_deriv_centered_intervalAverage {f : ℝ → ℝ} {a b x d : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) (hd : HasDerivAt f d x) :
    Tendsto (fun r => deriv (fun y : ℝ => ⨍ t in y - r..y + r, f t) x) (𝓝[>] 0) (𝓝 d) := by
  have hp : HasDerivAt (fun r : ℝ => x + r) 1 0 := (hasDerivAt_id 0).const_add x
  have hm : HasDerivAt (fun r : ℝ => x - r) (-1) 0 := (hasDerivAt_id 0).const_sub x
  have h₁ := (show HasDerivAt f d (x + 0) by simpa using hd).comp 0 hp
  have h₂ := (show HasDerivAt f d (x - 0) by simpa using hd).comp 0 hm
  have H := (h₁.sub h₂).tendsto_slope_zero_right.div_const 2
  simp only [Pi.sub_apply, Function.comp_apply, add_zero, sub_zero, zero_add, sub_self,
    smul_eq_mul, mul_one, mul_neg_one, sub_neg_eq_add] at H
  rw [show (d + d) / 2 = d by ring] at H
  apply H.congr'
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < min (x - a) (b - x) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)))
  filter_upwards [self_mem_nhdsWithin, hsmall] with r hr hs
  have hax : a + r < x := by linarith [lt_of_lt_of_le hs (min_le_left _ _)]
  have hxb : x < b - r := by linarith [lt_of_lt_of_le hs (min_le_right _ _)]
  rw [((hasDerivWithinAt_centered_intervalAverage hf hr ⟨hax.le, hxb.le⟩).hasDerivAt
    (Icc_mem_nhds hax hxb)).deriv]
  ring

/-- **Centered interval averages round off the absolute value.**
For any real $x$ and radius $r>0$, the average of $|t|$ over $[x-r,x+r]$ equals $|x|$
when $|x|\ge r$. On $|x|\le r$ its value is $(x^2+r^2)/(2r)$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §5.3, Exercise 5.3.7(c), p. 205, for radius one. The formula is computed here
for arbitrary positive radius. -/
theorem centered_intervalAverage_abs (x : ℝ) {r : ℝ} (hr : 0 < r) :
    (⨍ t in x - r..x + r, |t|) = if |x| ≤ r then (x ^ 2 + r ^ 2) / (2 * r) else |x| := by
  have pos {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
      (∫ t in u..v, |t|) = (v ^ 2 - u ^ 2) / 2 := by
    rw [← integral_id]
    exact integral_congr fun t ht => abs_of_nonneg (hu.trans ((uIcc_of_le huv) ▸ ht).1)
  have neg {u v : ℝ} (hv : v ≤ 0) (huv : u ≤ v) :
      (∫ t in u..v, |t|) = -(v ^ 2 - u ^ 2) / 2 := by
    rw [neg_div, ← integral_id, ← intervalIntegral.integral_neg]
    exact integral_congr fun t ht => abs_of_nonpos (((uIcc_of_le huv) ▸ ht).2.trans hv)
  rw [interval_average_eq_div, show x + r - (x - r) = 2 * r by ring]
  split_ifs with h
  · obtain ⟨hl, hu⟩ := abs_le.mp h
    rw [← integral_add_adjacent_intervals (b := 0) (continuous_abs.intervalIntegrable _ _)
      (continuous_abs.intervalIntegrable _ _), neg le_rfl (by linarith), pos le_rfl (by linarith)]
    ring
  · rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h ⊢
      rw [pos (by linarith) (by linarith)]
      field_simp
      nlinarith
    · rw [abs_of_nonpos hx] at h ⊢
      rw [neg (by linarith) (by linarith)]
      field_simp
      nlinarith

end RealAnalysis
