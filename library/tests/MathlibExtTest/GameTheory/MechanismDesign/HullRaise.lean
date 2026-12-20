/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.HullRaise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for supporting lines and the intercept raise

`r = min (2q) (min (1/4 + q) (1 - q))`: the shape of Lemma 2 with `a = 3/8`, `r(0) = 0`, not affine
on `[0, 3/8]`. Its supporting line at `q₀ = 1/3` has slope `1` and intercept `1/4 > r(0)`.
* `exists_supportIntercept_gt` on `[0, 3/8]`; `lt_price_of_supportIntercept_pos` with `Q = 3/8`,
  `β = 5/3` gives `β < r(1/3)/(1/3) = 7/4`.
* Raise to `c = 1/8 ≤ 1/4`: the hull equals `r` on `[1/3, 1]` (locality), is at most
  `r + 1/8`, and keeps the shape of Lemma 2.
* Control for the intercept hypothesis: at `c = 1/2 > 1/4` the hull exceeds `r` at `1/3`
  (`≥ 11/18 > 7/12`).
* At the kink `1/4` the right derivative is `1`, so `supportIntercept r (1/4) = 1/4`; locality
  with `q₀ = 1/4` gives `interceptHull r (1/8) = r` on `[1/4, 1]`, and this interval is exact:
  the hull is strictly above `r` on `[0, 1/4)`. The threshold `c = 1/4` (equal to the intercept)
  is allowed; the endpoint values are `1/8` at `0` and `0` at `1`.
* Negative controls: on `(0, 1/4)` every intercept is `0 = r(0)` (`r` is affine on `[0, 1/4]`);
  with intercept `0` the price comparison can be an equality (`Q = 1/4`, `β = 2`, `q₀ = 1/8`).
-/

open Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExtTest.GameTheory.MechanismDesign.HullRaise

private lemma concave_affine (s u : ℝ) : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => s + u * q) :=
  ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq (by
    simp only [smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; ring)⟩

/-- The curve `min (2q) (min (1/4 + q) (1 - q))`: slope `2` on `[0, 1/4]`, slope `1` on
`[1/4, 3/8]`, then linear to `(1, 0)`; peak `5/8` at `a = 3/8`. -/
private noncomputable def r (q : ℝ) : ℝ := min (2 * q) (min (1 / 4 + q) (1 - q))

private lemma r_concave : ConcaveOn ℝ (Icc 0 1) r := by
  refine ((concave_affine 0 2).inf ((concave_affine (1 / 4) 1).inf
    (concave_affine 1 (-1)))).congr fun q _ => ?_
  change min (0 + 2 * q) (min (1 / 4 + 1 * q) (1 + -1 * q)) =
    min (2 * q) (min (1 / 4 + q) (1 - q))
  congr 1
  · ring
  · congr 1 <;> ring

private lemma r_cont : ContinuousOn r (Icc 0 1) := by unfold r; fun_prop
private lemma r0 : r 0 = 0 := by norm_num [r]
private lemma r_low {q : ℝ} (h1 : q ≤ 1 / 4) : r q = 2 * q := by
  simp only [r]
  rw [min_eq_left (show 1 / 4 + q ≤ 1 - q by linarith),
    min_eq_left (show 2 * q ≤ 1 / 4 + q by linarith)]
private lemma r_mid {q : ℝ} (h1 : 1 / 4 ≤ q) (h2 : q ≤ 3 / 8) : r q = 1 / 4 + q := by
  simp only [r]
  rw [min_eq_left (show 1 / 4 + q ≤ 1 - q by linarith),
    min_eq_right (show 1 / 4 + q ≤ 2 * q by linarith)]
private lemma r_tail {q : ℝ} (h1 : 3 / 8 ≤ q) : r q = 1 - q := by
  simp only [r]
  rw [min_eq_right (show 1 - q ≤ 1 / 4 + q by linarith),
    min_eq_right (show 1 - q ≤ 2 * q by linarith)]
private lemma r_a : r (3 / 8) = 5 / 8 := by rw [r_tail le_rfl]; norm_num
private lemma r_mono : MonotoneOn r (Icc 0 (3 / 8)) := by
  intro x hx y hy hxy
  simp only [r]
  rw [min_eq_left (by linarith [hx.2] : 1 / 4 + x ≤ 1 - x),
    min_eq_left (by linarith [hy.2] : 1 / 4 + y ≤ 1 - y)]
  exact min_le_min (by linarith) (by linarith)
private lemma r_lin : ∀ q ∈ Icc (3 / 8 : ℝ) 1, r q = r (3 / 8) * (1 - q) / (1 - 3 / 8) := by
  intro q hq; rw [r_tail hq.1, r_a]; ring
private lemma r_le (q : ℝ) : r q ≤ 5 / 8 := by
  simp only [r]
  rcases le_total q (3 / 8) with h | h
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))

private lemma slope_third : rightSlope r (1 / 3) = 1 := by
  have h0 : HasDerivWithinAt (fun x : ℝ => 1 / 4 + x) 1 (Ioi (1 / 3)) (1 / 3) := by
    exact (hasDerivWithinAt_id (1 / 3 : ℝ) (Ioi (1 / 3))).const_add (1 / 4)
  have hd : HasDerivWithinAt r 1 (Ioi (1 / 3)) (1 / 3) := by
    refine h0.congr_of_eventuallyEq ?_ (r_mid (by norm_num) (by norm_num))
    filter_upwards [Ioo_mem_nhdsGT (show (1 / 3 : ℝ) < 3 / 8 by norm_num)] with x hx
    exact r_mid (by linarith [hx.1]) hx.2.le
  exact hd.derivWithin (uniqueDiffWithinAt_Ioi _)

private lemma intercept_third : supportIntercept r (1 / 3) = 1 / 4 := by
  simp only [supportIntercept, slope_third, r_mid (show (1 / 4 : ℝ) ≤ 1 / 3 by norm_num)
    (show (1 / 3 : ℝ) ≤ 3 / 8 by norm_num)]
  norm_num

/-- `r` is not affine on `[0, 3/8]`, so some supporting line is strictly raised. -/
example : ∃ q₀ ∈ Ioo (0 : ℝ) (3 / 8), r 0 < supportIntercept r q₀ := by
  refine exists_supportIntercept_gt r_concave r_cont (by norm_num) (by norm_num) ?_
  rintro ⟨m, hm⟩
  have h1 := hm (1 / 4) ⟨by norm_num, by norm_num⟩
  have h2 := hm (3 / 8) ⟨by norm_num, le_rfl⟩
  rw [r_mid le_rfl (by norm_num), r0] at h1
  rw [r_a, r0] at h2
  linarith

/-- `β = 5/3` sells `Q = 3/8`, and `β < r(1/3)/(1/3) = 7/4`. -/
example : (5 / 3 : ℝ) < r (1 / 3) / (1 / 3) :=
  lt_price_of_supportIntercept_pos r_concave (Q := 3 / 8) ⟨by norm_num, by norm_num⟩ (by norm_num)
    (by norm_num) (by rw [r_a]; norm_num) (by rw [intercept_third]; norm_num)

/-- Locality at `c = 1/8`. -/
example {q : ℝ} (hq : q ∈ Icc (1 / 3 : ℝ) 1) : interceptHull r (1 / 8) q = r q :=
  interceptHull_eq_of_le_supportIntercept r_concave r_cont (by rw [r0]) (by norm_num)
    (by norm_num) r_mono r_lin ⟨by norm_num, by norm_num⟩ (by rw [intercept_third]; norm_num) hq

/-- The raise at `c = 1/8` is at most `r + 1/8`. -/
example {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : interceptHull r (1 / 8) q ≤ r q + 1 / 8 := by
  have := interceptHull_le_add r_concave r_cont (by rw [r0]) (by norm_num) (by norm_num) r_mono
    r_lin (c := 1 / 8) (by rw [r0]; norm_num) hq
  rwa [r0, sub_zero] at this

/-- The raise at `c = 1/8` keeps the shape of Lemma 2. -/
example : ConcaveOn ℝ (Icc 0 1) (interceptHull r (1 / 8)) ∧
    ContinuousOn (interceptHull r (1 / 8)) (Icc 0 1) ∧ 0 ≤ interceptHull r (1 / 8) 0 ∧
    MonotoneOn (interceptHull r (1 / 8)) (Icc 0 (3 / 8)) ∧
    ∀ q ∈ Icc (3 / 8 : ℝ) 1, interceptHull r (1 / 8) q =
      interceptHull r (1 / 8) (3 / 8) * (1 - q) / (1 - 3 / 8) :=
  interceptHull_shape r_concave r_cont (by rw [r0]) (by norm_num) (by norm_num) r_mono r_lin
    (q₀ := 1 / 3) ⟨by norm_num, by norm_num⟩ (by rw [r0]; norm_num)
    (by rw [intercept_third]; norm_num)
    (by rw [r_a]; norm_num)

/-- Control: at `c = 1/2`, above the intercept `1/4`, the hull is above `r` at `1/3`. -/
example : r (1 / 3) < interceptHull r (1 / 2) (1 / 3) := by
  have h0 := le_interceptHull_zero (c := 1 / 2) r_cont
  have h3 := le_interceptHull (c := 1 / 2) r_cont
    (⟨by norm_num, by norm_num⟩ : (3 / 8 : ℝ) ∈ Icc 0 1)
  have hcv := (concaveOn_interceptHull (c := 1 / 2) r_cont).2
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    (⟨by norm_num, by norm_num⟩ : (3 / 8 : ℝ) ∈ Icc 0 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 9) (by norm_num : (0 : ℝ) ≤ 8 / 9) (by norm_num)
  simp only [smul_eq_mul] at hcv
  rw [r_a] at h3
  rw [r_mid (by norm_num) (by norm_num)]
  norm_num at hcv ⊢
  linarith

/-- At the kink `1/4` the right derivative is the slope `1` of the right segment. -/
private lemma intercept_quarter : supportIntercept r (1 / 4) = 1 / 4 := by
  have h0 : HasDerivWithinAt (fun x : ℝ => 1 / 4 + x) 1 (Ioi (1 / 4)) (1 / 4) :=
    (hasDerivWithinAt_id (1 / 4 : ℝ) (Ioi (1 / 4))).const_add (1 / 4)
  have hd : HasDerivWithinAt r 1 (Ioi (1 / 4)) (1 / 4) := by
    refine h0.congr_of_eventuallyEq ?_ (r_mid le_rfl (by norm_num))
    filter_upwards [Ioo_mem_nhdsGT (show (1 / 4 : ℝ) < 3 / 8 by norm_num)] with x hx
    exact r_mid hx.1.le hx.2.le
  have hs : rightSlope r (1 / 4) = 1 := hd.derivWithin (uniqueDiffWithinAt_Ioi _)
  simp only [supportIntercept, hs, r_mid (le_refl (1 / 4 : ℝ)) (by norm_num)]
  norm_num

/-- On `(0, 1/4)` the supporting line is the line `2q` through the origin. -/
private lemma intercept_low {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) (1 / 4)) : supportIntercept r q = 0 := by
  have h0 : HasDerivWithinAt (fun x : ℝ => 2 * x) 2 (Ioi q) q := by
    simpa using (hasDerivWithinAt_id q (Ioi q)).const_mul (2 : ℝ)
  have hd : HasDerivWithinAt r 2 (Ioi q) q := by
    refine h0.congr_of_eventuallyEq ?_ (r_low hq.2.le)
    filter_upwards [Ioo_mem_nhdsGT hq.2] with x hx
    exact r_low hx.2.le
  have hs : rightSlope r q = 2 := hd.derivWithin (uniqueDiffWithinAt_Ioi _)
  simp only [supportIntercept, hs, r_low hq.2.le]
  ring

/-- Locality at `c = 1/8` from the kink `q₀ = 1/4`. -/
example {q : ℝ} (hq : q ∈ Icc (1 / 4 : ℝ) 1) : interceptHull r (1 / 8) q = r q :=
  interceptHull_eq_of_le_supportIntercept r_concave r_cont (by rw [r0]) (by norm_num)
    (by norm_num) r_mono r_lin ⟨by norm_num, by norm_num⟩ (by rw [intercept_quarter]; norm_num) hq

/-- The no-change interval `[1/4, 1]` is exact: on `[0, 1/4)` the raise at `c = 1/8` is strictly
above `r`. -/
example {q : ℝ} (hq : q ∈ Ico (0 : ℝ) (1 / 4)) : r q < interceptHull r (1 / 8) q := by
  have h0 := le_interceptHull_zero (c := 1 / 8) r_cont
  have h4 : interceptHull r (1 / 8) (1 / 4) = 1 / 2 := by
    rw [interceptHull_eq_of_le_supportIntercept r_concave r_cont (by rw [r0]) (by norm_num)
      (by norm_num) r_mono r_lin (q₀ := 1 / 4) ⟨by norm_num, by norm_num⟩
      (by rw [intercept_quarter]; norm_num) ⟨le_rfl, by norm_num⟩, r_low le_rfl]
    norm_num
  have hcv := (concaveOn_interceptHull (c := 1 / 8) r_cont).2
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    (⟨by norm_num, by norm_num⟩ : (1 / 4 : ℝ) ∈ Icc 0 1)
    (by linarith [hq.2] : (0 : ℝ) ≤ 1 - 4 * q) (by linarith [hq.1] : (0 : ℝ) ≤ 4 * q) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at hcv
  rw [h4, show 4 * q * (1 / 4 : ℝ) = q by ring] at hcv
  rw [r_low hq.2.le]
  nlinarith [hq.2]

/-- The threshold may equal the intercept: at `c = 1/4 = supportIntercept r (1/3)`. -/
example {q : ℝ} (hq : q ∈ Icc (1 / 3 : ℝ) 1) : interceptHull r (1 / 4) q = r q :=
  interceptHull_eq_of_le_supportIntercept r_concave r_cont (by rw [r0]) (by norm_num)
    (by norm_num) r_mono r_lin ⟨by norm_num, by norm_num⟩ (by rw [intercept_third]) hq

/-- Endpoint values of the raise at `c = 1/8`: `1/8` at `0` and `r(1) = 0` at `1`. -/
example : interceptHull r (1 / 8) 0 = 1 / 8 ∧ interceptHull r (1 / 8) 1 = 0 := by
  refine ⟨interceptHull_zero r_cont (by rw [r0]; norm_num), ?_⟩
  rw [interceptHull_eq_of_le_supportIntercept r_concave r_cont (by rw [r0]) (by norm_num)
    (by norm_num) r_mono r_lin (q₀ := 1 / 3) ⟨by norm_num, by norm_num⟩
    (by rw [intercept_third]; norm_num) ⟨by norm_num, le_rfl⟩, r_tail (by norm_num)]
  norm_num

/-- Negative control for `exists_supportIntercept_gt`: on `(0, 1/4)`, where `r` is affine, no
supporting line is raised above `r(0)`. -/
example : ¬ ∃ q₀ ∈ Ioo (0 : ℝ) (1 / 4), r 0 < supportIntercept r q₀ := by
  rintro ⟨q₀, hq₀, hlt⟩
  rw [intercept_low hq₀, r0] at hlt
  exact lt_irrefl _ hlt

/-- Negative control for the strictness in `lt_price_of_supportIntercept_pos`: with intercept `0`
at `q₀ = 1/8`, the price `β = 2` sells `Q = 1/4` and equals `r(q₀)/q₀`. -/
example : supportIntercept r (1 / 8) = 0 ∧ (2 : ℝ) * (1 / 4) ≤ r (1 / 4) ∧
    ¬ ((2 : ℝ) < r (1 / 8) / (1 / 8)) := by
  refine ⟨intercept_low ⟨by norm_num, by norm_num⟩, by rw [r_low le_rfl], ?_⟩
  rw [r_low (by norm_num)]
  norm_num

#print axioms supportIntercept_mono
#print axioms exists_supportIntercept_gt
#print axioms interceptHull_eq_of_le_supportIntercept
#print axioms interceptHull_shape
#print axioms le_support
#print axioms lt_price_of_supportIntercept_pos
#print axioms interceptHull_le_add
#print axioms continuousOn_interceptHull
#print axioms supportIntercept_eq_of_linear
#print axioms affine_of_supportIntercept_le
#print axioms support_mem_interceptMajorants
#print axioms le_supportIntercept

end MathlibExtTest.GameTheory.MechanismDesign.HullRaise
