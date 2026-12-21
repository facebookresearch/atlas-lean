/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ChopReceipt
import MathlibExt.GameTheory.MechanismDesign.ShiftStep
import MathlibExt.GameTheory.MechanismDesign.EqualRevenueAnonymousPricing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Tests for Lemma 6 at the instance level

One ordinary buyer with `f(q) = min (1/4 + q) (1 - q)`: the shape of Lemma 2 with `a = 3/8`,
`f(0) = 1/4 > 0` and `f(a) = 5/8`, so `f(a) - f(0) = 3/8 = a`.
* Special mass `b = 1/2` (the law of `(1/2)(1 - q)`): chopping `f` and moving `f(0) = 1/4` to the
  special buyer (mass `3/4`) does not raise the receipt of the price `2`.
* Edge `b = 0` with the special buyer the point mass at `0`: the slope hypothesis
  `f(a) - f(0) ≤ a (1 + b)` holds with equality, and the conclusion holds at every price `p > 1`
  for the special buyer of scale `1/4`.
* Receipts: the original market (scale `1/2` and `f`) earns exactly `4/5` at `p = 2` and at most
  `1` at every `p > 1`; so the feasibility corollary applies and the chopped market (scale `3/4`
  and `chop f (3/8)`) earns at most `1` at every `p > 1`.
* Control: with special scale `2` both the original and the chopped market earn more than `1` at
  `p = 10`; the corollary transports feasibility and does not create it.

The special buyers are probability laws (equal-revenue laws `valueLaw (c (1 - q))`); `c` is a
revenue scale of their left CDF `p / (p + c)`, not a probability mass.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExtTest.GameTheory.MechanismDesign.ChopReceipt

private lemma concave_affine (s u : ℝ) : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => s + u * q) :=
  (concaveOn_const s (convex_Icc 0 1)).add ((LinearMap.mul ℝ ℝ u).concaveOn (convex_Icc 0 1))

/-- `f(q) = min (1/4 + q) (1 - q)`. -/
private noncomputable def f (q : ℝ) : ℝ := min (1 / 4 + q) (1 - q)

private lemma f_concave : ConcaveOn ℝ (Icc 0 1) f := by
  refine ((concave_affine (1 / 4) 1).inf (concave_affine 1 (-1))).congr fun q _ => ?_
  change min (1 / 4 + 1 * q) (1 + -1 * q) = min (1 / 4 + q) (1 - q)
  congr 1 <;> ring

private lemma f_cont : ContinuousOn f (Icc 0 1) := by unfold f; fun_prop
private lemma f0 : f 0 = 1 / 4 := by norm_num [f]
private lemma fa : f (3 / 8) = 5 / 8 := by norm_num [f]
private lemma f_mono : MonotoneOn f (Icc 0 (3 / 8)) := by
  intro x hx y hy hxy
  simp only [f]
  rw [min_eq_left (by linarith [hx.2]), min_eq_left (by linarith [hy.2])]
  linarith
private lemma f_lin : ∀ q ∈ Icc (3 / 8 : ℝ) 1, f q = f (3 / 8) * (1 - q) / (1 - 3 / 8) := by
  intro q hq
  rw [fa]; simp only [f]; rw [min_eq_right (by linarith [hq.1])]; ring

private lemma real_Iio_equalRevenue {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p) :
    (valueLaw fun q => c * (1 - q)).real (Iio p) = p / (p + c) := by
  have hcc : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => c * (1 - q)) :=
    (concave_affine c (-c)).congr fun q _ => by ring
  have hct : ContinuousOn (fun q : ℝ => c * (1 - q)) (Icc 0 1) := by fun_prop
  rw [valueLaw_real_Iio hcc hct (by simpa using hc), sellQuantile_equalRevenue hc hp]
  have : p + c ≠ 0 := by linarith
  field_simp
  ring

/-- Lemma 6 at the price `2`, special mass `1/2` moving to `3/4`. -/
example : ∫ v, anonymousReceipt 2 v ∂Measure.pi
      (Fin.cons (valueLaw fun q => (3 / 4 : ℝ) * (1 - q))
        fun i => valueLaw (Function.update (fun _ : Fin 1 => f) 0 (chop f (3 / 8)) i) :
          Fin 2 → Measure ℝ) ≤
    ∫ v, anonymousReceipt 2 v ∂Measure.pi
      (Fin.cons (valueLaw fun q => (1 / 2 : ℝ) * (1 - q)) fun _ : Fin 1 => valueLaw f :
        Fin 2 → Measure ℝ) :=
  integral_anonymousReceipt_cons_chop_le _ _ (rr := fun _ : Fin 1 => f) (b := 1 / 2)
    (by norm_num) (fun _ => f_concave) (fun _ => f_cont) (fun _ => by rw [f0]; norm_num)
    (k := 0) (a := 3 / 8) (by norm_num) (by norm_num) f_mono f_lin
    (by rw [fa, f0]; norm_num) (by norm_num) (real_Iio_equalRevenue (by norm_num) two_pos)
    (by rw [f0, real_Iio_equalRevenue (by norm_num) two_pos]; norm_num)

/-- Edge `b = 0`: equality in the slope hypothesis; the point mass at `0` as the special buyer. -/
example (p : ℝ) (hp : 1 < p) : ∫ v, anonymousReceipt p v ∂Measure.pi
      (Fin.cons (valueLaw fun q => (1 / 4 : ℝ) * (1 - q))
        fun i => valueLaw (Function.update (fun _ : Fin 1 => f) 0 (chop f (3 / 8)) i) :
          Fin 2 → Measure ℝ) ≤
    ∫ v, anonymousReceipt p v ∂Measure.pi
      (Fin.cons (Measure.dirac (0 : ℝ)) fun _ : Fin 1 => valueLaw f : Fin 2 → Measure ℝ) := by
  have hp0 : 0 < p := by linarith
  refine integral_anonymousReceipt_cons_chop_le _ _ (rr := fun _ : Fin 1 => f) (b := 0) le_rfl
    (fun _ => f_concave) (fun _ => f_cont) (fun _ => by rw [f0]; norm_num) (k := 0) (a := 3 / 8)
    (by norm_num) (by norm_num) f_mono f_lin (by rw [fa, f0]; norm_num) hp ?_ ?_
  · rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_mem (show (0 : ℝ) ∈ Iio p from hp0), add_zero, div_self hp0.ne']
    simp
  · rw [f0, zero_add, real_Iio_equalRevenue (by norm_num) hp0]

/-! ### Receipts of the market and the feasibility corollary -/

private lemma f_nonneg0 : 0 ≤ f 0 := by rw [f0]; norm_num

/-- At every price `p`, `f` sells with a probability `s` with `s (p + 1) ≤ 1` and
`4 s (p - 1) ≤ 1`. -/
private lemma sell_f_le {p : ℝ} :
    sellQuantile f p * (p + 1) ≤ 1 ∧ sellQuantile f p * (4 * (p - 1)) ≤ 1 := by
  have hm := (sellQuantile_mem f_cont f_nonneg0 p).2
  have h1 : p * sellQuantile f p ≤ 1 / 4 + sellQuantile f p :=
    hm.trans (by simp only [f]; exact min_le_left _ _)
  have h2 : p * sellQuantile f p ≤ 1 - sellQuantile f p :=
    hm.trans (by simp only [f]; exact min_le_right _ _)
  constructor <;> linarith

/-- The receipt of the original market at `2`: `f` sells with probability `1/4` there, and the
special buyer of scale `1/2` has left CDF `4/5`, so the receipt is `2 (1 - (4/5)(3/4)) = 4/5`. -/
example : ∫ v, anonymousReceipt 2 v ∂Measure.pi
    (Fin.cons (valueLaw fun q => (1 / 2 : ℝ) * (1 - q)) fun _ : Fin 1 => valueLaw f :
      Fin 2 → Measure ℝ) = 4 / 5 := by
  have hs : sellQuantile f 2 = 1 / 4 := by
    refine le_antisymm ?_ (le_csSup (bddAbove_sellSet 2) ⟨⟨by norm_num, by norm_num⟩, ?_⟩)
    · have := (sell_f_le (p := 2)).2; linarith
    · norm_num [f]
  rw [integral_anonymousReceipt_cons_valueLaw _ _ (fun _ => f_concave) (fun _ => f_cont)
    (fun _ => f_nonneg0), Fin.prod_univ_one, real_Iio_equalRevenue (by norm_num) two_pos, hs]
  norm_num

/-- The original market (scale `1/2` and `f`) earns at most `1` at every price `p > 1`. -/
private lemma old_feasible {p : ℝ} (hp : 1 < p) : ∫ v, anonymousReceipt p v ∂Measure.pi
    (Fin.cons (valueLaw fun q => (1 / 2 : ℝ) * (1 - q)) fun _ : Fin 1 => valueLaw f :
      Fin 2 → Measure ℝ) ≤ 1 := by
  have hp0 : 0 < p := by linarith
  rw [integral_anonymousReceipt_cons_valueLaw _ _ (fun _ => f_concave) (fun _ => f_cont)
    (fun _ => f_nonneg0), Fin.prod_univ_one, real_Iio_equalRevenue (by norm_num) hp0]
  obtain ⟨h1, h2⟩ := sell_f_le (p := p)
  have hs0 := (sellQuantile_mem f_cont f_nonneg0 p).1.1
  have hpb : 0 < p + 1 / 2 := by linarith
  rw [show p * (1 - p / (p + 1 / 2) * (1 - sellQuantile f p)) =
      (p * (p + 1 / 2) - p ^ 2 * (1 - sellQuantile f p)) / (p + 1 / 2) by field_simp,
    div_le_one hpb]
  rcases le_or_gt p 2 with hp2 | hp2
  · nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg p)]
  · nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg p)]

/-- **The feasibility corollary on an actual market.** The original market is feasible at every
`p > 1` (`old_feasible`), so the chopped market (special scale `3/4`, curve `chop f (3/8)`) is
feasible at every `p > 1`. -/
example : ∀ p, 1 < p → ∫ v, anonymousReceipt p v ∂Measure.pi
    (Fin.cons (valueLaw fun q => (3 / 4 : ℝ) * (1 - q))
      fun i => valueLaw (Function.update (fun _ : Fin 1 => f) 0 (chop f (3 / 8)) i) :
        Fin 2 → Measure ℝ) ≤ 1 :=
  integral_anonymousReceipt_cons_chop_le_one _ _ (rr := fun _ : Fin 1 => f) (b := 1 / 2)
    (by norm_num) (fun _ => f_concave) (fun _ => f_cont) (fun _ => f_nonneg0) (k := 0)
    (a := 3 / 8) (by norm_num) (by norm_num) f_mono f_lin (by rw [fa, f0]; norm_num)
    (fun p hp => real_Iio_equalRevenue (by norm_num) (by linarith))
    (fun p hp => by rw [f0, real_Iio_equalRevenue (by norm_num) (by linarith)]; norm_num)
    (fun p hp => old_feasible hp)

/-- **The feasibility hypothesis is not automatic.** With special scale `2`, the original market
earns more than `1` at `p = 10` (at least `10 (1 - 10/12) = 5/3`), and so does the chopped market
of scale `9/4` (at least `90/49`); feasibility is transported, not created. -/
example : 1 < ∫ v, anonymousReceipt 10 v ∂Measure.pi
      (Fin.cons (valueLaw fun q => (2 : ℝ) * (1 - q)) fun _ : Fin 1 => valueLaw f :
        Fin 2 → Measure ℝ) ∧
    1 < ∫ v, anonymousReceipt 10 v ∂Measure.pi
      (Fin.cons (valueLaw fun q => (9 / 4 : ℝ) * (1 - q))
        fun i => valueLaw (Function.update (fun _ : Fin 1 => f) 0 (chop f (3 / 8)) i) :
          Fin 2 → Measure ℝ) := by
  have hcc : ConcaveOn ℝ (Icc 0 1) (chop f (3 / 8)) :=
    concaveOn_chop f_concave (by norm_num) (by norm_num) f_mono
  have hcc' : ContinuousOn (chop f (3 / 8)) (Icc 0 1) :=
    continuousOn_chop f_cont (by norm_num) (by norm_num)
  have hc0 : 0 ≤ chop f (3 / 8) 0 := by rw [chop_zero f_concave (by norm_num) (by norm_num) f_mono]
  have hu : ∀ i : Fin 1, Function.update (fun _ : Fin 1 => f) 0 (chop f (3 / 8)) i =
      chop f (3 / 8) := fun i => by rw [Fin.fin_one_eq_zero i, Function.update_self]
  simp only [hu]
  rw [integral_anonymousReceipt_cons_valueLaw _ _ (fun _ => f_concave) (fun _ => f_cont)
      (fun _ => f_nonneg0), integral_anonymousReceipt_cons_valueLaw _ _ (fun _ => hcc)
      (fun _ => hcc') (fun _ => hc0), Fin.prod_univ_one, Fin.prod_univ_one,
    real_Iio_equalRevenue (by norm_num) (by norm_num),
    real_Iio_equalRevenue (by norm_num) (by norm_num)]
  have h1 := (sellQuantile_mem f_cont f_nonneg0 10).1.1
  have h2 := (sellQuantile_mem hcc' hc0 10).1.1
  constructor <;> nlinarith

#print axioms integral_anonymousReceipt_cons_chop_le
#print axioms integral_anonymousReceipt_cons_chop_le_one

end MathlibExtTest.GameTheory.MechanismDesign.ChopReceipt
