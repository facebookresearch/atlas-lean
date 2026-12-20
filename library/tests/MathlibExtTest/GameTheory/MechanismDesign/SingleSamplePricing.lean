/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleSamplePricing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped ENNReal

open MeasureTheory Set MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! # Tests for single-sample pricing

* A point mass: the tie sells, at every real `c`, so at a negative point mass it sells at a loss.
* The uniform law on `[0, 1]`: the sample price earns `1/6`.
* The law with `P[V ≥ p] = 1 / (1 + p)` on `[0, ∞)`: regular, but no fixed price attains the
  supremum `1` of fixed-price revenues.
* Negative controls: on the irregular law with value `4` with probability `1/4` and `0`
  otherwise, the price `4` earns `1` but the sample price `1/4`, below half; on the point mass
  at `-1` the sample price earns `-1`, below the area `-1/2` under its revenue curve and below
  half the receipt `0` of the price `0`.
-/

/-! ### A point mass: the tie sells -/

/-- At a point mass the sample equals the value; the tie sells, so the receipt is `c` for every
real `c`, a loss when `c < 0`. -/
example (c : ℝ) :
    ∫ x, anonymousReceipt x.1 (fun _ : Unit => x.2) ∂(Measure.dirac c).prod (Measure.dirac c) =
      c := by
  rw [Measure.dirac_prod_dirac, integral_dirac, anonymousReceipt_unit]
  simp

/-- A fixed price above a point mass earns nothing. -/
example : ∫ v, anonymousReceipt (1 : ℝ) (fun _ : Unit => v) ∂Measure.dirac (1 / 2) = 0 := by
  rw [integral_anonymousReceipt_dirac]
  norm_num

/-! ### The uniform law on `[0, 1]` -/

private theorem acceptProb_unif {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    acceptProb (volume.restrict (Icc (0 : ℝ) 1)) v = 1 - v := by
  have : Ici v ∩ Icc (0 : ℝ) 1 = Icc v 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, hv0.trans h1, h2⟩
  rw [acceptProb, measureReal_restrict_apply measurableSet_Ici, this,
    Real.volume_real_Icc_of_le hv1]

private theorem acceptProb_unif_of_nonpos {v : ℝ} (hv : v ≤ 0) :
    acceptProb (volume.restrict (Icc (0 : ℝ) 1)) v = 1 := by
  rw [acceptProb, measureReal_restrict_apply measurableSet_Ici,
    inter_eq_right.2 fun x (hx : x ∈ Icc (0 : ℝ) 1) => show x ∈ Ici v from hv.trans hx.1,
    Real.volume_real_Icc_of_le zero_le_one]
  norm_num

private theorem acceptProb_unif_of_one_lt {v : ℝ} (hv : 1 < v) :
    acceptProb (volume.restrict (Icc (0 : ℝ) 1)) v = 0 := by
  rw [acceptProb, measureReal_restrict_apply measurableSet_Ici]
  have : Ici v ∩ Icc (0 : ℝ) 1 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    intro h1 _ h2
    linarith
  simp [this]

private instance : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

private theorem quantilePrice_unif {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    quantilePrice (volume.restrict (Icc (0 : ℝ) 1)) q = 1 - q := by
  have : {v | q ≤ acceptProb (volume.restrict (Icc (0 : ℝ) 1)) v} = Iic (1 - q) := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic]
    rcases le_or_gt v 0 with h0 | h0
    · rw [acceptProb_unif_of_nonpos h0]
      constructor <;> intro <;> linarith [hq.2]
    rcases le_or_gt v 1 with h1 | h1
    · rw [acceptProb_unif h0.le h1]
      constructor <;> intro <;> linarith
    · rw [acceptProb_unif_of_one_lt h1]
      constructor <;> intro <;> linarith [hq.1]
  rw [quantilePrice, this, csSup_Iic]

/-- The uniform law is regular: its revenue curve is `q * (1 - q)`. -/
theorem isRegular_unif : IsRegular (volume.restrict (Icc (0 : ℝ) 1)) := by
  refine ⟨convex_Ioc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : a • x + b • y ∈ Ioc (0 : ℝ) 1 := convex_Ioc 0 1 hx hy ha hb hab
  simp only [smul_eq_mul] at hxy ⊢
  simp only [revenueCurve, quantilePrice_unif hx, quantilePrice_unif hy, quantilePrice_unif hxy]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]

private theorem h0_unif : volume.restrict (Icc (0 : ℝ) 1) (Iio 0) = 0 := by
  rw [Measure.restrict_apply measurableSet_Iio]
  have : Iio (0 : ℝ) ∩ Icc 0 1 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    linarith
  simp [this]

/-- For two uniform draws the sample price earns `1 / 6`, the area under `q * (1 - q)`. -/
theorem singleSample_unif :
    ∫ x, anonymousReceipt x.1 (fun _ : Unit => x.2) ∂(volume.restrict (Icc (0 : ℝ) 1)).prod
      (volume.restrict (Icc (0 : ℝ) 1)) = 1 / 6 := by
  rw [integral_anonymousReceipt_pair h0_unif isRegular_unif,
    setIntegral_congr_fun measurableSet_Icc (g := fun s => s - s ^ 2) (fun s hs => by
      simp only
      rw [acceptProb_unif hs.1 hs.2]
      ring),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
      ((continuous_pow 2).intervalIntegrable _ _), integral_id, integral_pow]
  norm_num

/-- The bound is not tight here: `1 / 6` against half the receipt `1 / 8` of the price `1 / 2`;
and the price `1 / 2` earns more than the sample price, `1 / 6 < 1 / 4`. -/
example : 1 / 2 * ∫ v, anonymousReceipt (1 / 2 : ℝ) (fun _ : Unit => v)
      ∂volume.restrict (Icc (0 : ℝ) 1) = 1 / 8 ∧
    (1 / 6 : ℝ) < ∫ v, anonymousReceipt (1 / 2 : ℝ) (fun _ : Unit => v)
      ∂volume.restrict (Icc (0 : ℝ) 1) := by
  rw [integral_anonymousReceipt_unit, acceptProb_unif (by norm_num) (by norm_num)]
  norm_num

/-- The theorem applied to the uniform law at the monopoly price `1 / 2`. -/
example : 1 / 2 * ∫ v, anonymousReceipt (1 / 2 : ℝ) (fun _ : Unit => v)
      ∂volume.restrict (Icc (0 : ℝ) 1) ≤
    ∫ x, anonymousReceipt x.1 (fun _ : Unit => x.2) ∂(volume.restrict (Icc (0 : ℝ) 1)).prod
      (volume.restrict (Icc (0 : ℝ) 1)) :=
  half_le_singleSampleRevenue h0_unif isRegular_unif _

/-! ### The best fixed price need not be attained -/

private instance : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Ioc]⟩

private theorem measurable_tail : Measurable fun u : ℝ => u⁻¹ - 1 :=
  measurable_inv.sub_const 1

/-- The law with `P[V ≥ p] = 1 / (1 + p)` for `p ≥ 0`: the value `1 / U - 1` for `U` uniform on
`(0, 1]`. -/
private noncomputable def tail : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).map fun u => u⁻¹ - 1

private instance : IsProbabilityMeasure tail :=
  ⟨by rw [tail, Measure.map_apply measurable_tail MeasurableSet.univ]; simp⟩

private theorem tail_apply {s : Set ℝ} (hs : MeasurableSet s) :
    tail s = volume ({u | u⁻¹ - 1 ∈ s} ∩ Ioc 0 1) := by
  rw [tail, Measure.map_apply measurable_tail hs, Measure.restrict_apply (measurable_tail hs)]
  rfl

private theorem acceptProb_tail {p : ℝ} (hp : 0 ≤ p) : acceptProb tail p = 1 / (1 + p) := by
  have : {u : ℝ | u⁻¹ - 1 ∈ Ici p} ∩ Ioc 0 1 = Ioc 0 (1 / (1 + p)) := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ici, mem_Ioc]
    constructor
    · rintro ⟨h, hu0, -⟩
      refine ⟨hu0, ?_⟩
      rw [le_div_iff₀ (by linarith)]
      have : p + 1 ≤ u⁻¹ := by linarith
      calc u * (1 + p) = u * (p + 1) := by ring
        _ ≤ u * u⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hu0.ne'
    · rintro ⟨hu0, hu⟩
      rw [le_div_iff₀ (by linarith)] at hu
      refine ⟨?_, hu0, by nlinarith⟩
      rw [le_sub_iff_add_le, le_inv_comm₀ (by linarith) hu0, ← one_div, le_div_iff₀ (by linarith)]
      linarith
  rw [acceptProb, measureReal_def, tail_apply measurableSet_Ici, this, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal (by positivity)]

private theorem acceptProb_tail_of_neg {p : ℝ} (hp : p < 0) : acceptProb tail p = 1 := by
  have : {u : ℝ | u⁻¹ - 1 ∈ Ici p} ∩ Ioc 0 1 = Ioc 0 1 := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ici, mem_Ioc, and_iff_right_iff_imp]
    rintro ⟨hu0, hu1⟩
    have : 1 ≤ u⁻¹ := one_le_inv₀ hu0 |>.2 hu1
    linarith
  rw [acceptProb, measureReal_def, tail_apply measurableSet_Ici, this, Real.volume_Ioc]
  norm_num

private theorem tail_Iio_zero : tail (Iio 0) = 0 := by
  rw [tail_apply measurableSet_Iio]
  have : {u : ℝ | u⁻¹ - 1 ∈ Iio 0} ∩ Ioc 0 1 = ∅ := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Iio, mem_Ioc, mem_empty_iff_false, iff_false,
      not_and]
    intro _ hu0 hu1
    have : 1 ≤ u⁻¹ := one_le_inv₀ hu0 |>.2 hu1
    linarith
  rw [this, measure_empty]

private theorem quantilePrice_tail {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    quantilePrice tail q = 1 / q - 1 := by
  have : {v | q ≤ acceptProb tail v} = Iic (1 / q - 1) := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic]
    rcases lt_or_ge v 0 with hv | hv
    · rw [acceptProb_tail_of_neg hv]
      have : 1 ≤ 1 / q := by rw [le_div_iff₀ hq.1]; linarith [hq.2]
      constructor <;> intro <;> linarith [hq.2]
    · rw [acceptProb_tail hv, le_div_iff₀ (by linarith), le_sub_iff_add_le,
        le_div_iff₀ hq.1]
      constructor <;> intro h <;> linarith
  rw [quantilePrice, this, csSup_Iic]

/-- The law is regular: its raw revenue curve is `1 - q` on `(0, 1]`. -/
theorem isRegular_tail : IsRegular tail := by
  refine ⟨convex_Ioc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : a • x + b • y ∈ Ioc (0 : ℝ) 1 := convex_Ioc 0 1 hx hy ha hb hab
  simp only [smul_eq_mul] at hxy ⊢
  simp only [revenueCurve, quantilePrice_tail hx, quantilePrice_tail hy, quantilePrice_tail hxy]
  have h1 : x * (1 / x - 1) = 1 - x := by field_simp [hx.1.ne']
  have h2 : y * (1 / y - 1) = 1 - y := by field_simp [hy.1.ne']
  have h3 : (a * x + b * y) * (1 / (a * x + b * y) - 1) = 1 - (a * x + b * y) := by
    field_simp [hxy.1.ne']
  rw [h1, h2, h3]
  nlinarith

private theorem receipt_tail_lt_one (p : ℝ) :
    ∫ v, anonymousReceipt p (fun _ : Unit => v) ∂tail < 1 := by
  rw [integral_anonymousReceipt_unit]
  rcases lt_or_ge p 0 with hp | hp
  · rw [acceptProb_tail_of_neg hp]; linarith
  · rw [acceptProb_tail hp, mul_one_div, div_lt_one (by linarith)]; linarith

/-- **No best fixed price.** On this regular law on `[0, ∞)` every fixed price earns less than
`1`, while the supremum of fixed-price revenues is `1`. -/
theorem tail_no_best_price :
    (∀ p : ℝ, ∫ v, anonymousReceipt p (fun _ : Unit => v) ∂tail < 1) ∧
      sSup (range fun p : ℝ => ∫ v, anonymousReceipt p (fun _ : Unit => v) ∂tail) = 1 := by
  refine ⟨receipt_tail_lt_one, csSup_eq_of_forall_le_of_forall_lt_exists_gt
    (range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact (receipt_tail_lt_one p).le) fun w hw => ?_⟩
  refine ⟨_, ⟨max 1 (w / (1 - w) + 1), rfl⟩, ?_⟩
  set p := max 1 (w / (1 - w) + 1)
  have hp1 : 1 ≤ p := le_max_left _ _
  have hp2 : w / (1 - w) + 1 ≤ p := le_max_right _ _
  show w < ∫ v, anonymousReceipt p (fun _ : Unit => v) ∂tail
  rw [integral_anonymousReceipt_unit, acceptProb_tail (by linarith), mul_one_div,
    lt_div_iff₀ (by linarith)]
  have h1w : 0 < 1 - w := by linarith
  have : w < p * (1 - w) := by
    have := (div_lt_iff₀ h1w).1 (show w / (1 - w) < p by linarith)
    linarith
  nlinarith

-- The theorem still applies: the sample price earns at least half the supremum `1`.
example : 1 / 2 ≤ ∫ x, anonymousReceipt x.1 (fun _ : Unit => x.2) ∂tail.prod tail := by
  have := half_sSup_le_singleSampleRevenue tail_Iio_zero isRegular_tail
  rwa [tail_no_best_price.2, mul_one] at this

/-! ### Negative control: an irregular nonnegative law -/

/-- The value is `4` with probability `1/4` and `0` otherwise. -/
private noncomputable def twoPt : Measure ℝ :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 4

private theorem h34 : (3 / 4 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
private theorem h14 : (1 / 4 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)

private theorem acceptProb_twoPt (v : ℝ) :
    acceptProb twoPt v = (if v ≤ 0 then 3 / 4 else 0) + (if v ≤ 4 then 1 / 4 else 0) := by
  rw [acceptProb, measureReal_def, twoPt, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ measurableSet_Ici,
    Measure.dirac_apply' _ measurableSet_Ici]
  by_cases h0 : v ≤ 0
  · have h4 : v ≤ 4 := by linarith
    simp only [Set.indicator, mem_Ici, h0, h4, ↓reduceIte, Pi.one_apply, smul_eq_mul, mul_one]
    rw [ENNReal.toReal_add h34 h14, ENNReal.toReal_div, ENNReal.toReal_div]
    norm_num
  · simp only [Set.indicator, mem_Ici, h0, ↓reduceIte, Pi.one_apply, smul_eq_mul,
      mul_zero, zero_add]
    by_cases h4 : v ≤ 4
    · simp only [h4, ↓reduceIte, mul_one]
      rw [ENNReal.toReal_div]; norm_num
    · simp [h4]

private instance : IsProbabilityMeasure twoPt := ⟨by
  rw [twoPt, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul,
    Pi.smul_apply]
  simp only [measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.div_add_div_same, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]⟩

private theorem twoPt_Iio_zero : twoPt (Iio 0) = 0 := by
  simp [twoPt, Measure.dirac_apply' _ measurableSet_Iio]

private theorem quantilePrice_twoPt_of_lt {q : ℝ} (hq : 1 / 4 < q) (hq1 : q ≤ 1) :
    quantilePrice twoPt q = 0 := by
  have : {v | q ≤ acceptProb twoPt v} = Iic 0 := by
    ext v
    rw [mem_ofPred_eq, mem_Iic, acceptProb_twoPt]
    by_cases h0 : v ≤ 0
    · have h4 : v ≤ 4 := by linarith
      simp only [h0, h4, ↓reduceIte, iff_true]
      norm_num
      linarith
    · simp only [h0, ↓reduceIte, zero_add, iff_false]
      intro h
      split_ifs at h <;> linarith
  rw [quantilePrice, this, csSup_Iic]

private theorem quantilePrice_twoPt_quarter : quantilePrice twoPt (1 / 4) = 4 := by
  have : {v | (1 / 4 : ℝ) ≤ acceptProb twoPt v} = Iic 4 := by
    ext v
    rw [mem_ofPred_eq, mem_Iic, acceptProb_twoPt]
    by_cases h4 : v ≤ 4
    · simp only [h4, ↓reduceIte, iff_true]; split_ifs <;> norm_num
    · have h0 : ¬ v ≤ 0 := by linarith
      simp only [h0, h4, ↓reduceIte]; norm_num
  rw [quantilePrice, this, csSup_Iic]

/-- The law is not regular: its raw revenue curve is `4q` on `(0, 1/4]` and `0` above. -/
theorem not_isRegular_twoPt : ¬ IsRegular twoPt := by
  intro h
  have := h.2 (show (1 / 4 : ℝ) ∈ Ioc 0 1 by norm_num) (show (1 : ℝ) ∈ Ioc 0 1 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, revenueCurve, quantilePrice_twoPt_quarter,
    quantilePrice_twoPt_of_lt (by norm_num : (1 / 4 : ℝ) < 1) le_rfl] at this
  rw [quantilePrice_twoPt_of_lt (by norm_num) (by norm_num)] at this
  norm_num at this

private theorem receipt_pair (s v : ℝ) :
    anonymousReceipt s (fun _ : Unit => v) = if s ≤ v then s else 0 := anonymousReceipt_unit s v

/-- The sample price earns `4 * (1/4)^2 = 1/4`. -/
theorem singleSample_twoPt :
    ∫ x, anonymousReceipt x.1 (fun _ : Unit => x.2) ∂twoPt.prod twoPt = 1 / 4 := by
  have hprod : twoPt.prod twoPt =
      ((3 / 4 : ℝ≥0∞) * (3 / 4)) • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
        ((3 / 4 : ℝ≥0∞) * (1 / 4)) • Measure.dirac ((4 : ℝ), (0 : ℝ)) +
        (((1 / 4 : ℝ≥0∞) * (3 / 4)) • Measure.dirac ((0 : ℝ), (4 : ℝ)) +
        ((1 / 4 : ℝ≥0∞) * (1 / 4)) • Measure.dirac ((4 : ℝ), (4 : ℝ))) := by
    simp only [twoPt, Measure.add_prod, Measure.prod_add, Measure.prod_smul_left,
      Measure.prod_smul_right, Measure.dirac_prod_dirac, smul_add, smul_smul]
  have hi : ∀ (c : ℝ≥0∞) (z : ℝ × ℝ), c ≠ ⊤ →
      Integrable (fun x : ℝ × ℝ => anonymousReceipt x.1 (fun _ : Unit => x.2))
        (c • Measure.dirac z) := fun c z hc =>
    (integrable_dirac (by simp)).smul_measure hc
  have hne : ∀ a b : ℝ≥0∞, a ≠ ⊤ → b ≠ ⊤ → a * b ≠ ⊤ := fun a b ha hb =>
    ENNReal.mul_ne_top ha hb
  rw [hprod, integral_add_measure ((hi _ _ (hne _ _ h34 h34)).add_measure
      (hi _ _ (hne _ _ h34 h14))) ((hi _ _ (hne _ _ h14 h34)).add_measure
      (hi _ _ (hne _ _ h14 h14))),
    integral_add_measure (hi _ _ (hne _ _ h34 h34)) (hi _ _ (hne _ _ h34 h14)),
    integral_add_measure (hi _ _ (hne _ _ h14 h34)) (hi _ _ (hne _ _ h14 h14))]
  simp only [integral_smul_measure, integral_dirac, receipt_pair, smul_eq_mul]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

/-- **The bound needs regularity.** On this nonnegative law the price `4` earns `1`, but the
sample price earns `1/4`, below half of it. -/
example : twoPt (Iio 0) = 0 ∧ ¬ IsRegular twoPt ∧
    ∫ v, anonymousReceipt (4 : ℝ) (fun _ : Unit => v) ∂twoPt = 1 ∧
    ∫ x, anonymousReceipt x.1 (fun _ : Unit => x.2) ∂twoPt.prod twoPt <
      1 / 2 * ∫ v, anonymousReceipt (4 : ℝ) (fun _ : Unit => v) ∂twoPt := by
  have h4 : ∫ v, anonymousReceipt (4 : ℝ) (fun _ : Unit => v) ∂twoPt = 1 := by
    rw [integral_anonymousReceipt_unit, acceptProb_twoPt]; norm_num
  refine ⟨twoPt_Iio_zero, not_isRegular_twoPt, h4, ?_⟩
  rw [singleSample_twoPt, h4]; norm_num

/-! ### Negative control: a negative point mass -/

/-- **The area bound needs nonnegative support.** At the point mass at `-1`, which is regular,
the revenue curve is `q ↦ -q` with area `-1/2`, while the sample price earns `-1`; the price `0`
earns `0`, more than twice the sample price. -/
example : IsRegular (Measure.dirac (-1 : ℝ)) ∧
    ∫ x, anonymousReceipt x.1 (fun _ : Unit => x.2)
      ∂(Measure.dirac (-1 : ℝ)).prod (Measure.dirac (-1)) <
      ∫ q in Ioc (0 : ℝ) 1, revenueCurve (Measure.dirac (-1 : ℝ)) q ∧
    ∫ x, anonymousReceipt x.1 (fun _ : Unit => x.2)
      ∂(Measure.dirac (-1 : ℝ)).prod (Measure.dirac (-1)) <
      1 / 2 * ∫ v, anonymousReceipt (0 : ℝ) (fun _ : Unit => v) ∂Measure.dirac (-1) := by
  have hs : ∫ x, anonymousReceipt x.1 (fun _ : Unit => x.2)
      ∂(Measure.dirac (-1 : ℝ)).prod (Measure.dirac (-1)) = -1 := by
    rw [Measure.dirac_prod_dirac, integral_dirac, anonymousReceipt_unit]; simp
  have hR : ∫ q in Ioc (0 : ℝ) 1, revenueCurve (Measure.dirac (-1 : ℝ)) q = -1 / 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun q => -q) fun q hq => by
        simp only [revenueCurve, quantilePrice_dirac hq]; ring,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_neg, integral_id]
    norm_num
  refine ⟨isRegular_dirac _, by rw [hs, hR]; norm_num, ?_⟩
  rw [hs, integral_anonymousReceipt_dirac]; norm_num

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.half_le_singleSampleRevenue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms half_le_singleSampleRevenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.half_sSup_le_singleSampleRevenue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms half_sSup_le_singleSampleRevenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.not_exists_fixedPrice_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_exists_fixedPrice_half

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.map_quantilePrice_restrict_Ioc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms map_quantilePrice_restrict_Ioc
