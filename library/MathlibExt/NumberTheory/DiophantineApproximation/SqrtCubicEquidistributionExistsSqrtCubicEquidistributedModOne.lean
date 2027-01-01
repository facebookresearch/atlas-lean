/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import MathlibExt.NumberTheory.DiophantineApproximation.DistRoundPowFourierExpansion
public import MathlibExt.NumberTheory.DiophantineApproximation.SquarePyramidalEquidistribution

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import MathlibExt.NumberTheory.DiophantineApproximation.WeylCriterion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Square roots of cubic polynomials modulo one

`MetaMathlibExt.exists_sqrt_cubic_equidistributed_mod_one` gives a quantitative exponential
sum bound and the resulting uniform distribution for square roots of cubics.
-/

open Filter

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Real Finset
open scoped Topology ComplexConjugate

private noncomputable def wave (x : ℝ) := Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)

private lemma wave_norm (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma wave_step (x y : ℝ) : wave y = wave x * wave (Int.fract (y - x)) := by
  unfold wave
  symm
  rw [← Complex.exp_add, Int.fract, ← mul_one (Complex.exp _),
    ← Complex.exp_int_mul_two_pi_mul_I ⌊y - x⌋, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private noncomputable def ct (x : ℝ) := cos (π * x) / sin (π * x)

private lemma sin_lower {δ x : ℝ} (h : 0 < δ) (hx : δ ≤ x) (hx' : x ≤ 1 - δ) :
    δ ≤ sin (π * x) := by
  rcases le_total x (1 / 2) with hl | hl
  · have H := Real.le_sin_mul (x := 2 * x) (by linarith) (by linarith)
    rw [show π / 2 * (2 * x) = π * x by ring] at H
    linarith
  · have H := Real.le_sin_mul (x := 2 * (1 - x)) (by linarith) (by linarith)
    rw [show π / 2 * (2 * (1 - x)) = π - π * x by ring, sin_pi_sub] at H
    linarith

private lemma ct_bound {δ x : ℝ} (h : 0 < δ) (hx : δ ≤ x) (hx' : x ≤ 1 - δ) :
    |ct x| ≤ 1 / δ := by
  have hs := sin_lower h hx hx'
  rw [ct, abs_div, abs_of_pos (h.trans_le hs)]
  exact div_le_div₀ zero_le_one (abs_cos_le_one _) h hs

private lemma ct_mono {δ x y : ℝ} (h : 0 < δ) (hx : δ ≤ x) (hy : y ≤ 1 - δ)
    (hxy : x ≤ y) : ct y ≤ ct x := by
  have hs := sin_nonneg_of_nonneg_of_le_pi
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hxy pi_pos.le))
    (show π * y - π * x ≤ π by nlinarith [pi_pos])
  rw [sin_sub] at hs
  exact (div_le_div_iff₀ (h.trans_le (sin_lower h (hx.trans hxy) hy))
    (h.trans_le (sin_lower h hx (hxy.trans hy)))).mpr (by linarith)

private noncomputable def weight (u : ℝ) : ℂ := 1 + u * Complex.I

private lemma cancel_wave {δ x : ℝ} (h : 0 < δ) (hx : δ ≤ x) (hx' : x ≤ 1 - δ) :
    2 + wave x * weight (ct x) - weight (ct x) = 0 := by
  have hs : (sin (π * x) : ℂ) ≠ 0 := by
    exact_mod_cast (h.trans_le (sin_lower h hx hx')).ne'
  have he : wave x * Complex.exp (((-(π * x) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((π * x : ℝ) : ℂ) * Complex.I) := by
    rw [wave, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  apply mul_right_cancel₀ (Complex.exp_ne_zero (((-(π * x) : ℝ) : ℂ) * Complex.I))
  rw [sub_mul, add_mul, mul_right_comm (wave x), he, zero_mul, Complex.exp_mul_I,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, cos_neg, sin_neg, weight, ct, Complex.ofReal_div, Complex.ofReal_neg]
  field_simp
  linear_combination 2 * (sin (π * x) : ℂ) * cos (π * x) * Complex.I_sq

-- Within each unit interval, the two short end pieces pay for individual terms.
-- On the middle piece the variation of the cotangent pays for the whole sum.
private noncomputable def coeff (δ x : ℝ) :=
  if x < δ then 0 else if 1 - δ < x then 0 else ct x

private noncomputable def cost (δ x : ℝ) :=
  if x < δ then 2 * x / δ ^ 2 else
  if 1 - δ < x then 10 * (1 / δ) - 2 * (1 - x) / δ ^ 2 else 6 * (1 / δ) - ct x

private lemma edge {δ x : ℝ} (h : 0 < δ) (hx : 0 ≤ x) (hx' : x < δ) :
    0 ≤ 2 * x / δ ^ 2 ∧ 2 * x / δ ^ 2 ≤ 2 * (1 / δ) := by
  refine ⟨by positivity, ?_⟩
  field_simp
  linarith

private lemma bounds {δ x : ℝ} (h : 0 < δ) (hx : 0 ≤ x) (hx' : x < 1) :
    |coeff δ x| ≤ 1 / δ ∧ 0 ≤ cost δ x ∧ cost δ x ≤ 10 * (1 / δ) := by
  have hp : 0 < 1 / δ := by positivity
  unfold coeff cost
  split_ifs with h₁ h₂
  · rw [abs_zero]
    obtain ⟨a, b⟩ := edge h hx h₁
    exact ⟨hp.le, a, by linarith⟩
  · rw [abs_zero]
    obtain ⟨a, b⟩ := edge h (sub_nonneg.mpr hx'.le) (show 1 - x < δ by linarith)
    exact ⟨hp.le, by linarith, by linarith⟩
  · obtain ⟨a, b⟩ := abs_le.mp (ct_bound h (le_of_not_gt h₁) (le_of_not_gt h₂))
    exact ⟨abs_le.mpr ⟨a, b⟩, by linarith, by linarith⟩

private lemma local_cost {δ x y : ℝ} (h : 0 < δ) (hx : 0 ≤ x) (hy : y < 1)
    (hd : δ ^ 2 ≤ y - x) :
    ‖(2 : ℂ) + wave x * weight (coeff δ y) - weight (coeff δ x)‖ ≤
      cost δ y - cost δ x := by
  have hxy : x ≤ y := by nlinarith
  have hp : 0 < 1 / δ := by positivity
  have gap : 2 ≤ 2 * y / δ ^ 2 - 2 * x / δ ^ 2 := by
    rw [← sub_div, le_div_iff₀ (by positivity)]
    linarith
  have both : ‖(2 : ℂ) + wave x * weight 0 - weight 0‖ ≤ 2 := by
    simp only [weight, Complex.ofReal_zero, zero_mul, add_zero, mul_one]
    rw [show (2 : ℂ) + wave x - 1 = wave x + 1 by ring]
    simpa [wave_norm, one_add_one_eq_two] using norm_add_le (wave x) 1
  have diff (u v : ℝ) : ‖weight u - weight v‖ = |u - v| := by
    rw [show weight u - weight v = ((u - v : ℝ) : ℂ) * Complex.I by
      unfold weight; push_cast; ring, norm_mul]
    rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  unfold coeff cost
  by_cases xl : x < δ
  · simp only [ite_eq_left xl]
    obtain ⟨_, el⟩ := edge h hx xl
    have small (hyδ : ¬y < δ) : 1 ≤ 1 / δ := (le_div_iff₀ h).mpr (by linarith)
    split_ifs with yl yr
    all_goals try have hsmall := small yl
    · exact both.trans gap
    · obtain ⟨_, er⟩ := edge h (sub_nonneg.mpr hy.le) (show 1 - y < δ by linarith)
      exact both.trans (by linarith)
    · have b := ct_bound h (le_of_not_gt yl) (le_of_not_gt yr)
      rw [show (2 : ℂ) + wave x * weight (ct y) - weight 0 =
        (2 + wave x * weight 0 - weight 0) + wave x * (weight (ct y) - weight 0) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul, wave_norm, one_mul, diff, sub_zero]
      linarith [le_abs_self (ct y)]
  simp only [ite_eq_right xl, ite_eq_right (show ¬y < δ by linarith)]
  by_cases xr : 1 - δ < x
  · have yr : 1 - δ < y := by linarith
    simp only [ite_eq_left xr, ite_eq_left yr]
    exact both.trans (by ring_nf at gap ⊢; linarith)
  simp only [ite_eq_right xr]
  have hc := cancel_wave h (le_of_not_gt xl) (le_of_not_gt xr)
  have eq (v : ℝ) : ‖(2 : ℂ) + wave x * weight v - weight (ct x)‖ = |v - ct x| := by
    rw [show (2 : ℂ) + wave x * weight v - weight (ct x) =
      wave x * (weight v - weight (ct x)) by linear_combination hc,
      norm_mul, wave_norm, one_mul, diff]
  split_ifs with yr
  · obtain ⟨_, er⟩ := edge h (sub_nonneg.mpr hy.le) (show 1 - y < δ by linarith)
    rw [eq, zero_sub, abs_neg]
    linarith [ct_bound h (le_of_not_gt xl) (le_of_not_gt xr), neg_le_abs (ct x)]
  · rw [eq, abs_of_nonpos (sub_nonpos.mpr (ct_mono h (le_of_not_gt xl)
      (le_of_not_gt yr) hxy))]
    linarith

private noncomputable def budget (δ x : ℝ) :=
  16 * (1 + 1 / δ) * (⌊x⌋ : ℝ) + cost δ (Int.fract x)

private lemma weight_le {δ : ℝ} (h : 0 < δ) (x : ℝ) :
    ‖weight (coeff δ (Int.fract x))‖ ≤ 1 + 1 / δ := by
  apply (norm_add_le _ _).trans
  simpa using (bounds h (Int.fract_nonneg x) (Int.fract_lt_one x)).1

private lemma step_cost {δ x y : ℝ} (h : 0 < δ) (hd : δ ^ 2 ≤ y - x) :
    ‖(2 : ℂ) + wave (Int.fract x) * weight (coeff δ (Int.fract y)) -
      weight (coeff δ (Int.fract x))‖ ≤ budget δ y - budget δ x := by
  unfold budget
  rcases (Int.floor_mono (show x ≤ y by nlinarith)).eq_or_lt with he | hl
  · rw [he, add_sub_add_left_eq_sub]
    apply local_cost h (Int.fract_nonneg x) (Int.fract_lt_one y)
    rw [Int.fract, Int.fract, he]
    linarith
  have hf : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast Int.add_one_le_of_lt hl
  have hm := mul_le_mul_of_nonneg_left hf (show 0 ≤ 16 * (1 + 1 / δ) by positivity)
  apply (norm_sub_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [norm_mul, wave_norm, one_mul, Complex.norm_ofNat]
  linarith [(bounds h (Int.fract_nonneg x) (Int.fract_lt_one x)).2.2,
    (bounds h (Int.fract_nonneg y) (Int.fract_lt_one y)).2.1,
    weight_le h x, weight_le h y, show 0 < 1 / δ by positivity]


private lemma sum_bound (f : ℕ → ℝ) {T U : ℕ} (hTU : T ≤ U) {δ : ℝ} (h : 0 < δ)
    (hT : 0 ≤ f (T + 1) - f T)
    (hd : ∀ n, T ≤ n → n < U →
      δ ^ 2 ≤ (f (n + 2) - f (n + 1)) - (f (n + 1) - f n)) :
    ‖∑ n ∈ Ico T U, wave (f n)‖ ≤ 16 * (1 + 1 / δ) * (f (U + 1) - f U + 1) := by
  let D (n : ℕ) := f (n + 1) - f n
  let w (n : ℕ) := wave (f n) * weight (coeff δ (Int.fract (D n)))
  have hw (n : ℕ) : ‖w n‖ ≤ 1 + 1 / δ := by
    unfold w
    rw [norm_mul, wave_norm, one_mul]
    exact weight_le h _
  have H (u : ℕ) (hu : T ≤ u) (hu' : u ≤ U) :
      ‖2 * (∑ n ∈ Ico T u, wave (f n)) + w u‖ ≤ 1 + 1 / δ + budget δ (D u) := by
    induction u, hu using Nat.le_induction with
    | base =>
      simp only [Ico_self, sum_empty, mul_zero, zero_add]
      apply (hw T).trans
      have hl : 0 ≤ (⌊D T⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hT
      exact le_add_of_nonneg_right (add_nonneg (by positivity)
        (bounds h (Int.fract_nonneg _) (Int.fract_lt_one _)).2.1)
    | succ n hn ih =>
      have hs : ‖2 * wave (f n) + w (n + 1) - w n‖ ≤ budget δ (D (n + 1)) - budget δ (D n) := by
        rw [show 2 * wave (f n) + w (n + 1) - w n = wave (f n) *
          (2 + wave (Int.fract (D n)) * weight (coeff δ (Int.fract (D (n + 1)))) -
            weight (coeff δ (Int.fract (D n)))) by
              unfold w
              rw [wave_step (f n) (f (n + 1))]
              unfold D
              ring, norm_mul, wave_norm, one_mul]
        exact step_cost h (hd n hn hu')
      rw [sum_Ico_succ_top hn, mul_add, add_assoc, ← add_sub_cancel_left
        (w n) (2 * wave (f n) + w (n + 1)), add_sub_assoc, ← add_assoc]
      exact (norm_add_le _ _).trans (by linarith [ih (by omega)])
  have HB := H U hTU le_rfl
  have HN := norm_sub_le (2 * (∑ n ∈ Ico T U, wave (f n)) + w U) (w U)
  rw [add_sub_cancel_right, norm_mul, Complex.norm_ofNat] at HN
  unfold budget at HB
  have hl := mul_le_mul_of_nonneg_left (Int.floor_le (D U))
    (show 0 ≤ 16 * (1 + 1 / δ) by positivity)
  change _ ≤ 16 * (1 + 1 / δ) * (D U + 1)
  linarith [hw U, (bounds h (Int.fract_nonneg (D U)) (Int.fract_lt_one _)).2.2,
    norm_nonneg (∑ n ∈ Ico T U, wave (f n)), show 0 < 1 / δ by positivity]


private lemma cubic_derivatives {a b c d : ℝ} (ha : 0 < a) :
    let q := fun x : ℝ => a * x ^ 3 + b * x ^ 2 + c * x + d
    ∃ (v w : ℝ → ℝ) (K k : ℝ), 0 < K ∧ 0 < k ∧ ∀ᶠ x in atTop,
      0 < q x ∧ HasDerivAt (fun t => √(q t)) (v x) x ∧ HasDerivAt v (w x) x ∧
      0 ≤ v x ∧ v x ≤ K * √x ∧ k ≤ w x * √x := by
  intro q
  let p (x : ℝ) := 3 * a * x ^ 2 + 2 * b * x + c
  let r (x : ℝ) := 6 * a * x + 2 * b
  let v (x : ℝ) := p x / (2 * √(q x))
  let w (x : ℝ) := (r x - 2 * v x ^ 2) / (2 * √(q x))
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hq : Tendsto (fun x => q x / x ^ 3) atTop (𝓝 a) := by
    have H := (show Continuous (fun t : ℝ => a + b * t + c * t ^ 2 + d * t ^ 3) by
      fun_prop).continuousAt.tendsto.comp hi
    simp only [Function.comp_def, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp [q]
    field_simp
  have hp : Tendsto (fun x => p x / x ^ 2) atTop (𝓝 (3 * a)) := by
    have H := (show Continuous (fun t : ℝ => 3 * a + 2 * b * t + c * t ^ 2) by
      fun_prop).continuousAt.tendsto.comp hi
    simp [Function.comp_def] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp [p]
    field_simp
  have hr : Tendsto (fun x => r x / x) atTop (𝓝 (6 * a)) := by
    have H := (show Continuous (fun t : ℝ => 6 * a + 2 * b * t) by
      fun_prop).continuousAt.tendsto.comp hi
    simp [Function.comp_def] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp [r]
    field_simp
  have hs : Tendsto (fun x => 2 * √(q x) / (x * √x)) atTop (𝓝 (2 * √a)) := by
    apply (hq.sqrt.const_mul 2).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ), hq.eventually (Ioi_mem_nhds ha)] with x hx h
    have H : 0 < q x := (div_pos_iff_of_pos_right (by positivity : 0 < x ^ 3)).mp h
    rw [Real.sqrt_div H.le, show x ^ 3 = x ^ 2 * x by ring, Real.sqrt_mul (sq_nonneg x),
      Real.sqrt_sq hx.le, mul_div_assoc]
  let A := 3 * a / (2 * √a)
  let B := (6 * a - 2 * A ^ 2) / (2 * √a)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by
    apply div_pos _ (by positivity)
    unfold A
    rw [div_pow, mul_pow 2, Real.sq_sqrt ha.le]
    field_simp
    nlinarith
  have hv : Tendsto (fun x => v x / √x) atTop (𝓝 A) := by
    apply (hp.div hs (by positivity)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ), hq.eventually (Ioi_mem_nhds ha)] with x hx h
    have H : 0 < q x := (div_pos_iff_of_pos_right (by positivity : 0 < x ^ 3)).mp h
    simp only [Pi.div_apply, v]
    field_simp
    rw [Real.sq_sqrt hx.le]
  have hw : Tendsto (fun x => w x * √x) atTop (𝓝 B) := by
    apply ((hr.sub ((hv.pow 2).const_mul 2)).div hs (by positivity)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Pi.div_apply, w]
    rw [div_pow (v x), Real.sq_sqrt hx.le, div_div_eq_mul_div]
    ring_nf
    field_simp
  refine ⟨v, w, A + 1, B / 2, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hq.eventually (Ioi_mem_nhds ha),
    hv.eventually (Ioi_mem_nhds hA), hv.eventually (Iio_mem_nhds (show A < A + 1 by linarith)),
    hw.eventually (Ioi_mem_nhds (show B / 2 < B by linarith))] with x hx h hl hu hw'
  have H : 0 < q x := (div_pos_iff_of_pos_right (by positivity : 0 < x ^ 3)).mp h
  have hq' : HasDerivAt q (p x) x := by
    unfold q p
    convert (((((hasDerivAt_id' x).pow 3).const_mul a).add
      (((hasDerivAt_id' x).pow 2).const_mul b)).add
        ((hasDerivAt_id' x).const_mul c)).add_const d using 1
    norm_num
    ring
  have hp' : HasDerivAt p (r x) x := by
    unfold p r
    convert ((((hasDerivAt_id' x).pow 2).const_mul (3 * a)).add
      ((hasDerivAt_id' x).const_mul (2 * b))).add_const c using 1
    norm_num
    ring
  have hf := hq'.sqrt H.ne'
  have sx : 0 < √x := by positivity
  refine ⟨H, hf, ?_, (div_pos_iff_of_pos_right sx).mp (show 0 < v x / √x from hl) |>.le,
    ((div_lt_iff₀ sx).mp hu).le, le_of_lt hw'⟩
  unfold w v
  convert hp'.div (hf.const_mul 2) (by positivity) using 1
  field_simp


private lemma unit_slope (f v : ℝ → ℝ) (x : ℝ)
    (hd : ∀ t, x ≤ t → HasDerivAt f (v t) t) :
    ∃ t ∈ Set.Ioo x (x + 1), v t = f (x + 1) - f x := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f v (show x < x + 1 by linarith)
    (fun u hu => (hd u hu.1).continuousAt.continuousWithinAt)
    (fun u hu => hd u hu.1.le)
  exact ⟨t, ht, by simpa using he⟩

private lemma increment_bounds (f v w : ℝ → ℝ) {T N : ℕ} {K k : ℝ}
    (hT : 1 ≤ T) (hN : T ≤ N) (hK : 0 < K) (hk : 0 < k)
    (hd : ∀ x : ℝ, T ≤ x → HasDerivAt f (v x) x ∧ HasDerivAt v (w x) x ∧
      0 ≤ v x ∧ v x ≤ K * √x ∧ k ≤ w x * √x) :
    let D := fun n : ℕ => f (↑n + 1) - f n
    0 ≤ D T ∧ D (N + 1) ≤ K * (2 * √N) ∧
    ∀ n, T ≤ n → n < N + 1 → k / (2 * √N) ≤ D (n + 1) - D n := by
  intro D
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hT.trans hN
  have hs (x : ℝ) (hx : x ≤ N + 2) : √x ≤ 2 * √N := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N)]
    linarith
  have hf (x : ℝ) (hx : T ≤ x) := (hd x hx).1
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, ht, he⟩ := unit_slope f v T hf
    unfold D
    rw [← he]
    exact (hd t ht.1.le).2.2.1
  · have h : (T : ℝ) ≤ ↑(N + 1) := by exact_mod_cast Nat.le_succ_of_le hN
    obtain ⟨t, ht, he⟩ := unit_slope f v (N + 1 : ℕ) (fun u hu => hf u (h.trans hu))
    unfold D
    rw [← he]
    apply (hd t (h.trans ht.1.le)).2.2.2.1.trans
    apply mul_le_mul_of_nonneg_left (hs t _) hK.le
    push_cast at ht
    linarith [ht.2]
  · intro n htn hnn
    have H : (T : ℝ) ≤ n := by exact_mod_cast htn
    have H' : (n : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ hnn
    obtain ⟨t, ht, he⟩ := unit_slope (fun x => f (x + 1) - f x)
      (fun x => v (x + 1) - v x) n (by
        intro u hu
        simpa using! ((hf (u + 1) (by linarith)).comp u
          ((hasDerivAt_id' u).add_const 1)).sub (hf u (H.trans hu)))
    obtain ⟨s, hs', he'⟩ := unit_slope v w t
      (fun u hu => (hd u (H.trans (ht.1.le.trans hu))).2.1)
    have hst := H.trans (ht.1.le.trans hs'.1.le)
    have hl := (hd s hst).2.2.2.2
    have hw : 0 ≤ w s := nonneg_of_mul_nonneg_left (hk.le.trans hl)
      (Real.sqrt_pos.mpr (lt_of_lt_of_le (by exact_mod_cast (show 0 < T from hT)) hst))
    unfold D
    push_cast
    rw [← he, ← he']
    exact (div_le_iff₀ (by positivity)).mpr (hl.trans (mul_le_mul_of_nonneg_left
      (hs s (by linarith [ht.2, hs'.2])) hw))


private lemma scale_bound {g X K L : ℝ} (hg : 1 ≤ g) (hX : 1 ≤ X)
    (hK : 0 < K) (hL : 0 < L) :
    16 * (1 + 1 / (L * √g / X ^ (1 / 4 : ℝ))) * (g * (K * (2 * √X)) + 1) ≤
      16 * (2 * K + 1) * (1 + 1 / L) *
        (√g * X ^ (3 / 4 : ℝ) + g * √X) := by
  have hg' : 0 < g := by linarith
  have hx : 0 < X := by linarith
  have h1 : 1 ≤ g * √X :=
    one_le_mul_of_one_le_of_one_le hg (by simpa using Real.sqrt_le_sqrt hX)
  have he : 1 / (L * √g / X ^ (1 / 4 : ℝ)) * (g * √X) =
      1 / L * (√g * X ^ (3 / 4 : ℝ)) := by
    rw [show (3 / 4 : ℝ) = 1 / 4 + 1 / 2 by norm_num, Real.rpow_add hx,
      ← Real.sqrt_eq_rpow]
    field_simp
    rw [Real.sq_sqrt hg'.le]
  calc
    _ ≤ 16 * (1 + 1 / (L * √g / X ^ (1 / 4 : ℝ))) * ((2 * K + 1) * (g * √X)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 16 * (2 * K + 1) * (g * √X + 1 / L * (√g * X ^ (3 / 4 : ℝ))) := by
      rw [← he]
      ring
    _ ≤ _ := by
      rw [mul_assoc (16 * _)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [show 0 ≤ √g * X ^ (3 / 4 : ℝ) by positivity,
        show 0 ≤ 1 / L * (g * √X) by positivity]

private lemma abs_wave_sum (s : Finset ℕ) (f : ℕ → ℝ) (g : ℝ) :
    ‖∑ n ∈ s, wave (g * f n)‖ = ‖∑ n ∈ s, wave (|g| * f n)‖ := by
  rcases le_total 0 g with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h, ← Complex.norm_conj (∑ n ∈ s, wave (g * f n)), map_sum]
  congr 1
  apply sum_congr rfl
  intro n _
  rw [wave, wave, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private lemma quantitative (f v w : ℝ → ℝ) {T : ℕ} {K k : ℝ}
    (hT : 1 ≤ T) (hK : 0 < K) (hk : 0 < k)
    (hd : ∀ x : ℝ, T ≤ x → HasDerivAt f (v x) x ∧ HasDerivAt v (w x) x ∧
      0 ≤ v x ∧ v x ≤ K * √x ∧ k ≤ w x * √x) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, T ≤ N → ∀ γ : ℤ, γ ≠ 0 →
      ‖∑ n ∈ Ico T (N + 1), wave (γ * f n)‖ ≤
        C * (√|(γ : ℝ)| * (N : ℝ) ^ (3 / 4 : ℝ) + |(γ : ℝ)| * √N) := by
  let L := √(k / 2)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨16 * (2 * K + 1) * (1 + 1 / L), by positivity, ?_⟩
  intro N hN γ hγ
  let g : ℝ := |(γ : ℝ)|
  have hg : 1 ≤ g := by
    unfold g
    exact_mod_cast Int.one_le_abs hγ
  have hg' : 0 < g := by linarith
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hT.trans hN
  have hp : (0 : ℝ) < N := by linarith
  let δ := L * √g / (N : ℝ) ^ (1 / 4 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ ^ 2 = g * (k / (2 * √N)) := by
    unfold δ L
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hg'.le,
      ← Real.rpow_mul_natCast hp.le, show (1 / 4 : ℝ) * ↑(2 : ℕ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    ring
  obtain ⟨h₀, h₁, h₂⟩ := increment_bounds f v w hT hN hK hk hd
  rw [abs_wave_sum _ (fun n => f n)]
  apply le_trans _ (scale_bound hg hn hK hL)
  apply (sum_bound (fun n => g * f n) (Nat.le_succ_of_le hN) hδ ?_ ?_).trans
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← mul_sub]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (by simpa using h₁) hg'.le) _
  · rw [← mul_sub, Nat.cast_add, Nat.cast_one]
    exact mul_nonneg hg'.le h₀
  · intro n hn' hn''
    rw [he, ← mul_sub, ← mul_sub, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hg'.le
    simpa [add_assoc, one_add_one_eq_two] using h₂ n hn' hn''


private lemma shifted_mean (F : ℕ → ℂ) {T : ℕ} {A B C : ℝ} (hT : 1 ≤ T)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ M : ℕ, T ≤ M → ‖∑ n ∈ Ico T (M + 1), F n‖ ≤
      C * (A * (M : ℝ) ^ (3 / 4 : ℝ) + B * √M)) :
    Tendsto (fun N : ℕ => (1 / (N : ℂ)) * ∑ n ∈ range N, F (T + n)) atTop (𝓝 0) := by
  let D := C * (A + B) * (2 : ℝ) ^ (3 / 4 : ℝ)
  have hl : Tendsto (fun N : ℕ => D * (N : ℝ) ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).const_mul D
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hl
  filter_upwards [eventually_ge_atTop T] with N hN
  let M := T + N - 1
  have hm : T ≤ M := by unfold M; omega
  have hm' : (1 : ℝ) ≤ M := by exact_mod_cast hT.trans hm
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hmn : (M : ℝ) ≤ 2 * N := by exact_mod_cast (show M ≤ 2 * N by unfold M; omega)
  have H := h M hm
  rw [sum_Ico_eq_sum_range, show M + 1 - T = N by unfold M; omega] at H
  have H' : ‖∑ n ∈ range N, F (T + n)‖ ≤ D * (N : ℝ) ^ (3 / 4 : ℝ) := by
    apply H.trans
    have hs : √M ≤ (M : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hm' (by norm_num)
    calc
      _ ≤ C * ((A + B) * (M : ℝ) ^ (3 / 4 : ℝ)) := by
        rw [add_mul]
        gcongr
      _ ≤ C * ((A + B) * (2 * (N : ℝ)) ^ (3 / 4 : ℝ)) := by gcongr
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) hn.le]
        unfold D
        ring
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast,
    show (-(1 / 4) : ℝ) = 3 / 4 - 1 by norm_num, Real.rpow_sub_one hn.ne']
  convert mul_le_mul_of_nonneg_left H' (show 0 ≤ 1 / (N : ℝ) by positivity) using 1
  ring

end Helpers

/-- **Square roots of cubics with positive leading coefficient are uniformly distributed modulo
one.** Let $q(t) = a t^3 + b t^2 + c t + d$ with real coefficients $a, b, c, d$ and $a > 0$,
write $\{x\} = x - \lfloor x \rfloor$ for the fractional part of a real $x$, and let
$e(x) = e^{2\pi i x}$. Then there is an integer $T \ge 1$ with three properties. First,
$q(t) > 0$ for every real $t \ge T$. Second, the sequence $\sqrt{q(T)}, \sqrt{q(T + 1)}, \dots$
is uniformly distributed modulo one: for all real $\alpha, \beta$ with $0 \le \alpha < \beta \le 1$,
$$\lim_{N \to \infty} \frac{1}{N}
\#\bigl\{0 \le n < N : \alpha \le \{\sqrt{q(T + n)}\} < \beta\bigr\} = \beta - \alpha.$$
Third, there is a real constant $C$ such that for every integer $N \ge T$ and every nonzero
integer $\gamma$,
$$\Bigl|\sum_{n=T}^{N} e\bigl(\gamma \sqrt{q(n)}\bigr)\Bigr| \le
C \bigl(|\gamma|^{1/2} N^{3/4} + |\gamma| N^{1/2} + |\gamma|^{-1/2} N^{1/4} + 1\bigr).$$

Source: Anji Dong, Katerina Saettone, Kendra Song and Alexandru Zaharescu, *An Equidistribution
Result for Differences Associated with Square Pyramidal Numbers*, Journal of Integer Sequences 29
(2026), Article 26.5.5, Proposition 6 (`jis-2026-26.5.5-prop-6`). -/
public theorem exists_sqrt_cubic_equidistributed_mod_one {a b c d : ℝ} (ha : 0 < a) :
    ∃ T : ℕ, 1 ≤ T ∧ (∀ t : ℝ, (T : ℝ) ≤ t → 0 < a * t ^ 3 + b * t ^ 2 + c * t + d) ∧
      (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 →
        Tendsto (fun N : ℕ =>
          ((Finset.filter (fun n : ℕ =>
              α ≤ Int.fract (Real.sqrt (a * ((T + n : ℕ) : ℝ) ^ 3 + b * ((T + n : ℕ) : ℝ) ^ 2 +
                c * ((T + n : ℕ) : ℝ) + d)) ∧
              Int.fract (Real.sqrt (a * ((T + n : ℕ) : ℝ) ^ 3 + b * ((T + n : ℕ) : ℝ) ^ 2 +
                c * ((T + n : ℕ) : ℝ) + d)) < β)
            (Finset.range N)).card : ℝ) / (N : ℝ))
          atTop (nhds (β - α))) ∧
      ∃ C : ℝ, ∀ N : ℕ, T ≤ N → ∀ γ : ℤ, γ ≠ 0 →
        ‖∑ n ∈ Finset.Icc T N, Complex.exp (2 * Real.pi * Complex.I *
            ((γ * Real.sqrt (a * (n : ℝ) ^ 3 + b * (n : ℝ) ^ 2 + c * n + d) : ℝ) : ℂ))‖ ≤
          C * (|(γ : ℝ)| ^ (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) + |(γ : ℝ)| * (N : ℝ) ^ (1 / 2 : ℝ) +
            |(γ : ℝ)| ^ (-(1 / 2) : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) + 1)
    := by
  let q (x : ℝ) := a * x ^ 3 + b * x ^ 2 + c * x + d
  let f (x : ℝ) := Real.sqrt (q x)
  obtain ⟨v, w, K, k, hK, hk, H⟩ := cubic_derivatives (b := b) (c := c) (d := d) ha
  obtain ⟨u, hu⟩ := eventually_atTop.1 H
  obtain ⟨T, hT⟩ := exists_nat_ge (max u 1)
  have ht : 1 ≤ T := by exact_mod_cast (le_max_right u 1).trans hT
  have hd (x : ℝ) (hx : T ≤ x) := hu x (((le_max_left u 1).trans hT).trans hx)
  obtain ⟨C, hC, hc⟩ := quantitative f v w ht hK hk (fun x hx => (hd x hx).2)
  refine ⟨T, ht, fun x hx => (hd x hx).1, ?_, C, ?_⟩
  · apply (weyl_criterion (fun n => f (T + n : ℕ))).mpr
    intro γ hγ
    have he (x : ℝ) : Complex.exp (((2 * Real.pi * (γ : ℝ) * x : ℝ) : ℂ) * Complex.I) =
        wave (γ * x) := by rw [wave, mul_assoc (2 * Real.pi)]
    simp only [he]
    exact shifted_mean (fun n => wave (γ * f n)) ht (Real.sqrt_nonneg |(γ : ℝ)|)
      (abs_nonneg (γ : ℝ)) hC.le (fun M hM => hc M hM γ hγ)
  · intro N hN γ hγ
    have he (x : ℝ) : Complex.exp (2 * Real.pi * Complex.I * ((x : ℝ) : ℂ)) = wave x := by
      unfold wave
      congr 1
      push_cast
      ring
    have HN := hc N hN γ hγ
    rw [show Finset.Ico T (N + 1) = Finset.Icc T N by
      ext i; simp, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow] at HN
    simp only [he]
    apply HN.trans
    exact mul_le_mul_of_nonneg_left
      (le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right zero_le_one)) hC.le

end

end MetaMathlibExt
