/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Weighted primitives at infinity

Let `f` be integrable on every interval `[0, t]` with `t ≥ 0`, and suppose
`f(t) / (t^r exp(δ t)) → x` as `t → ∞`. Write `A_l(t) = ∫₀ᵗ exp(-l s) f(s) ds`.
For `r ≥ 0` and `l < δ`, the ratio `A_l(t) / (t^r exp((δ - l)t))` tends to `x / (δ - l)`.
At the critical discount `l = δ`, `A_δ(t) / t^(r + 1)` tends to `x / (r + 1)` for `r ≥ 0`.

Under the same local interval integrability and growth assumptions, with any real `r`, suppose
also that `f` is nonnegative on `[0, ∞)` and a.e. strongly measurable on `(0, ∞)`. Then
`s ↦ exp(-K s) f(s)` is integrable on `(0, ∞)` whenever `K > δ`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.WeightedPrimitive

open MeasureTheory Filter Topology Set Real

/-- Integrability on every finite interval from zero to a nonnegative endpoint. -/
abbrev LocallyIntervalIntegrable (f : ℝ → ℝ) := ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t

/-- Integral from zero to the observation time. -/
def prim (f : ℝ → ℝ) (s : ℝ) := ∫ u in (0 : ℝ)..s, f u

/-- Exponential discount at rate `l` for time `t`. -/
def disc (l t : ℝ) := exp (-(l * t))
/-- Integral of the exponentially discounted source from zero to the observation time. -/
def sourceA (f : ℝ → ℝ) (l t : ℝ) := ∫ u in (0 : ℝ)..t, disc l u * f u

section
open MeasureTheory Filter Topology Set Real

/-- An eventual order on integrands gives an eventual order on primitives up to an additive
constant. -/
lemma prim_mono_const {g h : ℝ → ℝ} (hg : LocallyIntervalIntegrable g) (hh :
    LocallyIntervalIntegrable h) (he : g ≤ᶠ[atTop] h) :
    ∃ C : ℝ, ∀ᶠ t in atTop, prim g t ≤ C + prim h t := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp he
  let T := max 0 a
  have hT : 0 ≤ T := le_max_left ..
  refine ⟨prim g T - prim h T, (eventually_ge_atTop T).mono fun t ht => ?_⟩
  have hg' := (hg T hT).symm.trans (hg t (hT.trans ht))
  have hh' := (hh T hT).symm.trans (hh t (hT.trans ht))
  have hg'' := intervalIntegral.integral_add_adjacent_intervals (hg T hT) hg'
  have hh'' := intervalIntegral.integral_add_adjacent_intervals (hh T hT) hh'
  have hle := intervalIntegral.integral_mono_on ht hg' hh'
    (fun u hu => ha u ((le_max_right 0 a).trans hu.1))
  unfold prim; linarith only [hg'', hh'', hle]

private lemma primitive_ratio {g D d : ℝ → ℝ} (hg : LocallyIntervalIntegrable g) (hd :
    LocallyIntervalIntegrable d) {x : ℝ}
    (hlim : Tendsto (fun t => g t / d t) atTop (𝓝 x)) (hpos : ∀ᶠ t in atTop, 0 < d t)
    (hD : Tendsto D atTop atTop) (hprim : ∃ C, ∀ᶠ t in atTop, prim d t = D t + C) :
    Tendsto (fun t => prim g t / D t) atTop (𝓝 x) := by
  obtain ⟨B, hB⟩ := hprim
  have local_mul (k : ℝ) : LocallyIntervalIntegrable (fun t => k * d t) := fun t ht =>
    (hd t ht).const_mul k
  have prim_mul (k t : ℝ) : prim (fun t => k * d t) t = k * prim d t :=
    intervalIntegral.integral_const_mul k d
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨k, hak, hkx⟩ := exists_between ha
    obtain ⟨C, hC⟩ := prim_mono_const (local_mul k) hg (by
      filter_upwards [(tendsto_order.mp hlim).1 k hkx, hpos] with t ht hd; exact
        ((lt_div_iff₀ hd).mp ht).le)
    have small := (tendsto_order.mp (hD.const_div_atTop (k * B - C))).1 (a - k) (by linarith)
    filter_upwards [small, hC, hB, hD.eventually_gt_atTop 0] with t ht hc hb hD'
    rw [prim_mul, hb] at hc
    rw [lt_div_iff₀ hD'] at ht ⊢
    nlinarith only [ht, hc]
  · intro a ha
    obtain ⟨k, hxk, hka⟩ := exists_between ha
    obtain ⟨C, hC⟩ := prim_mono_const hg (local_mul k) (by
      filter_upwards [hlim.eventually_lt_const hxk, hpos] with t ht hd; exact
        ((div_lt_iff₀ hd).mp ht).le)
    have small := (hD.const_div_atTop (C + k * B)).eventually_lt_const (show 0 < a - k by linarith)
    filter_upwards [small, hC, hB, hD.eventually_gt_atTop 0] with t ht hc hb hD'
    rw [prim_mul, hb] at hc
    rw [div_lt_iff₀ hD'] at ht ⊢
    nlinarith only [ht, hc]

/-- The polynomial–exponential weight with power `r` and rate `a`. -/
def weight (r a t : ℝ) := t ^ r * exp (a * t)
/-- The source divided by the polynomial–exponential weight tends to `x` at infinity. -/
abbrev HasSourceGrowth (f : ℝ → ℝ) (r δ x : ℝ) := Tendsto (fun t => f t / weight r δ t) atTop (𝓝 x)
/-- Exponential discounting preserves integrability on bounded intervals. -/
lemma localDisc {f : ℝ → ℝ} (hf : LocallyIntervalIntegrable f) (l : ℝ) :
    LocallyIntervalIntegrable (fun s => disc l s * f s) :=
  fun t ht => (hf t ht).continuousOn_mul (by unfold disc; fun_prop)

/-- At the critical exponential discount, the integrated source divided by the next power of time
tends to `x / (r + 1)`. -/
lemma critical_mean {f : ℝ → ℝ} (hi : LocallyIntervalIntegrable f) {r δ x : ℝ} (hr : 0 ≤ r) (hlim :
    HasSourceGrowth f r δ x) :
    Tendsto (fun t : ℝ => sourceA f δ t / t ^ (r + 1)) atTop (𝓝 (x / (r + 1))) := by
  let d (u : ℝ) := (r + 1) * u ^ r
  have hd : LocallyIntervalIntegrable d := fun t _ =>
    ((continuous_rpow_const hr).const_mul (r + 1)).intervalIntegrable ..
  have h₁ : 0 < r + 1 := by linarith
  apply primitive_ratio (localDisc hi δ) hd _ _ (tendsto_rpow_atTop h₁)
  · refine ⟨0, .of_forall fun t => ?_⟩
    simp [prim, d, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < r)), zero_rpow h₁.ne']; field_simp
  · apply (hlim.div_const (r + 1)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    unfold weight d disc
    simp only [exp_neg, div_eq_mul_inv, mul_inv]; ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using mul_pos h₁ (rpow_pos_of_pos ht _)

/-- Below the source's exponential rate, the discounted primitive has limiting coefficient `x /
(δ - l)`. -/
lemma slow_mean {f : ℝ → ℝ} (hi : LocallyIntervalIntegrable f) {r δ l x : ℝ} (hr : 0 ≤ r) (hlt :
    l < δ) (hlim : HasSourceGrowth f r δ x) :
    Tendsto (fun t : ℝ => sourceA f l t / weight r (δ - l) t) atTop (𝓝 (x / (δ - l))) := by
  let a := δ - l
  have ha : 0 < a := sub_pos.mpr hlt
  let D := weight r a
  let d (u : ℝ) := if 1 ≤ u then D u * (a + r / u) else 0
  have hd : LocallyIntervalIntegrable d := by
    let v (u : ℝ) := D u * (a + r / max 1 u)
    have hvc : Continuous v := by
      unfold v D weight
      fun_prop (disch := first | assumption | positivity | exact fun u =>
        (lt_of_lt_of_le one_pos (le_max_left 1 u)).ne')
    have he : d = (Ici 1).indicator v := by ext u; by_cases hu :
      1 ≤ u <;> simp [d, v, Set.indicator, hu]
    intro t ht
    rw [he, intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact (hvc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ici
  have hDer (u : ℝ) (hu : 1 ≤ u) : HasDerivAt D (d u) u := by
    have hpos := lt_of_lt_of_le one_pos hu
    have h := (hasDerivAt_rpow_const (p := r) (Or.inl hpos.ne')).mul
      (((hasDerivAt_id' u).const_mul a).exp)
    convert h using 1
    · rfl
    · unfold d D weight; rw [ite_eq_left hu, rpow_sub hpos, rpow_one]; ring
  have hD : Tendsto D atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact le_mul_of_one_le_left (exp_pos _).le (one_le_rpow ht hr)
  refine primitive_ratio (localDisc hi l) hd ?_ ?_ hD ?_
  · have hrat : Tendsto (fun t : ℝ => a + r / t) atTop (𝓝 a) :=
    by simpa using (tendsto_id.const_div_atTop r).const_add a
    apply (hlim.div hrat ha.ne').congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hE : exp (δ * t) = exp (l * t) * exp (a * t) := by rw [← exp_add]; unfold a; congr 1; ring
    change f t / weight r δ t / (a + r / t) = disc l t * f t / d t
    simp only [disc, exp_neg, weight, d, ite_eq_left ht, D, hE, div_eq_mul_inv, mul_inv]; ring
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht' := lt_of_lt_of_le one_pos ht
    simp only [d, ite_eq_left ht, D, weight]; positivity
  · refine ⟨prim d 1 - D 1, (eventually_ge_atTop (1 : ℝ)).mono fun t ht => ?_⟩
    have hi' := (hd 1 zero_le_one).symm.trans (hd t (zero_le_one.trans ht))
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hDer u (show 1 ≤ u from (uIcc_of_le ht ▸ hu).1)) hi'
    have H' := intervalIntegral.integral_add_adjacent_intervals (hd 1 zero_le_one) hi'
    change (∫ u in (0 : ℝ)..t, d u) = _; unfold prim; linarith

end

/-- Discounting faster than the source's exponential growth makes it integrable on the positive
half-line. -/
lemma source_integrable {f : ℝ → ℝ} {r δ x K : ℝ} (hf : LocallyIntervalIntegrable f) (hm :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hp : ∀ u, 0 ≤ u → 0 ≤ f u) (hlim : HasSourceGrowth f r δ x) (hK : δ < K) :
      IntegrableOn (fun u => disc K u * f u) (Ioi 0) := by
  let a := (K - δ) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have C : Tendsto (fun t => f t / weight r δ t * (t ^ r * exp (-a * t))) atTop (𝓝 0) :=
    (mul_zero x) ▸ hlim.mul (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r a ha)
  have H : ∀ᶠ t in atTop, disc K t * f t ≤ exp (-a * t) := by
    filter_upwards [C.eventually_le_const zero_lt_one, eventually_gt_atTop (0 : ℝ)] with t hc ht
    have hpos := rpow_pos_of_pos ht r
    change f t / (t ^ r * exp (δ * t)) * (t ^ r * exp (-a * t)) ≤ 1 at hc
    have heq : disc K t = exp (-a * t) * exp (-a * t) / exp (δ * t) := by
      unfold disc; rw [← exp_add, ← exp_sub]; unfold a; congr 1; ring
    rw [heq]
    have H' : f t * exp (-a * t) / exp (δ * t) ≤ 1 := by
      convert hc using 1; field_simp
    calc _ = exp (-a * t) * (f t * exp (-a * t) / exp (δ * t)) := by ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left H' (exp_pos _).le
  obtain ⟨T, hT⟩ := eventually_atTop.mp H
  let L := max T 0
  have hL : 0 ≤ L := le_max_right ..
  rw [← Ioc_union_Ioi_eq_Ioi hL, integrableOn_union]
  refine ⟨(localDisc hf K L hL).1, (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) L).mono' ?_ ?_⟩
  · have hsub : Ioi L ⊆ Ioi 0 := Ioi_subset_Ioi hL
    have hm' := hm.mono_measure (Measure.restrict_mono_set (μ := volume) hsub)
    exact (by unfold disc; fun_prop : Measurable (disc K)).aestronglyMeasurable.mul hm'
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ disc K t from (exp_pos _).le)
      (hp _ (hL.trans ht.le)))]
    exact hT _ ((le_max_left T 0).trans ht.le)

end MathlibExt.Analysis.WeightedPrimitive

end
