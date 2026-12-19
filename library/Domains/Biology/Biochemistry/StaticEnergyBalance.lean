/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Batteries.Tactic.Alias

/-!
# The 3,500 kcal per pound energy-balance estimate

This model converts cumulative energy balance to a signed change in estimated body weight.
The rate is intake minus expenditure in kcal/day. Integrating over days gives kcal; dividing
by the model coefficient of 3,500 kcal/lb gives pounds. The coefficient is motivated by an
adipose-tissue estimate, not an identity for the composition of lost or gained body weight.
Holding the net rate fixed is a separate assumption. The resulting straight line need not
remain nonnegative: its extrapolation is a property of the estimate, not a physiological law.

## References

* K. D. Hall, “What is the required energy deficit per unit weight loss?”, *International
  Journal of Obesity* 32 (2008), 573–576, abstract and introduction.
  https://doi.org/10.1038/sj.ijo.0803720
* K. D. Hall and C. C. Chow, “Why is the 3500 kcal per pound weight loss rule wrong?”,
  *International Journal of Obesity* 37 (2013), discussion of initial versus cumulative balance.
  https://doi.org/10.1038/ijo.2013.112
-/

open Filter MeasureTheory Set
open scoped NNReal

namespace Domains.Biology.Biochemistry.StaticEnergyBalance

/-- The 3,500 kcal rule estimate of body weight in pounds after `t` days, starting from `W0`
pounds, given the energy balance `dEB` (energy intake minus energy expenditure) in kcal per
day: `W0 + (∫ s in 0..t, dEB s) / 3500`. Each 3,500 kcal of cumulative deficit counts as
one pound of body weight lost, and each 3,500 kcal of surplus as one pound gained. The
3,500 kcal in the denominator is the textbook figure for 1 lb of adipose tissue, used here
as an estimate for 1 lb of body-weight change; the two are not the same, because body
weight lost is not only adipose tissue. The integral is meaningful only when `dEB` is
interval-integrable from `0` to `t` (`IntervalIntegrable dEB volume 0 t`); otherwise Lean's
totalized integral returns zero.

Source: K. D. Hall and C. C. Chow, "Why is the 3500 kcal per pound weight loss rule
wrong?", *International Journal of Obesity* 37(12) (2013),
https://doi.org/10.1038/ijo.2013.112 (the integral of the energy balance is the cumulative
deficit).

Source: K. D. Hall, "What is the required energy deficit per unit weight loss?",
*International Journal of Obesity* 32(3) (2008), https://doi.org/10.1038/sj.ijo.0803720
(3,500 kcal per pound of weight loss).

Source: E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated
Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 26, "Obesity", Section VII.A,
"Caloric restriction" (1 lb of adipose tissue holds about 3,500 kcal). -/
@[expose] public noncomputable def weightRule (W0 : ℝ) (dEB : ℝ → ℝ) (t : ℝ) : ℝ :=
  W0 + (∫ s in (0 : ℝ)..t, dEB s) / 3500

/-- The static 3,500 kcal rule: the estimate when the energy balance is held at its starting
value `dEB0` kcal per day for all `s`, giving `W0 + dEB0 * t / 3500` pounds after `t` days.
Hall and Chow (2013) write this as `W(t) = W0 + ΔEB × t / 3500`. -/
@[expose] public noncomputable def staticWeight (W0 dEB0 : ℝ) (t : ℝ) : ℝ :=
  W0 + dEB0 * t / 3500

/-- **Integral and static forms of the 3,500 kcal rule, with no plateau under a deficit.**
For an interval-integrable energy balance `dEB`, the general estimate `weightRule` is `W0`
plus the cumulative balance over `0..t` divided by 3,500 (first conjunct). With the energy
balance held at its starting value `dEB0`, the integral estimate is the straight line
`staticWeight` (second conjunct), which changes by the same amount `dEB0 / 3500` pounds every
day (third conjunct). Under a constant deficit `dEB0 < 0` the estimate tends to `-∞` as
`t → ∞` (fourth conjunct). This extrapolation is not a prediction of actual body weight.

Source: K. D. Hall and C. C. Chow, "Why is the 3500 kcal per pound weight loss rule
wrong?", *International Journal of Obesity* 37(12) (2013),
https://doi.org/10.1038/ijo.2013.112.

Source: K. D. Hall, "What is the required energy deficit per unit weight loss?",
*International Journal of Obesity* 32(3) (2008), https://doi.org/10.1038/sj.ijo.0803720. -/
public theorem staticWeight_rule_properties {W0 dEB0 : ℝ} :
    (∀ dEB : ℝ → ℝ, ∀ t : ℝ, IntervalIntegrable dEB volume 0 t →
      weightRule W0 dEB t = W0 + (∫ s in (0 : ℝ)..t, dEB s) / 3500) ∧
    (∀ t : ℝ, weightRule W0 (fun _ => dEB0) t = staticWeight W0 dEB0 t) ∧
    (∀ t : ℝ, staticWeight W0 dEB0 (t + 1) - staticWeight W0 dEB0 t = dEB0 / 3500) ∧
    (dEB0 < 0 → Filter.Tendsto (staticWeight W0 dEB0) Filter.atTop Filter.atBot) := by
  refine ⟨fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro t
    simp only [weightRule, staticWeight, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_comm t dEB0]
  · intro t
    unfold staticWeight
    ring
  · intro hb
    have ht : Tendsto (fun t : ℝ ↦ t) atTop atTop := tendsto_id
    have hline := (ht.const_mul_atTop_of_neg hb).atBot_div_const (show (0 : ℝ) < 3500 by norm_num)
    exact tendsto_atBot_add_const_left _ W0 hline

/-- **The 3,500 kcal per pound estimate.** Starting from `initialLb` pounds, the estimate after
`days` days is `weightLb` pounds when the net rate is integrable and its integral from day zero,
divided by 3,500 kcal/lb, equals the change from `initialLb`. The nonnegative rates `intake` and
`expenditure` are in kcal/day; a deficit has negative sign. The output is not clipped at zero. -/
@[expose] public def IsWeightEstimate (initialLb : ℝ≥0) (intake expenditure : ℝ → ℝ≥0)
    (days : ℝ≥0) (weightLb : ℝ) : Prop :=
  IntervalIntegrable (fun s ↦ (intake s : ℝ) - expenditure s) volume 0 days ∧
    weightLb = weightRule initialLb (fun s ↦ (intake s : ℝ) - expenditure s) days

/-- **Constant net energy balance.** If intake minus expenditure is `b` kcal/day from day zero
through `days`, the model gives exactly `initialLb + b * days / 3500` pounds. The two rates may
vary individually. -/
public theorem isWeightEstimate_iff_of_const_balance {initialLb days : ℝ≥0}
    {intake expenditure : ℝ → ℝ≥0} {b weightLb : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) days, (intake s : ℝ) - expenditure s = b) :
    IsWeightEstimate initialLb intake expenditure days weightLb ↔
      weightLb = initialLb + b * days / 3500 := by
  have hclosed : EqOn (fun s ↦ (intake s : ℝ) - expenditure s) (fun _ ↦ b) (uIcc 0 days) := by
    intro s hs
    exact h s (uIcc_of_le days.coe_nonneg ▸ hs)
  have hi : IntervalIntegrable (fun s ↦ (intake s : ℝ) - expenditure s) volume 0 days :=
    (intervalIntegrable_congr (hclosed.mono uIoc_subset_uIcc)).2 intervalIntegrable_const
  have hc := (staticWeight_rule_properties (W0 := (initialLb : ℝ)) (dEB0 := b)).2.1 days
  unfold weightRule at hc
  simp only [IsWeightEstimate, hi, true_and, weightRule, intervalIntegral.integral_congr hclosed,
    hc, staticWeight]

/-- **No plateau under a fixed deficit.** If the net rate equals a constant `b < 0` on all
nonnegative days, every trajectory given by the estimate tends to negative infinity as elapsed
time tends to infinity. This is the static model's extrapolation. -/
public theorem tendsto_atBot_of_negative_balance {initialLb : ℝ≥0}
    {intake expenditure : ℝ → ℝ≥0} {b : ℝ} {weightLb : ℝ≥0 → ℝ}
    (hb : b < 0) (h : ∀ s : ℝ, 0 ≤ s → (intake s : ℝ) - expenditure s = b)
    (hw : ∀ t, IsWeightEstimate initialLb intake expenditure t (weightLb t)) :
    Tendsto weightLb atTop atBot := by
  have ht : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have hline := (staticWeight_rule_properties (W0 := (initialLb : ℝ)) (dEB0 := b)).2.2.2 hb
  apply (hline.comp ht).congr
  intro t
  exact ((isWeightEstimate_iff_of_const_balance (fun s hs ↦ h s hs.1)).1 (hw t)).symm

end Domains.Biology.Biochemistry.StaticEnergyBalance

namespace WantedExt.Biology.Static3500KcalPerPoundRuleWanted

@[deprecated (since := "2026-12-10")]
public noncomputable alias weightRule :=
  Domains.Biology.Biochemistry.StaticEnergyBalance.weightRule

@[deprecated (since := "2026-12-10")]
public noncomputable alias staticWeight :=
  Domains.Biology.Biochemistry.StaticEnergyBalance.staticWeight

@[deprecated (since := "2026-12-10")]
public alias staticWeight_rule_properties :=
  Domains.Biology.Biochemistry.StaticEnergyBalance.staticWeight_rule_properties

end WantedExt.Biology.Static3500KcalPerPoundRuleWanted
