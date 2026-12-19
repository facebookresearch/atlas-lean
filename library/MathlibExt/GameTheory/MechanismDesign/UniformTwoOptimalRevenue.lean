/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VirtualWelfare
public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An upper bound on optimal revenue for two independent uniform buyers

Two buyers have independent values drawn from `U[0,1]`; the profile law is the product of two
restrictions of Lebesgue measure to `[0,1]`. A randomized single-item mechanism is an allocation
rule `p`, giving each buyer a probability of receiving the item, with `p ≥ 0` and
`p 0 + p 1 ≤ 1` at every profile, and a payment rule `x`. If the mechanism is Bayesian
incentive compatible and interim individually rational on `[0,1]`, with measurable allocations
and integrable payments, its expected revenue is at most `5 / 12`.

The proof applies Myerson's identity `integral_sum_payment_eq` with the constant density `1` on
`[0,1]`, whose virtual value is `2 v - 1`. Interim individual rationality of the lowest type drops
the subtracted rents, so revenue is at most expected virtual surplus. Feasibility bounds the
virtual surplus at each profile by the positive part of the larger virtual value,
`max 0 (2 max(v₀, v₁) - 1)`. The layer-cake formula and `P(max(v₀, v₁) ≤ c) = c²` give the
expectation of that bound: `∫₀¹ (1 - ((1 + s) / 2)²) ds = 5 / 12`.

This file proves only the upper bound. Attaining it, by the second-price auction with reserve
`1 / 2`, is a separate revenue computation.

## References

* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58--73: (4.12) and
  Section 5.
* T. Roughgarden, CS364A lecture notes, Fall 2013, Lecture 5: virtual welfare and the uniform
  virtual value `2 v - 1`.
-/

@[expose] public section

open MeasureTheory Set

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

open SingleParameter

/-- The product of two `U[0,1]` laws. -/
local notation "μ₂" => Measure.pi fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)

private theorem isProbabilityMeasure_unitInterval :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

/-- **Uniform value law.** The value law with density `1` on `[0, 1]` is Lebesgue measure
restricted to `[0, 1]`. -/
theorem valueLaw_unitUniform {ι : Type*} :
    valueLaw (fun (_ : ι) (_ : ℝ) => (1 : ℝ)) (fun _ => 0) (fun _ => 1) =
      fun _ => volume.restrict (Icc (0 : ℝ) 1) := by
  funext i
  change (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun _ => ENNReal.ofReal 1) = _
  rw [ENNReal.ofReal_one]
  exact withDensity_one

/-- **Uniform virtual value.** For the density `1` on `[0, 1]`, the virtual value is
`φ(t) = 2 t - 1`. -/
theorem virtualValue_unitUniform {h : ∫ t in (0 : ℝ)..1, (fun _ : ℝ => (1 : ℝ)) t = 1} (t : ℝ) :
    virtualValue (fun _ => 1) 0 1 h t = 2 * t - 1 := by
  simp [virtualValue]
  ring

/-- **Pointwise virtual-surplus bound.** If allocation probabilities `q` are nonnegative and sum
to at most `1`, the surplus `∑ w i * q i` is at most the positive part of the larger weight. -/
theorem sum_mul_le_max_zero_max (w q : Fin 2 → ℝ) (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i ≤ 1) :
    ∑ i, w i * q i ≤ max 0 (max (w 0) (w 1)) := by
  rw [Fin.sum_univ_two] at hsum ⊢
  have hm0 : 0 ≤ max 0 (max (w 0) (w 1)) := le_max_left _ _
  have h0 : w 0 ≤ max 0 (max (w 0) (w 1)) := (le_max_left _ _).trans (le_max_right _ _)
  have h1 : w 1 ≤ max 0 (max (w 0) (w 1)) := (le_max_right _ _).trans (le_max_right _ _)
  nlinarith [mul_le_mul_of_nonneg_right h0 (hq 0), mul_le_mul_of_nonneg_right h1 (hq 1),
    mul_le_mul_of_nonneg_left hsum hm0]

private theorem ae_mem_unitInterval (i : Fin 2) : ∀ᵐ t ∂μ₂, t i ∈ Icc (0 : ℝ) 1 :=
  Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Icc)

private theorem integrable_max_zero_max :
    Integrable (fun t : Fin 2 → ℝ => max 0 (max (2 * t 0 - 1) (2 * t 1 - 1))) μ₂ := by
  have := isProbabilityMeasure_unitInterval
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
  filter_upwards [ae_mem_unitInterval 0, ae_mem_unitInterval 1] with t h0 h1
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (max_le (by linarith [h0.2]) (by linarith [h1.2]))

private theorem unitInterval_Iic (c : ℝ) :
    (volume.restrict (Icc (0 : ℝ) 1)) (Iic c) = ENNReal.ofReal (min c 1) := by
  rw [Measure.restrict_apply measurableSet_Iic]
  have : Iic c ∩ Icc (0 : ℝ) 1 = Icc 0 (min c 1) := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto
  rw [this, Real.volume_Icc, sub_zero]

/-- The distribution function of the larger of two independent `U[0,1]` values:
`P(max(v₀, v₁) ≤ c) = min(c, 1)²` for `c ≥ 0`. -/
private theorem real_pi_Iic {c : ℝ} (hc : 0 ≤ c) :
    (μ₂).real (univ.pi fun _ => Iic c) = (min c 1) ^ 2 := by
  rw [measureReal_def, Measure.pi_pi, Fin.prod_univ_two, unitInterval_Iic, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (le_min hc zero_le_one)]
  ring

private theorem setOf_lt_max_zero_max {s : ℝ} (hs : 0 < s) :
    {t : Fin 2 → ℝ | s < max 0 (max (2 * t 0 - 1) (2 * t 1 - 1))} =
      (univ.pi fun _ => Iic ((1 + s) / 2))ᶜ := by
  ext t
  simp only [mem_ofPred_eq, mem_compl_iff, mem_univ_pi, mem_Iic, Fin.forall_fin_two, lt_max_iff,
    not_and_or, not_le]
  constructor
  · rintro (h | h | h)
    · exact absurd h (not_lt.2 hs.le)
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · right; left; linarith
    · right; right; linarith

/-- **Expected positive maximal virtual value.** For two independent `U[0,1]` values, the
expectation of `max 0 (max (2 v₀ - 1) (2 v₁ - 1))` is `5 / 12`. -/
theorem uniformTwo_integral_max_zero_max :
    ∫ t, max 0 (max (2 * t 0 - 1) (2 * t 1 - 1)) ∂μ₂ = 5 / 12 := by
  have := isProbabilityMeasure_unitInterval
  rw [integrable_max_zero_max.integral_eq_integral_meas_lt
    (ae_of_all _ fun t => le_max_left _ _)]
  have hF : EqOn (fun s => (μ₂).real {t | s < max 0 (max (2 * t 0 - 1) (2 * t 1 - 1))})
      (fun s => 1 - (min ((1 + s) / 2) 1) ^ 2) (Ioi 0) := by
    intro s hs
    simp only
    rw [setOf_lt_max_zero_max hs, measureReal_compl (MeasurableSet.univ_pi fun _ =>
      measurableSet_Iic), probReal_univ, real_pi_Iic (by linarith [hs.out])]
  have hsub : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := Ioc_subset_Ioi_self
  rw [setIntegral_congr_fun measurableSet_Ioi hF,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub ?_]
  · have hG : EqOn (fun s => 1 - (min ((1 + s) / 2) 1) ^ 2) (fun s => 1 - ((1 + s) / 2) ^ 2)
        (Ioc (0 : ℝ) 1) := by
      intro s hs
      simp only
      rw [min_eq_left (by linarith [hs.2])]
    rw [setIntegral_congr_fun measurableSet_Ioc hG, ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => s - (1 + s) ^ 3 / 12) (1 - ((1 + y) / 2) ^ 2) y := by
      intro y _
      have h := (hasDerivAt_id y).sub
        (HasDerivAt.div_const (((hasDerivAt_id y).const_add 1).pow 3) 12)
      convert h using 1
      · funext s
        simp only [Pi.sub_apply, Pi.pow_apply, id]
      · simp only [id]
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (by apply Continuous.intervalIntegrable; fun_prop)]
    norm_num
  · rintro s ⟨hs0, hs1⟩
    have hs : 1 < s := by
      simp only [mem_Ioc, not_and, not_le] at hs1
      exact hs1 hs0
    rw [min_eq_right (by linarith)]
    norm_num

/-- **Optimal revenue upper bound for two uniform buyers.** Let two buyers have independent
`U[0,1]` values and let `(p, x)` be a randomized single-item mechanism: at every profile the
allocation probabilities are nonnegative and sum to at most `1`, each allocation coordinate is
measurable, and each payment coordinate is integrable, jointly and at every fixed report
`s ∈ [0, 1]` of that buyer. If the interim mechanism of each buyer is incentive compatible and
individually rational on `[0, 1]`, the expected sum of payments is at most `5 / 12`. -/
theorem uniformTwo_revenue_le {p x : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hpm : ∀ i, Measurable fun t => p t i) (hp0 : ∀ t i, 0 ≤ p t i)
    (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) μ₂)
    (hxs : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, Integrable (fun t => x (Function.update t i s) i) μ₂)
    (hIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc μ₂ p i) (interimPayment μ₂ x i) 0 1)
    (hIR : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      0 ≤ truthfulUtility (interimAlloc μ₂ p i) (interimPayment μ₂ x i) s) :
    ∫ t, ∑ i, x t i ∂μ₂ ≤ 5 / 12 := by
  have := isProbabilityMeasure_unitInterval
  have hlaw := valueLaw_unitUniform (ι := Fin 2)
  have hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1 := fun t i =>
    ⟨hp0 t i, (Finset.single_le_sum (fun j _ => hp0 t j) (Finset.mem_univ i)).trans (hfeas t)⟩
  have key := integral_sum_payment_eq (fun (_ : Fin 2) (_ : ℝ) => (1 : ℝ)) (fun _ => 0)
    (fun _ => 1) (fun _ => zero_lt_one) (fun _ => continuousOn_const) (fun _ _ _ => zero_lt_one)
    (fun _ => by simp) hpm hp (by rw [hlaw]; exact hx) (by rw [hlaw]; exact hxs)
    (by rw [hlaw]; exact hIC)
  rw [hlaw] at key
  simp only [virtualValue_unitUniform] at key
  rw [key]
  have hU : 0 ≤ ∑ i, truthfulUtility (interimAlloc μ₂ p i) (interimPayment μ₂ x i) 0 :=
    Finset.sum_nonneg fun i _ => hIR i 0 ⟨le_rfl, zero_le_one⟩
  have hint : Integrable (fun t => ∑ i, (2 * t i - 1) * p t i) μ₂ := by
    refine integrable_finsetSum _ fun i _ => ?_
    refine Integrable.of_bound
      (((measurable_const.mul (measurable_pi_apply i)).sub measurable_const).mul
        (hpm i)).aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_unitInterval i] with t ht
    have hpi := hp t i
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [ht.1, ht.2, hpi.1, hpi.2]
  have hVS : ∫ t, ∑ i, (2 * t i - 1) * p t i ∂μ₂ ≤ 5 / 12 := by
    rw [← uniformTwo_integral_max_zero_max]
    exact integral_mono hint integrable_max_zero_max fun t =>
      sum_mul_le_max_zero_max (fun i => 2 * t i - 1) (p t) (hp0 t) (hfeas t)
  linarith

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
