/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThree
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! # The reserve `v₂` earns exactly `1` in Jin et al.'s three-buyer instance

In the three-buyer instance of Jin, Lu, Tang and Xiao the deterministic value `v₂` is defined so
that the anonymous reserve `v₂` earns exactly `1`. This file proves that this is what the
defining equation does: with `v₂ = jinThreeV₂`, a root of `jinThreeRootFun`,
`∫ reserveReceipt v₂ = 1` under the actual product law (`jinThree_reserveRevenue_v₂`).

The proof uses the layer-cake identity for reserve revenue (`anonymousReserveRevenue_eq`).
The item sells at `v₂` with probability one because the fixed buyer meets the reserve at equality.
For `v₂ < t < v₁`, the second-highest bid exceeds `t` exactly when the first two bids do, with
probability `r₁ / ((t + 1) (t + r₁))`. For `t ≥ v₁` this strict tail has probability zero.
The integral of that rational function is the logarithm in the defining equation.

This is the revenue at the candidate reserve `v₂`; that no other reserve earns more (Jin et al.,
Lemma 9) is not proved here.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM Journal on Computing*, doi:10.1137/19M126178X; arXiv:1804.00480v2 (2020), §5, proof of
Theorem 3 (the three-buyer instance), and §4, Lemma 7 (the reserve-revenue identity, credited
there to Cesa-Bianchi, Gentile and Mansour, 2015).
-/

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- For the second buyer of the three-buyer instance, the top value is `v₁ = 15699/10000` and
the top-atom mass is `q₁ = 1/v₁²`. Its finite scale is `r₁ = v₁/(v₁² - 1)`, not `q₁`. -/
theorem jinThreeθ₁_r : jinThreeθ₁.r = 15699 / 10000 / ((15699 / 10000) ^ 2 - 1) := by
  norm_num [jinThreeθ₁]

/-- Under the product of `jinThreeLaws`, for every `v₂ < t < v₁` the probability that the
second-highest bid strictly exceeds `t` is `r₁/((t+1)(t+r₁))`. Here `v₂ = jinThreeV₂`,
`v₁ = 15699/10000`, and `r₁` is the second buyer's triangular scale. -/
theorem jinThree_secondTail_eq {t : ℝ} (h2 : jinThreeV₂ < t) (h1 : t < 15699 / 10000) :
    Measure.pi jinThreeLaws {b | t < secondHighestBid b} =
      ENNReal.ofReal (jinThreeθ₁.r / ((t + 1) * (t + jinThreeθ₁.r))) := by
  classical
  have ht : 0 < t := lt_of_le_of_lt (by linarith [jinThreeV₂_mem.1]) h2
  have hr : 0 < jinThreeθ₁.r := jinThreeθ₁.r_pos
  rw [pi_lt_secondHighestBid_eq jinThreeLaws ht.le]
  have g0 : (jinThreeLaws 0 (Iic t)).toReal = t / (t + 1) := by
    change triangularInfLaw.real (Iic t) = _
    exact triangularInfLaw_real_Iic ht.le
  have g1 : (jinThreeLaws 1 (Iic t)).toReal = t / (t + jinThreeθ₁.r) := by
    change (triLaw jinThreeθ₁).real (Iic t) = _
    rw [triLaw_real_Iic_eq _ ht.le, ite_eq_right (by simp only [jinThreeθ₁]; linarith)]
  have g2 : (jinThreeLaws 2 (Iic t)).toReal = 1 := by
    change (Measure.dirac jinThreeV₂).real (Iic t) = _
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, h2.le]
  have e0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have e2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  rw [Fin.prod_univ_three, Fin.sum_univ_three, e0, e1, e2]
  simp only [Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
    Finset.prod_singleton, g0, g1, g2]
  congr 1
  field_simp
  ring

/-- For every `t ≥ 15699/10000`, including the finite top itself, the probability that the
second-highest bid strictly exceeds `t` under the product of `jinThreeLaws` is zero. -/
theorem jinThree_secondTail_eq_zero {t : ℝ} (h1 : 15699 / 10000 ≤ t) :
    Measure.pi jinThreeLaws {b | t < secondHighestBid b} = 0 := by
  refine measure_mono_null (fun b hb => ?_) (ae_iff.mp jinThree_price_le)
  simp only [mem_ofPred_eq, not_le]
  exact lt_of_le_of_lt h1 hb

/-- Under the product of `jinThreeLaws`, the highest bid is at least `jinThreeV₂` with
probability one: the fixed-value buyer meets that reserve exactly, and a tie sells. -/
theorem jinThree_sale_v₂ : Measure.pi jinThreeLaws {b | jinThreeV₂ ≤ highestBid b} = 1 := by
  have hv : 0 < jinThreeV₂ := lt_trans (by norm_num) jinThreeV₂_mem.1
  rw [pi_le_highestBid jinThreeLaws hv, Fin.prod_univ_three]
  have : jinThreeLaws 2 (Iio jinThreeV₂) = 0 := by
    change Measure.dirac jinThreeV₂ (Iio jinThreeV₂) = 0
    simp [Measure.dirac_apply' _ measurableSet_Iio]
  rw [this, mul_zero, tsub_zero]

/-- Let `a = jinThreeV₂`, `b = 15699/10000`, `r₁ = jinThreeθ₁.r` and
`L(t) = log(t+1) - log(t+r₁)`. The integral of `r₁/((t+1)(t+r₁))` from `a` to `b` equals
`r₁/(r₁-1) * (L(b)-L(a))`. -/
theorem jinThree_tail_integral :
    ∫ t in jinThreeV₂..15699 / 10000, jinThreeθ₁.r / ((t + 1) * (t + jinThreeθ₁.r)) =
      jinThreeθ₁.r / (jinThreeθ₁.r - 1) *
        ((Real.log (15699 / 10000 + 1) - Real.log (15699 / 10000 + jinThreeθ₁.r)) -
          (Real.log (jinThreeV₂ + 1) - Real.log (jinThreeV₂ + jinThreeθ₁.r))) := by
  have hr : 0 < jinThreeθ₁.r := jinThreeθ₁.r_pos
  have hr1 : jinThreeθ₁.r - 1 ≠ 0 := by rw [jinThreeθ₁_r]; norm_num
  have hv : 0 < jinThreeV₂ := lt_trans (by norm_num) jinThreeV₂_mem.1
  have hle : jinThreeV₂ ≤ 15699 / 10000 := by linarith [jinThreeV₂_mem.2]
  have hpos : ∀ x ∈ uIcc jinThreeV₂ (15699 / 10000), 0 < x := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    exact lt_of_lt_of_le hv hx.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => jinThreeθ₁.r / (jinThreeθ₁.r - 1) *
      (Real.log (t + 1) - Real.log (t + jinThreeθ₁.r)))]
  · ring
  · intro x hx
    have hx0 := hpos x hx
    have h1 : x + 1 ≠ 0 := by linarith
    have h2 : x + jinThreeθ₁.r ≠ 0 := by linarith
    have h1' := ((hasDerivAt_id x).add_const 1).log h1
    have h2' := ((hasDerivAt_id x).add_const jinThreeθ₁.r).log h2
    simp only [id_eq] at h1' h2'
    have hd : HasDerivAt (fun t => jinThreeθ₁.r / (jinThreeθ₁.r - 1) *
        (Real.log (t + 1) - Real.log (t + jinThreeθ₁.r)))
        (jinThreeθ₁.r / (jinThreeθ₁.r - 1) * (1 / (x + 1) - 1 / (x + jinThreeθ₁.r))) x :=
      (h1'.sub h2').const_mul _
    convert hd using 1
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_
    have := hpos x hx
    positivity

/-- **The reserve at the fixed buyer's value earns one.** For the independent three-buyer
product `Measure.pi jinThreeLaws`, the integral of `reserveReceipt jinThreeV₂` is `1`.
Here `jinThreeV₂` is a chosen root of the reserve equation. This is the receipt at that reserve,
not a supremum over reserves.

Source: Jin, Lu, Tang and Xiao, arXiv:1804.00480v2, §5, proof of Theorem 3 (the three-buyer
instance). Their §4, Lemma 7, credits the reserve-revenue identity to Cesa-Bianchi, Gentile and
Mansour (2015). -/
theorem jinThree_reserveRevenue_v₂ :
    ∫ b, reserveReceipt jinThreeV₂ b ∂Measure.pi jinThreeLaws = 1 := by
  have hv : 0 < jinThreeV₂ := lt_trans (by norm_num) jinThreeV₂_mem.1
  have hlt : jinThreeV₂ < 15699 / 10000 := by linarith [jinThreeV₂_mem.2]
  have hr : 0 < jinThreeθ₁.r := jinThreeθ₁.r_pos
  set f : ℝ → ℝ := fun t => jinThreeθ₁.r / ((t + 1) * (t + jinThreeθ₁.r)) with hf
  have hfcont : ContinuousOn f (Icc jinThreeV₂ (15699 / 10000)) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => by
      have := lt_of_lt_of_le hv hx.1; positivity
  have hfint : IntegrableOn f (Ioo jinThreeV₂ (15699 / 10000)) :=
    (hfcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hsplit : Ioi jinThreeV₂ = Ioo jinThreeV₂ (15699 / 10000) ∪ Ici (15699 / 10000) := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    constructor
    · intro h; by_cases h' : t < 15699 / 10000
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (not_lt.mp h')
    · rintro (h | h)
      · exact h.1
      · exact lt_of_lt_of_le hlt h
  have hlint : ∫⁻ t in Ioi jinThreeV₂, Measure.pi jinThreeLaws {b | t < secondHighestBid b} =
      ENNReal.ofReal (∫ t in jinThreeV₂..15699 / 10000, f t) := by
    rw [hsplit, lintegral_union measurableSet_Ici
      (Set.disjoint_left.mpr fun t (ht : t ∈ Ioo _ _) (ht' : t ∈ Ici _) =>
        absurd (mem_Ici.mp ht') (not_le.mpr ht.2)),
      setLIntegral_congr_fun measurableSet_Ici (fun t ht => jinThree_secondTail_eq_zero ht),
      lintegral_zero, add_zero,
      setLIntegral_congr_fun measurableSet_Ioo (fun t ht => jinThree_secondTail_eq ht.1 ht.2),
      ← ofReal_integral_eq_lintegral_ofReal hfint
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => by
          have : 0 < t := lt_trans hv ht.1
          simp only [hf, Pi.zero_apply]; positivity)),
      intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
  have hAR := anonymousReserveRevenue_eq jinThreeLaws hv.le
  rw [jinThree_sale_v₂, mul_one, hlint, ← ENNReal.ofReal_add hv.le
    (intervalIntegral.integral_nonneg hlt.le fun t ht => by
      have := lt_of_lt_of_le hv ht.1; positivity)] at hAR
  have hroot : jinThreeV₂ + ∫ t in jinThreeV₂..15699 / 10000, f t = 1 := by
    rw [hf, jinThree_tail_integral]
    have h := jinThreeRootFun_jinThreeV₂
    unfold jinThreeRootFun at h
    have hc : jinThreeθ₁.r / (jinThreeθ₁.r - 1) =
        jinThreeV₁ / (1 + jinThreeV₁ - jinThreeV₁ ^ 2) := by
      rw [jinThreeθ₁_r, jinThreeV₁]; norm_num
    have hlog : (Real.log (15699 / 10000 + 1) - Real.log (15699 / 10000 + jinThreeθ₁.r)) -
        (Real.log (jinThreeV₂ + 1) - Real.log (jinThreeV₂ + jinThreeθ₁.r)) =
          Real.log (jinThreeRootArg jinThreeV₂) := by
      have a1 : (0 : ℝ) < 15699 / 10000 + 1 := by norm_num
      have a2 : 0 < 15699 / 10000 + jinThreeθ₁.r := by linarith
      have a3 : 0 < jinThreeV₂ + 1 := by linarith
      have a4 : 0 < jinThreeV₂ + jinThreeθ₁.r := by linarith
      rw [← Real.log_div a1.ne' a2.ne', ← Real.log_div a3.ne' a4.ne',
        ← Real.log_div (div_pos a1 a2).ne' (div_pos a3 a4).ne']
      congr 1
      rw [jinThreeRootArg, jinThreeV₁, jinThreeθ₁_r]
      field_simp
      ring
    rw [hc, hlog]
    exact h
  rw [hroot, anonymousReserveRevenue_eq_ofReal_integral jinThreeLaws jinThree_price_le hv.le]
    at hAR
  have hint : 0 ≤ ∫ b, reserveReceipt jinThreeV₂ b ∂Measure.pi jinThreeLaws :=
    integral_nonneg fun b => reserveReceipt_nonneg hv.le b
  have := (ENNReal.ofReal_eq_ofReal_iff hint zero_le_one).mp hAR
  exact this

/-- **Two distinct reserves with equal expected receipts.** In the independent three-buyer
market `jinThreeLaws`, the reserve `15699/10000` and the reserve `jinThreeV₂` each earn exactly
`1` in expectation. The equality does not assert that no other reserve earns more. -/
theorem jinThree_reserveRevenue_candidates :
    ∫ b, reserveReceipt (15699 / 10000) b ∂Measure.pi jinThreeLaws = 1 ∧
      ∫ b, reserveReceipt jinThreeV₂ b ∂Measure.pi jinThreeLaws = 1 :=
  ⟨jinThree_reserveRevenue_v₁, jinThree_reserveRevenue_v₂⟩

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
