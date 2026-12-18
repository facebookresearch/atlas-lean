/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiLawRatio
import Mathlib.Tactic.NormNum

/-! Clients for `AP`, the support-only bound and the exact ratio, on actual triangular laws. -/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
  (TriParam triLaw acceptProb_triLaw revenueCurve IsRegular isRegular_triLaw triLaw_Iio_zero
    anonymousReceipt)
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

-- The exact ratio.
example : IsLUB exAnteToAnonymousRatios alaeiRho := isLUB_exAnteRevenue_div_anonymousPricingRevenue

example : ¬ ∀ x ∈ exAnteToAnonymousRatios, x ≤ 2 := by
  intro h
  have := isLUB_exAnteRevenue_div_anonymousPricingRevenue.2 h
  linarith [lowerBound_four_of_isTriangularAPBound isTriangularAPBound_alaeiRho]

/-- `TRI(1, r = 1)`: value `1` with an atom `1/2`, otherwise `p/(p+1)` below `1`. -/
private def θ₁ : TriParam := ⟨1, 1, one_pos, one_pos⟩

private noncomputable def ν₁ : Fin 1 → Measure ℝ := fun _ => triLaw θ₁

private instance (i : Fin 1) : IsProbabilityMeasure (ν₁ i) := by unfold ν₁; infer_instance

private theorem receipt_ν₁ (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi ν₁ = if 1 < p then 0 else p / (max p 0 + 1) := by
  rw [expectedAnonymousRevenue_eq_priceRev]
  simp only [priceRev, Finset.univ_unique, Finset.prod_singleton, ν₁, acceptProb_triLaw, θ₁]
  split_ifs <;> ring

-- An unbounded real range has no real least upper bound. The definition uses Lean's zero
-- convention in that case, not a spurious upper bound for all prices.
example (μ : Fin 1 → Measure ℝ)
    (hu : ¬ BddAbove (range fun p : ℝ => ∫ v, anonymousReceipt p v ∂Measure.pi μ)) :
    anonymousPricingRevenue μ = 0 := Real.sSup_of_not_bddAbove hu

-- The real benchmark includes negative offers. The buyer accepts, so the signed receipt is -3.
example : (∫ v, anonymousReceipt (-3) v ∂Measure.pi ν₁) = -3 := by
  rw [receipt_ν₁]
  norm_num

-- Its anonymous-pricing benchmark is exactly `1/2`, attained at the top atom `p = 1`.
example : anonymousPricingRevenue ν₁ = 1 / 2 := by
  refine le_antisymm (csSup_le (range_nonempty _) ?_) ?_
  · rintro _ ⟨p, rfl⟩
    change ∫ v, anonymousReceipt p v ∂Measure.pi ν₁ ≤ 1 / 2
    rw [receipt_ν₁]
    split_ifs with h
    · norm_num
    · push Not at h
      rcases le_or_gt p 0 with hp | hp
      · rw [max_eq_right hp, zero_add, div_one]; linarith
      · rw [max_eq_left hp.le, div_le_iff₀ (by linarith)]; linarith
  · have := expectedAnonymousRevenue_le_anonymousPricingRevenue ν₁ (fun _ => triLaw_Iio_zero _)
      (fun _ => isRegular_triLaw _) 1
    rw [receipt_ν₁] at this
    norm_num at this
    linarith

-- Its ratio `EAR / AP` is a member of the ratio set, hence at most `ρ`.
example : exAnteRevenue (fun i => revenueCurve (ν₁ i)) / anonymousPricingRevenue ν₁ ≤ alaeiRho := by
  refine isLUB_exAnteRevenue_div_anonymousPricingRevenue.1
    ⟨1, fun _ => ⟨triLaw θ₁, inferInstance⟩, fun _ => triLaw_Iio_zero _,
      fun _ => isRegular_triLaw _, ?_, rfl⟩
  have := expectedAnonymousRevenue_le_anonymousPricingRevenue ν₁ (fun _ => triLaw_Iio_zero _)
    (fun _ => isRegular_triLaw _) 1
  rw [receipt_ν₁] at this
  norm_num at this
  exact lt_of_lt_of_le (by norm_num) this

/-! ### The support-only bound on a posted price -/

/-- Post price `1` to the single bidder, buying at equality. -/
private noncomputable def pp : (Fin 1 → ℝ) → Fin 1 → ℝ := fun t _ => if 1 ≤ t 0 then 1 else 0

private theorem interim_pp (s : ℝ) :
    interimAlloc (Measure.pi ν₁) pp 0 s = if 1 ≤ s then 1 else 0 := by
  simp [interimAlloc, pp]

private theorem interimPay_pp (s : ℝ) :
    interimPayment (Measure.pi ν₁) pp 0 s = if 1 ≤ s then 1 else 0 := by
  simp [interimPayment, pp]

-- The posted price is incentive compatible and individually rational on the support `[0, 1]`
-- of `ν₁`, which carries the law; the support-only theorem bounds its revenue by `ρ · AP`.
example : ∫ t, ∑ i, pp t i ∂(Measure.pi ν₁) ≤ alaeiRho * anonymousPricingRevenue ν₁ := by
  have hmeas : ∀ i : Fin 1, Measurable fun t : Fin 1 → ℝ => pp t i := fun _ =>
    Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply 0))
      measurable_const measurable_const
  refine integral_sum_payment_le_alaeiRho_mul_anonymousPricingRevenue_support ν₁
    (fun _ => triLaw_Iio_zero _) (fun _ => isRegular_triLaw _) (S := fun _ => Icc 0 1)
    (fun _ => ?_) hmeas (fun t i => by unfold pp; split_ifs <;> norm_num)
    (fun t => by simp only [Finset.univ_unique, Finset.sum_singleton, pp]; split_ifs <;> norm_num)
    (fun i => Integrable.of_bound (C := 1) (hmeas i).aestronglyMeasurable
      (ae_of_all _ fun t => by unfold pp; split_ifs <;> norm_num)) (fun i s _ t _ => ?_)
    (fun i t _ => ?_)
  · -- the law lives on `[0, 1]`
    have h1 : triLaw θ₁ (Ioi 1) = 0 := by
      have := MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.triLaw_Iic θ₁ 1
      simp only [MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.triCDFFun, θ₁, le_refl,
        ↓reduceIte, ENNReal.ofReal_one] at this
      rw [← compl_Iic, prob_compl_eq_zero_iff measurableSet_Iic]
      exact this
    have hc : (Icc (0 : ℝ) 1)ᶜ = Iio 0 ∪ Ioi 1 := by
      ext x
      simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and, not_le]
      constructor
      · intro h; by_cases hx : 0 ≤ x
        · exact Or.inr (h hx)
        · exact Or.inl (not_le.1 hx)
      · rintro (h | h) h0
        · linarith
        · exact h
    rw [ν₁, hc]
    exact measure_union_null (triLaw_Iio_zero _) h1
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp only [truthfulUtility, interim_pp, interimPay_pp]
    split_ifs <;> nlinarith
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp only [truthfulUtility, interim_pp, interimPay_pp]
    split_ifs <;> nlinarith
