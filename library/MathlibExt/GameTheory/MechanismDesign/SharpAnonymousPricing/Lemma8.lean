/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.APShape
public import MathlibExt.GameTheory.MechanismDesign.ShiftStep
public import MathlibExt.GameTheory.MechanismDesign.ShiftVirtualObjective
public import MathlibExt.GameTheory.MechanismDesign.ShiftAnonymousFeasibility

@[expose] public section

/-! # JQ Lemma 8 for given cut points (Appendix C.3, Analyses II and III)

Instance: the equal-revenue buyer with mass `r₀` and buyers `i : Fin n` whose curves `rᵢ` have
the Lemma 2 shape (monopoly quantile `aᵢ ∈ (0,1)`, monopoly price `vᵢ = rᵢ(aᵢ)/aᵢ > 1`). Given cut
points `zᵢ ∈ [0, aᵢ]` with `r₀ + Σᵢ rᵢ(zᵢ) = 1`, the shifted instance has the equal-revenue buyer
with mass `1` and curves `shift rᵢ aᵢ zᵢ`.

* `lemma8_objective` (Analysis II): the virtual objective
  `Ψ = r₀ + Σᵢ rᵢ(0) + ∫_{(0,∞)} (1 - ∏ᵢ (1 - Pr[Φᵢ ≥ x])) dx` does not decrease.
* `lemma8_chain` (Analysis III, Case II, with Lemma 29): on any set `T ⊆ (1, ∞)` of prices at
  which every cut point still sells and which contains the monopoly price of every buyer cut
  strictly inside, if `r₀ ≥ 1/2` and the original instance earns at most `1` on `T`, the shifted
  instance earns no more than the original at every price in `T`.
* `lemma8_feasible_above` (Analysis III, Case I): for positive prices above the common slope
  bound of the shifted curves, `lemma8_feasible_above` bounds the shifted instance's
  anonymous-pricing revenue by one.

The Lemma 2 shape `Lemma2Shape`, the tail `vTail` with its integrals, and the product bounds
`prod_sub_prod_le_sum` and `integrableOn_one_sub_prod` are stated in
`MathlibExt.GameTheory.MechanismDesign.ShiftVirtualObjective`, which this file imports.

The choice of `θ` and of the cut points (Algorithm 4, lines 1–10) is not done here. -/

open MeasureTheory Set Filter
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

/-- `virtualObjective r₀ r` is `r₀ + ∑ i, r i 0 + ∫ x in Ioi 0, (1 - ∏ i, (1 - vTail (r i) x))`. -/
noncomputable def virtualObjective {n : ℕ} (r₀ : ℝ) (r : Fin n → ℝ → ℝ) : ℝ :=
  r₀ + ∑ i, r i 0 + ∫ x in Ioi 0, (1 - ∏ i, (1 - vTail (r i) x))

namespace Lemma2Shape

variable {r : ℝ → ℝ} {a z : ℝ} (h : Lemma2Shape r a)
include h

/-- Given `Lemma2Shape r a` and `a < r a`, `sellQuantile r (r a / a) = a`. -/
lemma sellQuantile_peak (hv : a < r a) : sellQuantile r (r a / a) = a := by
  have hR : 0 < r a := by linarith [h.pos]
  have ha : 0 < a := h.pos
  rw [SingleItemPricing.sellQuantile_of_linearTail h.cont h.zero_nonneg h.pos h.lt_one h.lin hR
    (div_pos hR ha) le_rfl]
  have e : (1 - a) * (r a / a) + r a = r a / a := by field_simp; ring
  rw [e, div_div_eq_mul_div]
  field_simp

end Lemma2Shape

/-! ## Analysis II: the objective -/

/-- **Virtual objective monotonicity under quantile-cut shifts.** For `n` curves with
`Lemma2Shape (r i) (a i)`, cut points `0 ≤ z i ≤ a i`, and `r₀ + ∑ i, r i (z i) = 1`, we have
`virtualObjective r₀ r ≤ virtualObjective 1 (fun i => shift (r i) (a i) (z i))`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3 (Lemma 8, Analysis II). -/
theorem lemma8_objective {n : ℕ} {r : Fin n → ℝ → ℝ} {a z : Fin n → ℝ} {r₀ : ℝ}
    (hshape : ∀ i, Lemma2Shape (r i) (a i)) (hz0 : ∀ i, 0 ≤ z i) (hza : ∀ i, z i ≤ a i)
    (hsum : r₀ + ∑ i, r i (z i) = 1) :
    virtualObjective r₀ r ≤ virtualObjective 1 fun i => shift (r i) (a i) (z i) := by
  have h := sum_add_integral_virtualLaw_le_shift (fun i => (hshape i).concave)
    (fun i => (hshape i).cont) (fun i => (hshape i).zero_nonneg) (fun i => (hshape i).pos)
    (fun i => (hshape i).lt_one) (fun i => (hshape i).mono) (fun i => (hshape i).lin) hz0 hza
  have h0 : ∀ i, shift (r i) (a i) (z i) 0 = 0 := fun i =>
    shift_zero (hshape i).concave (hshape i).lt_one (hz0 i) (hza i) (hshape i).mono
  unfold virtualObjective vTail
  simp only [h0, Finset.sum_const_zero, add_zero]
  linarith

/-! ## Analysis III: feasibility -/

section Chain

variable {n : ℕ} {r : Fin n → ℝ → ℝ} {a z : Fin n → ℝ} {r₀ : ℝ}

private lemma apRevenueAt_eq_integral (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ℝ) : apRevenueAt μ p = ∫ v, SingleItemPricing.anonymousReceipt p v ∂Measure.pi μ := by
  rw [SingleItemPricing.expectedAnonymousRevenue_eq]
  rfl

private lemma isProbabilityMeasure_cons {b : ℝ} (s : Fin n → ℝ → ℝ) (i : Fin (n + 1)) :
    IsProbabilityMeasure
      ((Fin.cons (equalRevenueLaw b) fun i => valueLaw (s i) : Fin (n + 1) → Measure ℝ) i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change IsProbabilityMeasure (valueLaw _); infer_instance
  · change IsProbabilityMeasure (valueLaw _); infer_instance

/-- **Anonymous-pricing revenue comparison on a cut-selling price set after shifting.** For `n`
curves with `Lemma2Shape (r i) (a i)` and `a i < r i (a i)`, cuts `0 ≤ z i ≤ a i`, `1 / 2 ≤ r₀`,
`r₀ + ∑ i, r i (z i) = 1`, and a price set `T ⊆ (1, ∞)` where every `p ∈ T` satisfies `p * z i ≤
r i (z i)`, every `i` with `z i < a i` has `r i (a i) / a i ∈ T`, and the original instance
`(equalRevenueLaw r₀, valueLaw (r i))` has `apRevenueAt ... p ≤ 1` for all `p ∈ T`: at every `p
∈ T`, the shifted instance `(equalRevenueLaw 1, valueLaw (shift (r i) (a i) (z i)))` earns at
most the original instance's `apRevenueAt` at `p`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, Appendix C.3 (Lemma 8,
Analysis III, Case II, and Lemma 29); generalized here from `T = (1, θ]` to any price set `T ⊆
(1, ∞)` satisfying the cut and peak hypotheses. -/
theorem lemma8_chain (hshape : ∀ i, Lemma2Shape (r i) (a i)) (hv : ∀ i, a i < r i (a i))
    (hz0 : ∀ i, 0 ≤ z i) (hza : ∀ i, z i ≤ a i) (hr₀ : 1 / 2 ≤ r₀)
    (hsum : r₀ + ∑ i, r i (z i) = 1) {T : Set ℝ} (hT : T ⊆ Ioi 1)
    (hsell : ∀ p ∈ T, ∀ i, p * z i ≤ r i (z i))
    (hpeak : ∀ i, z i < a i → r i (a i) / a i ∈ T)
    (hfeas : ∀ p ∈ T,
      apRevenueAt (Fin.cons (equalRevenueLaw r₀) fun i => valueLaw (r i) :
        Fin (n + 1) → Measure ℝ) p ≤ 1)
    {p : ℝ} (hp : p ∈ T) :
    apRevenueAt (Fin.cons (equalRevenueLaw 1) fun i => valueLaw (shift (r i) (a i) (z i)) :
        Fin (n + 1) → Measure ℝ) p ≤
      apRevenueAt (Fin.cons (equalRevenueLaw r₀) fun i => valueLaw (r i) :
        Fin (n + 1) → Measure ℝ) p := by
  have hLawR₀ : IsProbabilityMeasure (equalRevenueLaw r₀) := isProbabilityMeasure_cons (b := r₀) r 0
  have hProbOne : IsProbabilityMeasure (equalRevenueLaw 1) := isProbabilityMeasure_cons (b := 1) r 0
  have hOrigLaws := isProbabilityMeasure_cons (b := r₀) r
  have hShiftLaws := isProbabilityMeasure_cons (b := 1) fun i => shift (r i) (a i) (z i)
  rw [apRevenueAt_eq_integral, apRevenueAt_eq_integral]
  exact SingleItemPricing.integral_anonymousReceipt_shift_le (equalRevenueLaw r₀)
    (equalRevenueLaw 1) (fun i => (hshape i).concave) (fun i => (hshape i).cont)
    (fun i => (hshape i).zero_nonneg) (fun i => (hshape i).pos) (fun i => (hshape i).lt_one)
    (fun i => (hshape i).mono) (fun i => (hshape i).lin) hv hz0 hza hr₀ hsum hT
    (fun q hq => leftCDF_equalRevenueLaw (by linarith) (lt_trans one_pos (hT hq)))
    (fun q hq => leftCDF_equalRevenueLaw zero_le_one (lt_trans one_pos (hT hq))) hsell hpeak
    (fun q hq => (apRevenueAt_eq_integral _ q).symm.trans_le (hfeas q hq)) hp

/-- **Anonymous-pricing feasibility above the shifted slope bound.** For `n` curves with
`Lemma2Shape (r i) (a i)`, cuts `0 ≤ z i ≤ a i`, and `θ` such that `shift (r i) (a i) (z i) q ≤
θ * q` for every `i` and `q ∈ [0, 1]`, at every price `p > θ` with `p > 0` we have `apRevenueAt
(Fin.cons (equalRevenueLaw 1) (fun i => valueLaw (shift (r i) (a i) (z i)))) p ≤ 1`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, Appendix C.3 (Lemma 8,
Analysis III, Case I). -/
theorem lemma8_feasible_above (hshape : ∀ i, Lemma2Shape (r i) (a i)) (hz0 : ∀ i, 0 ≤ z i)
    (hza : ∀ i, z i ≤ a i) {θ : ℝ}
    (hbelow : ∀ i, ∀ q ∈ Icc (0 : ℝ) 1, shift (r i) (a i) (z i) q ≤ θ * q)
    {p : ℝ} (hp : θ < p) (hp0 : 0 < p) :
    apRevenueAt (Fin.cons (equalRevenueLaw 1) fun i => valueLaw (shift (r i) (a i) (z i)) :
        Fin (n + 1) → Measure ℝ) p ≤ 1 := by
  have hProbOne : IsProbabilityMeasure (equalRevenueLaw 1) := isProbabilityMeasure_cons (b := 1) r 0
  have hShiftLaws := isProbabilityMeasure_cons (b := 1) fun i => shift (r i) (a i) (z i)
  have h := SingleItemPricing.integral_anonymousReceipt_cons_eq_of_le_mul (equalRevenueLaw 1)
    (s := fun i => shift (r i) (a i) (z i))
    (fun i => concaveOn_shift (hshape i).concave (hshape i).lt_one (hz0 i) (hza i)
      (hshape i).mono)
    (fun i => continuousOn_shift (hshape i).cont (hshape i).lt_one (hz0 i) (hza i))
    (fun i => (shift_zero (hshape i).concave (hshape i).lt_one (hz0 i) (hza i)
      (hshape i).mono).ge) one_pos hbelow hp hp0 (leftCDF_equalRevenueLaw zero_le_one hp0)
  rw [apRevenueAt_eq_integral, h.1]
  exact h.2.le

end Chain

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
