/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.GameTheory.Mechanisms.Vickrey

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! # Second-price auction with a reserve: two uniform bidders

The second-price auction with reserve price `r` gives the item to the highest bidder
`vickreyWinner b` when that bid is at least `r`, at the price `max r (vickreyPrice b)`; otherwise
nobody buys and nobody pays. A bid equal to the reserve buys. The seller's receipt
`reserveReceipt r b` is the sum of the bidders' payments `reservePayment r b`, so it is a
function of the realized profile and the auction's rules, not of a distribution.

For two bidders with independent values uniform on `[0, 1]`, the expected receipt, computed as an
integral against the product of the two marginal laws, is

* `(1 + 3 r ^ 2 - 4 r ^ 3) / 3` for `0 ≤ r ≤ 1` (`uniformTwo_reserveRevenue`);
* `1 / 3` for `r ≤ 0`, the expected second-highest value, so a nonpositive reserve is no reserve
  (`uniformTwoReserveRevenue_of_nonpos`, `integral_vickreyPrice_uniformTwo`);
* `0` for `r ≥ 1` (`uniformTwoReserveRevenue_of_one_le`).

The polynomial is the revenue only on `[0, 1]`: at `r = -1` it is `8 / 3`, while the revenue is
`1 / 3`. The revenue is at most `5 / 12` at every real reserve, with equality exactly at `r = 1 / 2`
(`uniformTwoReserveRevenue_le`, `uniformTwoReserveRevenue_eq_max_iff`). This is optimality among
reserve prices only; optimality among all mechanisms is a separate statement.

The computation splits the receipt into the posted-price receipt `r` on the event that some
value is at least `r` and the competition surplus `max (min v₁ v₂ - r) 0`. For `0 ≤ r ≤ 1` their
expectations are `r * (1 - r ^ 2)`, by the product formula for the probability that both values
are below `r`, and `(1 - r) ^ 3 / 3`, an iterated integral over the unit square.

## References

* R. B. Myerson, "Optimal auction design", *Mathematics of Operations Research* 6 (1981),
  58–73, §§4–6.
* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013, Lecture 6,
  eq. (1) and §3.
-/

open MeasureTheory Set

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

section Rules

variable {n : ℕ} [Nonempty (Fin n)]

/-- **Allocation of the second-price auction with reserve `r`.** At the bid profile `b` of the
bidders `Fin n`, the highest bidder `vickreyWinner b` (the least index among equal highest bids)
gets the item, allocation `1`, when its bid is at least `r` (a bid equal to `r` buys); every
other bidder gets `0`. If the highest bid is below `r`, nobody gets the item. -/
noncomputable def reserveAllocation (r : ℝ) (b : Fin n → ℝ) : Fin n → ℝ :=
  if r ≤ b (vickreyWinner b) then Pi.single (vickreyWinner b) 1 else 0

/-- **Payments of the second-price auction with reserve `r`.** When the item is sold, the winner
`vickreyWinner b` pays the larger of the reserve and the highest other bid `vickreyPrice b`
(which is `0` when there is no other bidder, so a lone bidder facing a negative reserve pays `0`);
nobody else pays. When it is not sold, nobody pays. -/
noncomputable def reservePayment (r : ℝ) (b : Fin n → ℝ) : Fin n → ℝ :=
  if r ≤ b (vickreyWinner b) then Pi.single (vickreyWinner b) (max r (vickreyPrice b)) else 0

/-- **Seller's receipt** of the second-price auction with reserve `r` at the bid profile `b`:
the sum over the bidders of `reservePayment r b`. -/
noncomputable def reserveReceipt (r : ℝ) (b : Fin n → ℝ) : ℝ :=
  ∑ i, reservePayment r b i

/-- The receipt of the second-price auction with reserve `r` is `max r (vickreyPrice b)` when
the highest bid `b (vickreyWinner b)` is at least `r`, and `0` otherwise; `vickreyPrice b` is the
highest other bid, or `0` for a lone bidder. -/
theorem reserveReceipt_eq (r : ℝ) (b : Fin n → ℝ) :
    reserveReceipt r b = if r ≤ b (vickreyWinner b) then max r (vickreyPrice b) else 0 := by
  unfold reserveReceipt reservePayment
  split_ifs <;> simp

/-- The total allocation of the second-price auction with reserve `r` is `1` exactly when the
highest bid is at least `r`, and `0` otherwise. -/
theorem sum_reserveAllocation (r : ℝ) (b : Fin n → ℝ) :
    ∑ i, reserveAllocation r b i = if r ≤ b (vickreyWinner b) then 1 else 0 := by
  unfold reserveAllocation
  split_ifs <;> simp

/-- The Vickrey price `vickreyPrice b` (the highest bid of the bidders other than
`vickreyWinner b`, or `0` for a lone bidder) is nonnegative when all bids are. -/
theorem vickreyPrice_nonneg {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) : 0 ≤ vickreyPrice b := by
  unfold vickreyPrice
  split_ifs with h
  · obtain ⟨y, hy⟩ := h
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    exact (hb j).trans (Finset.le_max' _ _ hy)
  · exact le_rfl

/-- **A nonpositive reserve is no reserve.** For nonnegative bids and a reserve `r ≤ 0`, the
receipt of the second-price auction with reserve `r` is the Vickrey price `vickreyPrice b` (the
highest other bid, or `0` for a lone bidder). -/
theorem reserveReceipt_of_nonpos {r : ℝ} (hr : r ≤ 0) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) :
    reserveReceipt r b = vickreyPrice b := by
  rw [reserveReceipt_eq, ite_eq_left (hr.trans (hb _)),
    max_eq_right (hr.trans (vickreyPrice_nonneg hb))]

end Rules

section FinTwo

/-- With two bidders the Vickrey winner is bidder `0` exactly when `b 1 ≤ b 0`, so a tie goes to
bidder `0`, the least index; otherwise it is bidder `1`. -/
theorem vickreyWinner_finTwo (b : Fin 2 → ℝ) :
    vickreyWinner b = if b 1 ≤ b 0 then 0 else 1 := by
  have h0 := vickreyWinner_max b 0
  have h1 := vickreyWinner_max b 1
  split_ifs with h
  · by_contra hw
    have hw1 : vickreyWinner b = 1 := (Fin.exists_fin_two.mp ⟨_, rfl⟩).resolve_left hw
    have hmem : (0 : Fin 2) ∈ Finset.univ.filter (fun i => ∀ j, b j ≤ b i) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_two]
      exact ⟨le_rfl, h⟩
    have hle : vickreyWinner b ≤ 0 := Finset.min'_le _ _ hmem
    rw [hw1] at hle
    exact absurd hle (by decide)
  · rcases Fin.exists_fin_two.mp ⟨vickreyWinner b, rfl⟩ with hw | hw
    · rw [hw] at h1
      exact absurd h1 h
    · exact hw

/-- With two bidders the winning bid `b (vickreyWinner b)` is the larger bid
`max (b 0) (b 1)`. -/
theorem vickreyWinner_bid_finTwo (b : Fin 2 → ℝ) : b (vickreyWinner b) = max (b 0) (b 1) := by
  have h0 := vickreyWinner_max b 0
  have h1 := vickreyWinner_max b 1
  rcases Fin.exists_fin_two.mp ⟨vickreyWinner b, rfl⟩ with hw | hw <;> rw [hw] at h0 h1 ⊢
  · exact (max_eq_left h1).symm
  · exact (max_eq_right h0).symm

/-- With two bidders the Vickrey price `vickreyPrice b` is the smaller bid `min (b 0) (b 1)`. -/
theorem vickreyPrice_finTwo (b : Fin 2 → ℝ) : vickreyPrice b = min (b 0) (b 1) := by
  have h0 := vickreyWinner_max b 0
  have h1 := vickreyWinner_max b 1
  have e0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have e1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  unfold vickreyPrice
  rcases Fin.exists_fin_two.mp ⟨vickreyWinner b, rfl⟩ with hw | hw <;> rw [hw] at h0 h1
  · simp only [hw, e0, Finset.image_singleton, Finset.singleton_nonempty, dite_true,
      Finset.max'_singleton]
    exact (min_eq_right h1).symm
  · simp only [hw, e1, Finset.image_singleton, Finset.singleton_nonempty, dite_true,
      Finset.max'_singleton]
    exact (min_eq_left h0).symm

/-- With two bidders the receipt of the second-price auction with reserve `r` is
`max r (min (b 0) (b 1))` when `r ≤ max (b 0) (b 1)` (a tie with `r` sells), and `0`
otherwise. -/
theorem reserveReceipt_finTwo (r : ℝ) (b : Fin 2 → ℝ) :
    reserveReceipt r b = if r ≤ max (b 0) (b 1) then max r (min (b 0) (b 1)) else 0 := by
  rw [reserveReceipt_eq, vickreyWinner_bid_finTwo b, vickreyPrice_finTwo b]

end FinTwo

/-- **Expected revenue of the second-price auction with reserve `r` for two independent
`U[0, 1]` bidders.** The integral of the realized receipt `reserveReceipt r` against the
product `Measure.pi` of two copies of Lebesgue measure restricted to `[0, 1]`. -/
noncomputable def uniformTwoReserveRevenue (r : ℝ) : ℝ :=
  ∫ b, reserveReceipt r b ∂Measure.pi fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)

section Computation

/-- Lebesgue measure on `[0, 1]` is a probability measure. -/
private theorem isProbabilityMeasure_unit :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

/-- Receipt in coordinates `p = (v₁, v₂)`. -/
private noncomputable def receiptTwo (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  if r ≤ max p.1 p.2 then max r (min p.1 p.2) else 0

/-- Transfer the integral over the product of the marginals to the unit square. -/
private theorem uniformTwoReserveRevenue_eq_prod (r : ℝ) :
    uniformTwoReserveRevenue r = ∫ p, receiptTwo r p ∂(volume.restrict (Icc (0 : ℝ) 1)).prod
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hmp := measurePreserving_finTwoArrow (volume.restrict (Icc (0 : ℝ) 1))
  rw [uniformTwoReserveRevenue, ← hmp.integral_comp' (receiptTwo r)]
  congr 1
  funext b
  rw [reserveReceipt_finTwo]
  rfl

/-- The product of the two marginals is Lebesgue measure on the unit square. -/
private theorem prod_unit_eq :
    (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)) =
      (volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  rw [Measure.prod_restrict, Measure.volume_eq_prod]

/-- The receipt splits into the posted-price part and the competition surplus. -/
private theorem receiptTwo_eq (r : ℝ) (p : ℝ × ℝ) :
    receiptTwo r p = (Iio r ×ˢ Iio r)ᶜ.indicator (fun _ => r) p + max (min p.1 p.2 - r) 0 := by
  unfold receiptTwo
  by_cases h : r ≤ max p.1 p.2
  · have hm : p ∈ (Iio r ×ˢ Iio r)ᶜ := by
      simp only [mem_compl_iff, mem_prod, mem_Iio, not_and_or, not_lt]
      rcases le_max_iff.mp h with h | h
      · exact Or.inl h
      · exact Or.inr h
    rw [ite_eq_left h, indicator_of_mem hm]
    rcases le_total r (min p.1 p.2) with h' | h'
    · rw [max_eq_right h', max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h', max_eq_right (by linarith)]
      ring
  · have hm : p ∉ (Iio r ×ˢ Iio r)ᶜ := by
      simp only [not_le, max_lt_iff] at h
      simp [h.1, h.2]
    rw [ite_eq_right h, indicator_of_notMem hm]
    have : min p.1 p.2 - r ≤ 0 := by
      linarith [min_le_max (a := p.1) (b := p.2), not_le.mp h]
    rw [max_eq_right this]
    ring

/-- `P(v < r) = r` for `v ∼ U[0, 1]` and `r ∈ [0, 1]`. -/
private theorem measureReal_unit_Iio {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Iio r) = r := by
  rw [measureReal_restrict_apply measurableSet_Iio]
  have : Iio r ∩ Icc (0 : ℝ) 1 = Ico 0 r := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, by linarith⟩
  rw [this, Real.volume_real_Ico_of_le hr0, sub_zero]

/-- Expected posted-price part: `r` times the probability that some value is at least `r`. -/
private theorem integral_salePart {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ p, (Iio r ×ˢ Iio r)ᶜ.indicator (fun _ => r) p ∂(volume.restrict (Icc (0 : ℝ) 1)).prod
      (volume.restrict (Icc (0 : ℝ) 1)) = r * (1 - r ^ 2) := by
  have := isProbabilityMeasure_unit
  have hS : MeasurableSet (Iio r ×ˢ Iio r) := measurableSet_Iio.prod measurableSet_Iio
  rw [integral_indicator_const r hS.compl, measureReal_compl hS, measureReal_prod_prod,
    measureReal_unit_Iio hr0 hr1, probReal_univ, smul_eq_mul]
  ring

/-- Inner integral of the competition surplus at a fixed first value `x ≤ 1`. -/
private theorem inner_surplus {r x : ℝ} (hr0 : 0 ≤ r) (hx1 : x ≤ 1) :
    ∫ y in (0 : ℝ)..1, max (min x y - r) 0 = max (x - r) 0 * (2 - x - r) / 2 := by
  have hc : Continuous fun y : ℝ => max (min x y - r) 0 := by fun_prop
  rcases le_or_gt x r with hxr | hxr
  · rw [max_eq_right (by linarith), zero_mul, zero_div]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_,
      intervalIntegral.integral_zero]
    intro y _
    exact max_eq_right (by linarith [min_le_left x y])
  · have hi : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ => max (min x y - r) 0) volume a b :=
      fun a b => hc.intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hi r x) (hi x 1)]
    have e1 : ∫ y in (0 : ℝ)..r, max (min x y - r) 0 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_,
        intervalIntegral.integral_zero]
      intro y hy
      rw [uIcc_of_le hr0] at hy
      exact max_eq_right (by linarith [min_le_right x y, hy.2])
    have e2 : ∫ y in r..x, max (min x y - r) 0 = (x - r) ^ 2 / 2 := by
      rw [intervalIntegral.integral_congr (g := fun y => y - r) ?_]
      · simp
        ring
      intro y hy
      rw [uIcc_of_le hxr.le] at hy
      simp only
      rw [min_eq_right hy.2]
      exact max_eq_left (by linarith [hy.1])
    have e3 : ∫ y in x..1, max (min x y - r) 0 = (1 - x) * (x - r) := by
      rw [intervalIntegral.integral_congr (g := fun _ => x - r) ?_]
      · simp
        ring
      intro y hy
      rw [uIcc_of_le hx1] at hy
      simp only
      rw [min_eq_left hy.1]
      exact max_eq_left (by linarith)
    rw [e1, e2, e3, max_eq_left (by linarith)]
    ring

/-- Outer integral of the competition surplus. -/
private theorem outer_surplus {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ x in (0 : ℝ)..1, max (x - r) 0 * (2 - x - r) / 2 = (1 - r) ^ 3 / 3 := by
  have hc : Continuous fun x : ℝ => max (x - r) 0 * (2 - x - r) / 2 := by fun_prop
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => max (x - r) 0 * (2 - x - r) / 2)
      volume a b := fun a b => hc.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r 1)]
  have e1 : ∫ x in (0 : ℝ)..r, max (x - r) 0 * (2 - x - r) / 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_,
      intervalIntegral.integral_zero]
    intro x hx
    rw [uIcc_of_le hr0] at hx
    simp only
    rw [max_eq_right (by linarith [hx.2]), zero_mul, zero_div]
  have e2 : ∫ x in r..1, max (x - r) 0 * (2 - x - r) / 2 = (1 - r) ^ 3 / 3 := by
    rw [intervalIntegral.integral_congr (g := fun x => x - x ^ 2 / 2 + (r ^ 2 / 2 - r)) ?_]
    · have h1 : IntervalIntegrable (fun x : ℝ => x) volume r 1 :=
        continuous_id.intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun x : ℝ => x ^ 2 / 2) volume r 1 :=
        (by fun_prop : Continuous fun x : ℝ => x ^ 2 / 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const,
        intervalIntegral.integral_sub h1 h2, integral_id, intervalIntegral.integral_div,
        integral_pow, intervalIntegral.integral_const, smul_eq_mul]
      ring
    intro x hx
    rw [uIcc_of_le hr1] at hx
    simp only
    rw [max_eq_left (by linarith [hx.1])]
    ring
  rw [e1, e2, zero_add]

/-- Integrals against `U[0, 1]` are interval integrals over `[0, 1]`. -/
private theorem integral_unit_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ x, f x ∂volume.restrict (Icc (0 : ℝ) 1) = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- Expected competition surplus `E[max (min v₁ v₂ - r) 0] = (1 - r) ^ 3 / 3`. -/
private theorem integral_surplusPart {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ p, max (min p.1 p.2 - r) 0 ∂(volume.restrict (Icc (0 : ℝ) 1)).prod
      (volume.restrict (Icc (0 : ℝ) 1)) = (1 - r) ^ 3 / 3 := by
  have hint : Integrable (fun p : ℝ × ℝ => max (min p.1 p.2 - r) 0)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [prod_unit_eq]
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => max (min p.1 p.2 - r) 0).continuousOn
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integral_prod _ hint]
  have hin : ∀ x ∈ Icc (0 : ℝ) 1,
      ∫ y, max (min x y - r) 0 ∂volume.restrict (Icc (0 : ℝ) 1) =
        max (x - r) 0 * (2 - x - r) / 2 := by
    intro x hx
    rw [integral_unit_eq_intervalIntegral, inner_surplus hr0 hx.2]
  rw [setIntegral_congr_fun measurableSet_Icc hin, integral_unit_eq_intervalIntegral,
    outer_surplus hr0 hr1]

end Computation

/-- **Reserve revenue curve on `[0, 1]`.** For two bidders with independent `U[0, 1]` values, the
expected receipt of the second-price auction with reserve `r ∈ [0, 1]` is
`(1 + 3 r ^ 2 - 4 r ^ 3) / 3`. -/
theorem uniformTwo_reserveRevenue {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ b, reserveReceipt r b ∂Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) =
      (1 + 3 * r ^ 2 - 4 * r ^ 3) / 3 := by
  have := isProbabilityMeasure_unit
  change uniformTwoReserveRevenue r = _
  rw [uniformTwoReserveRevenue_eq_prod]
  simp_rw [receiptTwo_eq]
  have hS : MeasurableSet (Iio r ×ˢ Iio r) := measurableSet_Iio.prod measurableSet_Iio
  have hsurp : Integrable (fun p : ℝ × ℝ => max (min p.1 p.2 - r) 0)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [prod_unit_eq]
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => max (min p.1 p.2 - r) 0).continuousOn
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integral_add ((integrable_const r).indicator hS.compl) hsurp, integral_salePart hr0 hr1,
    integral_surplusPart hr0 hr1]
  ring

section Curve

/-- Transfer an integral over the product of the two marginals to the unit square. -/
private theorem integral_pi_unit (f : (Fin 2 → ℝ) → ℝ) :
    ∫ b, f b ∂Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) =
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f (MeasurableEquiv.finTwoArrow.symm p) := by
  have hmp := measurePreserving_finTwoArrow (volume.restrict (Icc (0 : ℝ) 1))
  rw [← prod_unit_eq, ← hmp.integral_comp' (fun p => f (MeasurableEquiv.finTwoArrow.symm p))]
  simp only [MeasurableEquiv.symm_apply_apply]

/-- The revenue as an integral over the unit square. -/
private theorem uniformTwoReserveRevenue_eq_setIntegral (r : ℝ) :
    uniformTwoReserveRevenue r = ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, receiptTwo r p := by
  rw [uniformTwoReserveRevenue, integral_pi_unit]
  congr 1
  funext p
  rw [reserveReceipt_finTwo]
  rfl

/-- For two bidders with independent values uniform on `[0, 1]`, the second-price auction with
reserve `0` has expected revenue `1 / 3`. -/
theorem uniformTwoReserveRevenue_zero : uniformTwoReserveRevenue 0 = 1 / 3 := by
  rw [uniformTwoReserveRevenue, uniformTwo_reserveRevenue le_rfl zero_le_one]
  norm_num

/-- For two bidders with independent values uniform on `[0, 1]`, the second-price auction with
reserve `1 / 2` has expected revenue `5 / 12`. -/
theorem uniformTwoReserveRevenue_half : uniformTwoReserveRevenue (1 / 2) = 5 / 12 := by
  rw [uniformTwoReserveRevenue, uniformTwo_reserveRevenue (by norm_num) (by norm_num)]
  norm_num

/-- For two bidders with independent values uniform on `[0, 1]`, the second-price auction with
reserve `1`, the top of the support, has expected revenue `0`: a sale needs a value of exactly `1`,
an event of probability `0`. -/
theorem uniformTwoReserveRevenue_one : uniformTwoReserveRevenue 1 = 0 := by
  rw [uniformTwoReserveRevenue, uniformTwo_reserveRevenue zero_le_one le_rfl]
  norm_num

/-- **Below the support.** For two bidders with independent values uniform on `[0, 1]`, the
second-price auction with a reserve `r ≤ 0` has expected revenue `1 / 3`, the revenue without a
reserve. -/
theorem uniformTwoReserveRevenue_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    uniformTwoReserveRevenue r = 1 / 3 := by
  rw [← uniformTwoReserveRevenue_zero, uniformTwoReserveRevenue_eq_setIntegral,
    uniformTwoReserveRevenue_eq_setIntegral]
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p hp => ?_
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩⟩ := hp
  have hm : 0 ≤ min p.1 p.2 := le_min h1 h2
  have hM : 0 ≤ max p.1 p.2 := le_max_of_le_left h1
  simp only [receiptTwo, hM, hr.trans hM, ite_true, max_eq_right hm, max_eq_right (hr.trans hm)]

/-- **Above the support.** For two bidders with independent values uniform on `[0, 1]`, the
second-price auction with a reserve `r ≥ 1` has expected revenue `0`. -/
theorem uniformTwoReserveRevenue_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    uniformTwoReserveRevenue r = 0 := by
  rcases hr.eq_or_lt with rfl | hr
  · exact uniformTwoReserveRevenue_one
  rw [uniformTwoReserveRevenue_eq_setIntegral,
    setIntegral_congr_fun (g := fun _ => (0 : ℝ)) (measurableSet_Icc.prod measurableSet_Icc),
    integral_zero]
  intro p hp
  obtain ⟨⟨-, h1⟩, ⟨-, h2⟩⟩ := hp
  have : ¬ r ≤ max p.1 p.2 := not_le.mpr ((max_le h1 h2).trans_lt hr)
  simp only [receiptTwo, this, ite_false]

/-- **The full reserve revenue curve.** For two bidders with independent values uniform on `[0, 1]`,
the expected revenue of the second-price auction with reserve `r` is `1 / 3` for `r ≤ 0`,
`(1 + 3 r ^ 2 - 4 r ^ 3) / 3` for `0 < r ≤ 1`, and `0` for `r > 1`, for every real `r`. -/
theorem uniformTwoReserveRevenue_eq (r : ℝ) :
    uniformTwoReserveRevenue r =
      if r ≤ 0 then 1 / 3 else if r ≤ 1 then (1 + 3 * r ^ 2 - 4 * r ^ 3) / 3 else 0 := by
  split_ifs with h0 h1
  · exact uniformTwoReserveRevenue_of_nonpos h0
  · exact uniformTwo_reserveRevenue (not_le.mp h0).le h1
  · exact uniformTwoReserveRevenue_of_one_le (not_le.mp h1).le

/-- **No reserve.** For two bidders with independent values uniform on `[0, 1]` (the integral is
against the product of two copies of Lebesgue measure on `[0, 1]`), the expected Vickrey price, the
expected smaller value, is `1 / 3`. -/
theorem integral_vickreyPrice_uniformTwo :
    ∫ b, vickreyPrice b ∂Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) =
      1 / 3 := by
  rw [← uniformTwoReserveRevenue_zero, uniformTwoReserveRevenue_eq_setIntegral, integral_pi_unit]
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p hp => ?_
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩⟩ := hp
  rw [vickreyPrice_finTwo]
  have hm : 0 ≤ min p.1 p.2 := le_min h1 h2
  have hM : 0 ≤ max p.1 p.2 := le_max_of_le_left h1
  simp [receiptTwo, hM, max_eq_right hm]

/-- **Optimal reserve.** For two bidders with independent values uniform on `[0, 1]`, the
second-price auction with any real reserve has expected revenue at most `5 / 12`. This is optimality
within the family of second-price auctions with a reserve, not among all mechanisms. -/
theorem uniformTwoReserveRevenue_le (r : ℝ) : uniformTwoReserveRevenue r ≤ 5 / 12 := by
  rw [uniformTwoReserveRevenue_eq]
  split_ifs with h0 h1
  · norm_num
  · nlinarith [sq_nonneg (2 * r - 1), (not_le.mp h0).le]
  · norm_num

/-- **The optimal reserve is unique.** For two bidders with independent values uniform on `[0, 1]`,
the expected revenue `5 / 12` of the second-price auction with reserve `r`, the maximum over all
real reserves (`uniformTwoReserveRevenue_le`), is attained exactly at `r = 1 / 2`. -/
theorem uniformTwoReserveRevenue_eq_max_iff (r : ℝ) :
    uniformTwoReserveRevenue r = 5 / 12 ↔ r = 1 / 2 := by
  refine ⟨fun h => ?_, fun h => h ▸ uniformTwoReserveRevenue_half⟩
  rw [uniformTwoReserveRevenue_eq] at h
  split_ifs at h with h0 h1
  · norm_num at h
  · have hr : 0 < r := not_le.mp h0
    have hsq : (2 * r - 1) ^ 2 * (4 * r + 1) = 0 := by linear_combination -12 * h
    rcases mul_eq_zero.mp hsq with h' | h'
    · nlinarith [pow_eq_zero_iff (n := 2) (a := 2 * r - 1) two_ne_zero |>.mp h']
    · linarith
  · norm_num at h

end Curve

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
