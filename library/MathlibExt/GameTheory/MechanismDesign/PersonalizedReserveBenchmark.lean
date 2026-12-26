/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserveApprox
public import MathlibExt.GameTheory.MechanismDesign.AnonymousPostedPrice
public import MathlibExt.GameTheory.MechanismDesign.UniformTwoReserve
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Reserve benchmarks and their comparisons

For a measure `μ` on bid profiles, `eagerReserveRevenue μ r` integrates the sum of payments
of `eagerReserve n r`. When `μ` is a probability law and those payments are integrable, this
integral is the expected revenue. The two benchmarks are suprema of these integrals:

* `anonymousReserveBenchmark μ` (AR): over common reserves `ρ ≥ 0`;
* `personalizedReserveBenchmark μ`: over reserve vectors `r ≥ 0`.

Both are `iSup`s in `ℝ`, which are junk (`0`) on families that are not bounded above; nothing
makes them finite by itself. A single bidder whose value is `4 ^ k` with probability `2 ^ (-k)`
(`k ≥ 1`) has an unbounded revenue family: the reserve `4 ^ k` earns at least `2 ^ k`. When
`μ`-almost every bid profile is nonnegative and every coordinate is `μ`-integrable, every revenue
is between `0` and the sum of the coordinate integrals. Thus the families are bounded, and the
benchmarks are their least upper bounds
(`isLUB_anonymousReserveBenchmark`, `isLUB_personalizedReserveBenchmark`). All results in
the section `Bounded` assume these two moment conditions; no density, regularity, independence or
bounded support is assumed.

## Comparisons

* `anonymousReserveBenchmark_le_personalized`: AR ≤ personalized, by exact simulation: the
  anonymous reserve `ρ` *is* the personalized reserve vector `fun _ => ρ`.
* `integral_anonymousReceipt_le_anonymousReserveBenchmark`, `iSup_anonymousReceipt_le`:
  under the two moment conditions, every anonymous posted price `p ∈ ℝ` earns at most AR. This
  is a revenue comparison, not an equality of allocation or payment rules. At nonnegative prices
  the profilewise comparison is with the usual reserve auction. At every real price,
  `anonymousReceipt_le_sum_anonymousReserve_pay` compares with the rule that replaces bids below
  the common reserve by `-1`.

## Bridges

* `anonymousReserve_alloc_eq_reserveAllocation`, `anonymousReserve_pay_eq_reservePayment`,
  `sum_anonymousReserve_pay_eq_reserveReceipt`: for `ρ ≥ 0` the anonymous eager auction has the
  allocation, payments and receipt of `SingleItemPricing.reserveAllocation`,
  `reservePayment`, `reserveReceipt`, at every bid profile.
* `anonymousReceipt_eq_ite`: the posted-price receipt `SingleItemPricing.anonymousReceipt p b`
  is `p` if some bid reaches `p`, and `0` otherwise.
* `anonymousReserveBenchmark_eq_iSup_reserveReceipt`: under the two moment conditions, AR is the
  supremum of the integrated `reserveReceipt` over *all* real reserves (for almost surely
  nonnegative bids a nonpositive reserve earns what reserve `0` earns).

## References

* J. D. Hartline and T. Roughgarden, "Simple versus optimal mechanisms", *EC 2009*, §§2, 3.2, 5.
* S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, "Optimal auctions vs.
  anonymous pricing", *Games and Economic Behavior* 118 (2019), §2.
-/

namespace MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing (reserveAllocation reservePayment
  reserveReceipt anonymousReceipt)

variable {n : ℕ} [Nonempty (Fin n)]

/-! ### Bridges to the reserve-price and posted-price rules -/

/-- For a reserve `ρ ≥ 0`, the anonymous eager auction allocates as `reserveAllocation ρ` at
every bid profile. -/
theorem anonymousReserve_alloc_eq_reserveAllocation {ρ : ℝ} (hρ : 0 ≤ ρ) (b : Fin n → ℝ) :
    (anonymousReserve n ρ).alloc b = reserveAllocation ρ b :=
  (eagerReserve_const_alloc_eq_lazy hρ b).trans rfl

/-- For a reserve `ρ ≥ 0`, the anonymous eager auction charges as `reservePayment ρ` at every
bid profile. -/
theorem anonymousReserve_pay_eq_reservePayment {ρ : ℝ} (hρ : 0 ≤ ρ) (b : Fin n → ℝ) :
    (anonymousReserve n ρ).pay b = reservePayment ρ b :=
  (eagerReserve_const_pay_eq_lazy hρ b).trans rfl

/-- For a reserve `ρ ≥ 0`, the anonymous eager auction's receipt, the sum of its payments, is
`reserveReceipt ρ` at every bid profile. -/
theorem sum_anonymousReserve_pay_eq_reserveReceipt {ρ : ℝ} (hρ : 0 ≤ ρ) (b : Fin n → ℝ) :
    ∑ i, (anonymousReserve n ρ).pay b i = reserveReceipt ρ b := by
  rw [anonymousReserve_pay_eq_reservePayment hρ]
  rfl

omit [Nonempty (Fin n)] in
/-- The receipt of posting the common price `p` at bids `b` is `p` if some bid reaches `p`, and
`0` otherwise. -/
theorem anonymousReceipt_eq_ite (p : ℝ) (b : Fin n → ℝ) :
    anonymousReceipt p b = if ∃ i, p ≤ b i then p else 0 := by
  by_cases h : ∃ i, p ≤ b i <;> simp [anonymousReceipt, h]

/-- For every real price `p` and every bid profile, posting `p` collects at most the total
payment of `anonymousReserve n p`. This rule replaces bids below `p` by `-1` before choosing the
winner and computing the price. For `p ≥ 0` it is the usual eager auction with common reserve `p`;
for negative `p`, replacing a bid can differ from discarding it. -/
theorem anonymousReceipt_le_sum_anonymousReserve_pay {p : ℝ} (b : Fin n → ℝ) :
    anonymousReceipt p b ≤ ∑ i, (anonymousReserve n p).pay b i := by
  rw [anonymousReceipt_eq_ite]
  exact anonymousReserve_revenue_ge b

/-- For a price `p ≥ 0` and every bid profile `b`, the receipt of posting the common price `p`
is at most `reserveReceipt p b`, the receipt of the second-price auction with reserve `p`. -/
theorem anonymousReceipt_le_reserveReceipt {p : ℝ} (hp : 0 ≤ p) (b : Fin n → ℝ) :
    anonymousReceipt p b ≤ reserveReceipt p b := by
  rw [← sum_anonymousReserve_pay_eq_reserveReceipt hp]
  exact anonymousReceipt_le_sum_anonymousReserve_pay b

/-! ### Integrated revenue -/

/-- Integral of the total payment of the rule that replaces bids below their reserves by `-1`.
For a nonnegative reserve vector this is the eager second-price auction. For a probability law
with integrable receipts the integral is expected revenue; a nonintegrable receipt has Bochner
integral zero by convention. -/
noncomputable def eagerReserveRevenue (μ : Measure (Fin n → ℝ)) (r : Fin n → ℝ) : ℝ :=
  ∫ t, ∑ i, (eagerReserve n r).pay t i ∂μ

variable {μ : Measure (Fin n → ℝ)}

theorem eagerReserveRevenue_nonneg {r : Fin n → ℝ} (hr : 0 ≤ r) :
    0 ≤ eagerReserveRevenue μ r :=
  integral_nonneg fun t => revenue_nonneg hr t

/-- For a nonnegative reserve vector and a nonnegative bid profile, the eager auction's receipt
is at most the sum of the bids. -/
theorem sum_eagerReserve_pay_le_sum {r : Fin n → ℝ} (hr : 0 ≤ r) {t : Fin n → ℝ}
    (ht : ∀ i, 0 ≤ t i) : ∑ i, (eagerReserve n r).pay t i ≤ ∑ i, t i :=
  Finset.sum_le_sum fun i _ => (eagerReserve_pay_mem hr t i).2.trans (max_le le_rfl (ht i))

theorem integrable_sum_eagerReserve_pay {r : Fin n → ℝ} (hr : 0 ≤ r)
    (hnn : ∀ᵐ t ∂μ, ∀ i, 0 ≤ t i) (hint : ∀ i, Integrable (fun t : Fin n → ℝ => t i) μ) :
    Integrable (fun t => ∑ i, (eagerReserve n r).pay t i) μ := by
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => hint i)
    (Finset.measurable_sum _ fun i _ => measurable_eagerReserve_pay r i).aestronglyMeasurable ?_
  filter_upwards [hnn] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (revenue_nonneg hr t)]
  exact sum_eagerReserve_pay_le_sum hr ht

/-- **Revenue bound.** For a nonnegative reserve vector, if `μ`-almost every bid profile is
nonnegative and every coordinate `t ↦ t i` is `μ`-integrable, the integrated revenue of the eager
auction is at most the sum of the coordinate integrals. -/
theorem eagerReserveRevenue_le {r : Fin n → ℝ} (hr : 0 ≤ r) (hnn : ∀ᵐ t ∂μ, ∀ i, 0 ≤ t i)
    (hint : ∀ i, Integrable (fun t : Fin n → ℝ => t i) μ) :
    eagerReserveRevenue μ r ≤ ∑ i, ∫ t, t i ∂μ := by
  rw [← integral_finsetSum _ fun i _ => hint i]
  refine integral_mono_ae (integrable_sum_eagerReserve_pay hr hnn hint)
    (integrable_finsetSum Finset.univ fun i _ => hint i) ?_
  filter_upwards [hnn] with t ht
  exact sum_eagerReserve_pay_le_sum hr ht

/-- If `μ`-almost every bid profile is nonnegative, the integral of `reserveReceipt` at a
nonpositive reserve is the integrated revenue of the eager auction with reserve `0`. Without the
sign condition this fails: for the point mass at the bid profile `(-1, -1)`, the reserve `-1`
collects `-1`, while the reserve `0` sells nothing. -/
theorem integral_reserveReceipt_of_nonpos (hnn : ∀ᵐ t ∂μ, ∀ i, 0 ≤ t i) {r : ℝ} (hr : r ≤ 0) :
    ∫ t, reserveReceipt r t ∂μ = eagerReserveRevenue μ (fun _ => 0) := by
  unfold eagerReserveRevenue
  refine integral_congr_ae ?_
  filter_upwards [hnn] with t ht
  rw [SingleItemPricing.reserveReceipt_of_nonpos hr ht,
    ← SingleItemPricing.reserveReceipt_of_nonpos le_rfl ht]
  exact (sum_anonymousReserve_pay_eq_reserveReceipt le_rfl t).symm

theorem integral_reserveReceipt_eq {r : ℝ} (hr : 0 ≤ r) :
    ∫ t, reserveReceipt r t ∂μ = eagerReserveRevenue μ (fun _ => r) := by
  unfold eagerReserveRevenue
  exact integral_congr_ae
    (ae_of_all _ fun t => (sum_anonymousReserve_pay_eq_reserveReceipt hr t).symm)

/-! ### Benchmarks -/

/-- **Anonymous-reserve benchmark (AR).** The supremum over common reserves `ρ ≥ 0` of the
integrated revenue of the second-price auction with anonymous reserve `ρ`, as a real `iSup`: it is
`0` by convention when these revenues are not bounded above. If `μ`-almost every bid profile is
nonnegative and every coordinate `t ↦ t i` is `μ`-integrable, it is their least upper bound
(`isLUB_anonymousReserveBenchmark`). -/
noncomputable def anonymousReserveBenchmark (μ : Measure (Fin n → ℝ)) : ℝ :=
  ⨆ ρ : {ρ : ℝ // 0 ≤ ρ}, eagerReserveRevenue μ (fun _ => (ρ : ℝ))

/-- **Personalized-reserve benchmark.** The supremum over reserve vectors `r ≥ 0` of the integrated
revenue of the eager auction, as a real `iSup`: it is `0` by convention when these revenues are not
bounded above. If `μ`-almost every bid profile is nonnegative and every coordinate `t ↦ t i` is
`μ`-integrable, it is their least upper bound (`isLUB_personalizedReserveBenchmark`). -/
noncomputable def personalizedReserveBenchmark (μ : Measure (Fin n → ℝ)) : ℝ :=
  ⨆ r : {r : Fin n → ℝ // 0 ≤ r}, eagerReserveRevenue μ r

section Bounded

variable (hnn : ∀ᵐ t ∂μ, ∀ i, 0 ≤ t i) (hint : ∀ i, Integrable (fun t : Fin n → ℝ => t i) μ)
include hnn hint

local instance instNonemptyAnonymousReserve : Nonempty {ρ : ℝ // 0 ≤ ρ} := ⟨⟨0, le_rfl⟩⟩
local instance instNonemptyPersonalizedReserve : Nonempty {r : Fin n → ℝ // 0 ≤ r} := ⟨⟨0, le_rfl⟩⟩

theorem bddAbove_anonymousReserveRevenue :
    BddAbove (range fun ρ : {ρ : ℝ // 0 ≤ ρ} => eagerReserveRevenue μ (fun _ => (ρ : ℝ))) :=
  ⟨∑ i, ∫ t, t i ∂μ, by
    rintro _ ⟨ρ, rfl⟩
    exact eagerReserveRevenue_le (fun _ => ρ.2) hnn hint⟩

theorem bddAbove_personalizedReserveRevenue :
    BddAbove (range fun r : {r : Fin n → ℝ // 0 ≤ r} => eagerReserveRevenue μ r) :=
  ⟨∑ i, ∫ t, t i ∂μ, by
    rintro _ ⟨r, rfl⟩
    exact eagerReserveRevenue_le r.2 hnn hint⟩

/-- **AR is the least upper bound** of the anonymous-reserve revenues, if `μ`-almost every bid
profile is nonnegative and every coordinate `t ↦ t i` is `μ`-integrable. -/
theorem isLUB_anonymousReserveBenchmark :
    IsLUB (range fun ρ : {ρ : ℝ // 0 ≤ ρ} => eagerReserveRevenue μ (fun _ => (ρ : ℝ)))
      (anonymousReserveBenchmark μ) := by
  exact isLUB_ciSup (bddAbove_anonymousReserveRevenue hnn hint)

/-- **The personalized benchmark is the least upper bound** of the personalized revenues, if
`μ`-almost every bid profile is nonnegative and every coordinate `t ↦ t i` is `μ`-integrable. -/
theorem isLUB_personalizedReserveBenchmark :
    IsLUB (range fun r : {r : Fin n → ℝ // 0 ≤ r} => eagerReserveRevenue μ r)
      (personalizedReserveBenchmark μ) := by
  exact isLUB_ciSup (bddAbove_personalizedReserveRevenue hnn hint)

theorem le_anonymousReserveBenchmark {ρ : ℝ} (hρ : 0 ≤ ρ) :
    eagerReserveRevenue μ (fun _ => ρ) ≤ anonymousReserveBenchmark μ :=
  le_ciSup (bddAbove_anonymousReserveRevenue hnn hint) ⟨ρ, hρ⟩

theorem le_personalizedReserveBenchmark {r : Fin n → ℝ} (hr : 0 ≤ r) :
    eagerReserveRevenue μ r ≤ personalizedReserveBenchmark μ :=
  le_ciSup (bddAbove_personalizedReserveRevenue hnn hint) ⟨r, hr⟩

theorem anonymousReserveBenchmark_nonneg : 0 ≤ anonymousReserveBenchmark μ :=
  (eagerReserveRevenue_nonneg (r := fun _ => (0 : ℝ)) (fun _ => le_rfl)).trans
    (le_anonymousReserveBenchmark hnn hint le_rfl)

theorem anonymousReserveBenchmark_le_sum :
    anonymousReserveBenchmark μ ≤ ∑ i, ∫ t, t i ∂μ :=
  ciSup_le fun ρ => eagerReserveRevenue_le (fun _ => ρ.2) hnn hint

theorem personalizedReserveBenchmark_le_sum :
    personalizedReserveBenchmark μ ≤ ∑ i, ∫ t, t i ∂μ :=
  ciSup_le fun r => eagerReserveRevenue_le r.2 hnn hint

/-- **AR ≤ personalized reserves, by exact simulation.** If `μ`-almost every bid profile is
nonnegative and every coordinate `t ↦ t i` is `μ`-integrable, the anonymous-reserve benchmark is at
most the personalized-reserve benchmark: each anonymous reserve auction is the personalized one with
a constant reserve vector. -/
theorem anonymousReserveBenchmark_le_personalized :
    anonymousReserveBenchmark μ ≤ personalizedReserveBenchmark μ :=
  ciSup_le fun ρ => le_personalizedReserveBenchmark hnn hint (r := fun _ => (ρ : ℝ))
    (fun _ => ρ.2)

/-- **Every anonymous posted price earns at most AR.** If `μ`-almost every bid profile is
nonnegative and every coordinate `t ↦ t i` is `μ`-integrable, the integrated receipt of every real
posted price `p` is at most the anonymous-reserve benchmark. For `p ≥ 0` this integrates the
profilewise dominance `anonymousReceipt_le_sum_anonymousReserve_pay`; for `p < 0` the receipt is
nonpositive. -/
theorem integral_anonymousReceipt_le_anonymousReserveBenchmark (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂μ ≤ anonymousReserveBenchmark μ := by
  rcases le_or_gt 0 p with hp | hp
  · refine le_trans ?_ (le_anonymousReserveBenchmark hnn hint hp)
    refine integral_mono_of_nonneg (ae_of_all _ fun v => ?_)
      (integrable_sum_eagerReserve_pay (fun _ => hp) hnn hint)
      (ae_of_all _ fun v => anonymousReceipt_le_sum_anonymousReserve_pay v)
    rw [anonymousReceipt_eq_ite]
    split <;> simp [hp]
  · refine le_trans (integral_nonpos fun v => ?_) (anonymousReserveBenchmark_nonneg hnn hint)
    change anonymousReceipt p v ≤ 0
    rw [anonymousReceipt_eq_ite]
    split <;> linarith

/-- **AP ≤ AR.** If `μ`-almost every bid profile is nonnegative and every coordinate `t ↦ t i` is
`μ`-integrable, the supremum over all real posted prices of the integrated posted-price receipt is
at most the anonymous-reserve benchmark. -/
theorem iSup_anonymousReceipt_le :
    (⨆ p : ℝ, ∫ v, anonymousReceipt p v ∂μ) ≤ anonymousReserveBenchmark μ :=
  ciSup_le fun p => integral_anonymousReceipt_le_anonymousReserveBenchmark hnn hint p

/-- **AR over all real reserves.** If `μ`-almost every bid profile is nonnegative and every
coordinate `t ↦ t i` is `μ`-integrable, AR equals the supremum of the integral of `reserveReceipt`
over every real reserve: for almost surely nonnegative bids a nonpositive reserve earns what reserve
`0` earns (`integral_reserveReceipt_of_nonpos`). -/
theorem anonymousReserveBenchmark_eq_iSup_reserveReceipt :
    anonymousReserveBenchmark μ = ⨆ r : ℝ, ∫ t, reserveReceipt r t ∂μ := by
  have hle : ∀ r : ℝ, ∫ t, reserveReceipt r t ∂μ ≤ anonymousReserveBenchmark μ := by
    intro r
    rcases le_total 0 r with hr | hr
    · rw [integral_reserveReceipt_eq hr]; exact le_anonymousReserveBenchmark hnn hint hr
    · rw [integral_reserveReceipt_of_nonpos hnn hr]
      exact le_anonymousReserveBenchmark hnn hint le_rfl
  have hbdd : BddAbove (range fun r : ℝ => ∫ t, reserveReceipt r t ∂μ) :=
    ⟨anonymousReserveBenchmark μ, by rintro _ ⟨r, rfl⟩; exact hle r⟩
  refine le_antisymm (ciSup_le fun ρ => ?_) (ciSup_le hle)
  rw [← integral_reserveReceipt_eq ρ.2]
  exact le_ciSup hbdd (ρ : ℝ)

end Bounded

end MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve
