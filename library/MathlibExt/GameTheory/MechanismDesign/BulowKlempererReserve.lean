/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.BulowKlempererMyerson
public import MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction

@[expose] public section

/-! # Bulow–Klemperer against the second-price auction with a common reserve

For i.i.d. values with a density `f` that is continuous and positive on `[0, h]`, `h > 0`, with
`∫_0^h f = 1`, and a virtual value that is nondecreasing on `[0, h]`, the second-price auction
with the reserve where the virtual value vanishes is an optimal auction
(`SingleItemReserveAuction.integral_sum_reservePay_eq_optimal`). The auction here is
`SingleItemReserveAuction.reservePay`, which sells only when the highest bid is strictly above
the reserve; for a nonnegative reserve and at least one bidder,
`SingleItemReserveBridge.integral_sum_reservePay_eq_reservePayment` gives the same expected
revenue for the convention that sells at a highest bid equal to the reserve (with no bidders
both revenues are `0`). One more bidder in
the no-reserve Vickrey auction earns at least as much in expectation:

* `integral_sum_reservePay_le_integral_vickreyPrice`: for any reserve `r` with `φ t ≤ 0` for
  `t ≤ r` and `0 ≤ φ t` for `t > r`, for `t ∈ [0, h]`, where `φ` is the virtual value;
* `exists_reserve_optimal_le_integral_vickreyPrice`: the reserve exists in `(0, h)`, and its
  revenue is the optimal revenue `optimalRevenue n f h`.

This is the form of Roughgarden 2013, Lecture 6, Theorem 4.1 for `n ≥ 1`, which compares with
the optimal reserve auction; here every `n` is allowed. The comparison is between expected
revenues and does not hold pointwise: for uniform values on `[0, 1]`, the reserve `1/2` collects
`1/2` on the draws `(4/5, 1/10)`, while the Vickrey auction on `(4/5, 1/10, 1/5)` collects
`1/5`.

## References

* J. Bulow and P. Klemperer, "Auctions versus negotiations", *Amer. Econ. Rev.* 86(1) (1996),
  180–194.
* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013,
  Lecture 6, Theorem 4.1.
-/

namespace MathlibExt.GameTheory.MechanismDesign.BulowKlemperer

open MeasureTheory Set
open SingleParameter (virtualValue)
open SingleItemReserveAuction (reservePay)

variable {f : ℝ → ℝ} {h : ℝ} {n : ℕ}

/-- **Bulow–Klemperer against the common-reserve auction.** Let values be i.i.d. with a density
`f` that is continuous and positive on `[0, h]`, `h > 0`, with `∫_0^h f = 1`, and let the virtual
value `φ` be nondecreasing on `[0, h]`. If the reserve `r` satisfies `φ t ≤ 0` for `t ∈ [0, h]`
with `t ≤ r` and `0 ≤ φ t` for `t ∈ [0, h]` with `r < t`, the expected revenue of the
second-price auction with reserve `r` (`SingleItemReserveAuction.reservePay`) with `n` bidders is
at most the expected revenue of the no-reserve Vickrey auction with `n + 1` bidders. -/
theorem integral_sum_reservePay_le_integral_vickreyPrice (hh : 0 < h)
    (hfc : ContinuousOn f (Icc 0 h)) (hfpos : ∀ t ∈ Icc 0 h, 0 < f t)
    (hf1 : ∫ t in (0 : ℝ)..h, f t = 1) (hreg : MonotoneOn (virtualValue f 0 h hf1) (Icc 0 h))
    {r : ℝ} (hneg : ∀ t ∈ Icc 0 h, t ≤ r → virtualValue f 0 h hf1 t ≤ 0)
    (hpos : ∀ t ∈ Icc 0 h, r < t → 0 ≤ virtualValue f 0 h hf1 t) :
    ∫ t, ∑ i, reservePay r t i ∂(profileLaw n f h) ≤
      ∫ t, vickreyPrice t ∂(profileLaw (n + 1) f h) :=
  (SingleItemReserveAuction.integral_sum_reservePay_eq_optimal (n := n) (hg1 := hf1) hh hfc
    hfpos hreg hneg hpos).trans_le
    (integral_sum_optimalPay_le_integral_vickreyPrice hh hfc hfpos hf1 hreg)

/-- **The common-reserve specialization, with its reserve.** Let values be i.i.d. with a density
`f` that is continuous and positive on `[0, h]`, `h > 0`, with `∫_0^h f = 1`, and let the virtual
value be nondecreasing on `[0, h]`. Then there is a reserve `r ∈ (0, h)` where the virtual value
vanishes such that the expected revenue of the second-price auction with reserve `r` and `n`
bidders equals the optimal revenue `optimalRevenue n f h` and is at most the expected revenue of
the no-reserve Vickrey auction with `n + 1` bidders. -/
theorem exists_reserve_optimal_le_integral_vickreyPrice (hh : 0 < h)
    (hfc : ContinuousOn f (Icc 0 h)) (hfpos : ∀ t ∈ Icc 0 h, 0 < f t)
    (hf1 : ∫ t in (0 : ℝ)..h, f t = 1) (hreg : MonotoneOn (virtualValue f 0 h hf1) (Icc 0 h)) :
    ∃ r ∈ Ioo 0 h, virtualValue f 0 h hf1 r = 0 ∧
      ∫ t, ∑ i, reservePay r t i ∂(profileLaw n f h) = optimalRevenue n f h ∧
      ∫ t, ∑ i, reservePay r t i ∂(profileLaw n f h) ≤
        ∫ t, vickreyPrice t ∂(profileLaw (n + 1) f h) := by
  obtain ⟨r, hr, h0⟩ :=
    SingleItemReserveAuction.exists_virtualValue_eq_zero (hg1 := hf1) hh hfc hfpos
  have hrI : r ∈ Icc 0 h := Ioo_subset_Icc_self hr
  have hneg : ∀ t ∈ Icc 0 h, t ≤ r → virtualValue f 0 h hf1 t ≤ 0 := fun t ht htr =>
    (hreg ht hrI htr).trans_eq h0
  have hpos : ∀ t ∈ Icc 0 h, r < t → 0 ≤ virtualValue f 0 h hf1 t := fun t ht hrt =>
    h0.symm.trans_le (hreg hrI ht hrt.le)
  refine ⟨r, hr, h0, ?_, integral_sum_reservePay_le_integral_vickreyPrice hh hfc hfpos hf1 hreg
    hneg hpos⟩
  rw [optimalRevenue_eq_integral_sum_optimalPay hh hfc hfpos hf1 hreg]
  exact SingleItemReserveAuction.integral_sum_reservePay_eq_optimal (n := n) (hg1 := hf1) hh hfc
    hfpos hreg hneg hpos

end MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
