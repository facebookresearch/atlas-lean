/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.KinkCurve
public import MathlibExt.GameTheory.MechanismDesign.HullRaiseReceipt
import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.CaseI1Kink

@[expose] public section

/-! # Case I.1, second bullet, and the case split: raises of an affine buyer

Independent buyers `i` have the value laws `valueLaw rᵢ` of curves continuous and concave on
`[0, 1]` with `rᵢ(0) ≥ 0`; `F(p) = ∫ anonymousReceipt p ∂(Measure.pi fun i => valueLaw rᵢ)` is the
expected receipt of the common posted price `p`. Buyer `k` has the shape of Lemma 2 with peak
quantile `a`.

* `exists_interceptHull_feasible_of_kink` (second bullet): buyer `k` is affine `b + m q` on `[0, Q]`
  with `b > 0`, sells exactly `Q` at `β` (`β Q = r_k(Q)`) and has a kink `∂₊r_k(Q) < m`. If
  `F ≤ 1` on `(1, ∞)`, `F(β) = 1`, `F` has the right derivative `d < 0` at `β`
  (`HasDerivWithinAt F d (Ioi β) β`), `F < 1` above `β` and `∑ᵢ rᵢ(0) < 1`, some raised intercept
  `c > r_k(0)` keeps `F ≤ 1` on `(1, ∞)` and the raised curve has the shape of Lemma 2.
  The case `b = 0` (an atom of buyer `k` at `β`) is not covered.
* `exists_interceptHull_feasible_or_tail` (one-buyer alternative): if buyer `k` sells at `β`
  (`sellQuantile r_k β > 0`) and `r_k(0) < r_k(a)`, then either a feasible intercept raise exists
  (from the non-affine branch), or the affine branch of the proof yields the tail form
  `Pr[v < p] = 1 - r_k(0)/(p - m)` at every price `p > β`.

The proofs rewrite receipts as `p (1 - ∏ᵢ (1 - sellQuantile rᵢ p))` (`expectedAnonymousRevenue_eq`,
`valueLaw_real_Iio`) to compare the receipts of a raised and an unraised instance price by price.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, §4.3, Case I.1 (first and second bullets, Definition 2).
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- **Feasible intercept raise at a specified positive-intercept kink.** Let `rr : Fin N → ℝ →
ℝ` be curves concave and continuous on `[0, 1]` with `rr i 0 ≥ 0`, and write `F(p) = ∫ v,
anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i))`. Suppose buyer `k` has `0 < a < 1`
with `rr k` monotone on `[0, a]`, `rr k q = rr k a * (1 - q) / (1 - a)` on `[a, 1]`, and `rr k 0
< rr k a`; is affine `rr k q = b + m * q` on `[0, Q]` for `Q ∈ (0, 1)` and `b > 0`; satisfies `β
* Q = b + m * Q` for `β > 1`; and has a kink `rightSlope (rr k) Q < m`. If `F ≤ 1` on `(1, ∞)`,
`F(β) = 1`, `HasDerivWithinAt F d (Ioi β) β` with `d < 0`, `F < 1` on `(β, ∞)`, and `∑ i, rr i 0
< 1`, then there exists `c > rr k 0` such that replacing `rr k` with `interceptHull (rr k) c`
preserves `F ≤ 1` on `(1, ∞)` and preserves concavity, continuity, nonnegative intercept, and
monotonicity on `[0, a]` and the same linear-tail formula on `[a, 1]` for the raised curve.

Inspired by Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of
Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Case I.1,
second bullet. The finite-price sufficient condition for a specified buyer with positive
intercept is derived here; it does not cover the zero-intercept case or assert preservation of
optimal-auction revenue. -/
theorem exists_interceptHull_feasible_of_kink {N : ℕ} {rr : Fin N → ℝ → ℝ}
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) {k : Fin N} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hmono : MonotoneOn (rr k) (Icc 0 a))
    (hlin : ∀ q ∈ Icc a 1, rr k q = rr k a * (1 - q) / (1 - a)) {Q b m β : ℝ}
    (hQ : Q ∈ Ioo (0 : ℝ) 1) (haff : ∀ q ∈ Icc 0 Q, rr k q = b + m * q) (hb : 0 < b)
    (hβQ : β * Q = b + m * Q) (hkink : rightSlope (rr k) Q < m) (hra : rr k 0 < rr k a)
    (hβ : 1 < β)
    (hfeas : ∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) ≤ 1)
    (hAPβ : ∫ v, anonymousReceipt β v ∂Measure.pi (fun i => valueLaw (rr i)) = 1) {d : ℝ}
    (hder : HasDerivWithinAt
      (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i))) d (Ioi β) β)
    (hd : d < 0)
    (hstrict : ∀ p > β, ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) < 1)
    (htail : ∑ i, rr i 0 < 1) :
    ∃ c > rr k 0, (∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi
        (fun i => valueLaw (Function.update rr k (interceptHull (rr k) c) i)) ≤ 1) ∧
      ConcaveOn ℝ (Icc 0 1) (interceptHull (rr k) c) ∧
      ContinuousOn (interceptHull (rr k) c) (Icc 0 1) ∧ 0 ≤ interceptHull (rr k) c 0 ∧
      MonotoneOn (interceptHull (rr k) c) (Icc 0 a) ∧
      ∀ q ∈ Icc a 1, interceptHull (rr k) c q = interceptHull (rr k) c a * (1 - q) / (1 - a) := by
  -- with every curve concave, expected receipts are the curve-level revenue `apCurve`
  have hI : ∀ ss : Fin N → ℝ → ℝ, (∀ i, ConcaveOn ℝ (Icc 0 1) (ss i)) →
      (∀ i, ContinuousOn (ss i) (Icc 0 1)) → (∀ i, 0 ≤ ss i 0) → ∀ p,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (ss i)) =
        SharpAnonymousPricing.apCurve ss p := by
    intro ss hs hsc hs0 p
    rw [expectedAnonymousRevenue_eq]
    unfold SharpAnonymousPricing.apCurve
    congr 2
    exact Finset.prod_congr rfl fun i _ => valueLaw_real_Iio (hs i) (hsc i) (hs0 i) p
  have hF : (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i))) =
      SharpAnonymousPricing.apCurve rr := funext (hI rr hr hc h0)
  obtain ⟨c, hcr, hfeasc, hshape⟩ := SharpAnonymousPricing.bullet2 hc h0
    ⟨hr k, hc k, h0 k, ha0, ha1, hmono, hlin⟩ hQ haff hb hβQ hkink hra hβ
    (fun p hp => by rw [← hI rr hr hc h0 p]; exact hfeas p hp)
    (by rw [← hI rr hr hc h0 β]; exact hAPβ) (by rw [← hF]; exact hder) hd
    (fun p hp => by rw [← hI rr hr hc h0 p]; exact hstrict p hp) htail
  have hupd : ∀ P : (ℝ → ℝ) → Prop, P (interceptHull (rr k) c) → (∀ i, P (rr i)) →
      ∀ i, P (Function.update rr k (interceptHull (rr k) c) i) := by
    intro P hP hP' i
    by_cases hik : i = k
    · rw [hik, Function.update_self]; exact hP
    · rw [Function.update_of_ne hik]; exact hP' i
  refine ⟨c, hcr, fun p hp => ?_, hshape.concave, hshape.cont, hshape.zero_nonneg, hshape.mono,
    hshape.lin⟩
  rw [hI (Function.update rr k (interceptHull (rr k) c))
    (hupd (fun f => ConcaveOn ℝ (Icc 0 1) f) hshape.concave hr)
    (hupd (fun f => ContinuousOn f (Icc 0 1)) hshape.cont hc)
    (hupd (fun f => 0 ≤ f 0) hshape.zero_nonneg h0)]
  exact hfeasc p hp

/-- **A feasible intercept raise or a left-CDF tail for one buyer.** Let `rr : Fin N → ℝ → ℝ` be
curves concave and continuous on `[0, 1]` with `rr i 0 ≥ 0`, and write `F(p) = ∫ v,
anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i))`. Suppose buyer `k` has `0 < a < 1`
with `rr k` monotone on `[0, a]`, `rr k q = rr k a * (1 - q) / (1 - a)` on `[a, 1]`, and `rr k 0
< rr k a`, and sells at `β > 1` (`0 < sellQuantile (rr k) β`). If `F ≤ 1` on `(1, ∞)`, `F < 1`
on `(β, ∞)`, and `∑ i, rr i 0 < 1`, then either there exists `c > rr k 0` whose intercept hull
`interceptHull (rr k) c` preserves `F ≤ 1` on `(1, ∞)`, concavity, continuity, nonnegative
intercept, monotonicity on `[0, a]`, and the same linear-tail formula on `[a, 1]`, or there
exists `m : ℝ` such that `(valueLaw (rr k)).real (Iio p) = 1 - rr k 0 / (p - m)` for every `p >
β`.

Inspired by Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of
Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Case I.1 and
Definition 2. This one-buyer alternative is derived here. Its tail formula has no `m > 1`
requirement and is not the paper's criticality condition. -/
theorem exists_interceptHull_feasible_or_tail {N : ℕ} {rr : Fin N → ℝ → ℝ}
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) {k : Fin N} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hmono : MonotoneOn (rr k) (Icc 0 a))
    (hlin : ∀ q ∈ Icc a 1, rr k q = rr k a * (1 - q) / (1 - a)) (hra : rr k 0 < rr k a) {β : ℝ}
    (hβ : 1 < β) (hQ0 : 0 < sellQuantile (rr k) β)
    (hfeas : ∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) ≤ 1)
    (hstrict : ∀ p > β, ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) < 1)
    (htail : ∑ i, rr i 0 < 1) :
    (∃ c > rr k 0, (∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi
        (fun i => valueLaw (Function.update rr k (interceptHull (rr k) c) i)) ≤ 1) ∧
      ConcaveOn ℝ (Icc 0 1) (interceptHull (rr k) c) ∧
      ContinuousOn (interceptHull (rr k) c) (Icc 0 1) ∧ 0 ≤ interceptHull (rr k) c 0 ∧
      MonotoneOn (interceptHull (rr k) c) (Icc 0 a) ∧
      ∀ q ∈ Icc a 1, interceptHull (rr k) c q = interceptHull (rr k) c a * (1 - q) / (1 - a)) ∨
    ∃ m, ∀ p > β, (valueLaw (rr k)).real (Iio p) = 1 - rr k 0 / (p - m) := by
  set Q := sellQuantile (rr k) β
  have hQmem := sellQuantile_mem (hc k) (h0 k) β
  by_cases haff : ∃ m, ∀ q ∈ Icc 0 Q, rr k q = rr k 0 + m * q
  · obtain ⟨m, hm⟩ := haff
    right
    refine ⟨m, fun p hp => ?_⟩
    rw [valueLaw_real_Iio (hr k) (hc k) (h0 k)]
    have hQlt : Q < 1 := lt_of_le_of_ne hQmem.1.2 fun hQ1 => by
      have h1 : rr k Q = 0 := by rw [hQ1, hlin 1 ⟨ha1.le, le_rfl⟩]; ring
      have h2 : β * Q = β := by rw [hQ1, mul_one]
      linarith [hQmem.2]
    have hβQ : β * Q = rr k 0 + m * Q := by
      rw [← hm Q ⟨hQ0.le, le_rfl⟩]
      exact mul_sellQuantile_eq (hc k) (h0 k) hQlt
    exact congrArg (fun t => 1 - t)
      (sellQuantile_eq_div_of_affine (hc k) (h0 k) rfl hQ0 hm hβQ (h0 k) hp)
  · left
    obtain ⟨q₀, hq₀, hint⟩ := exists_supportIntercept_gt (hr k) (hc k) hQ0 hQmem.1.2 haff
    have hq₀1 : q₀ ∈ Ioo (0 : ℝ) 1 := ⟨hq₀.1, lt_of_lt_of_le hq₀.2 hQmem.1.2⟩
    have hβv := lt_price_of_supportIntercept_pos (hr k) hq₀1 hq₀.2 hQmem.1.2 hQmem.2
      (lt_of_le_of_lt (h0 k) hint)
    exact exists_interceptHull_feasible hr hc h0 ha0 ha1 hmono hlin hq₀1 hint hra hβ hβv hfeas
      hstrict htail

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
